module

public import RegexRel.SourceMatch.Trust.GuardMir
public import RegexRel.RustParserAnchors

/-! Local refinements of alternative finalization, escaped digit range,
outer anchor position, derived enum comparisons, and the Match
witness mismatch branch. The interpreter
observes the branch destination. Vector length, checked addition,
discriminant reads, and enum layouts use their normal-return contracts.
Full operand provenance and remaining parser paths are E9 obligations. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ParserBranch12

open PublicPin (Body Block Bound)
open RustParserAnchors (AnchorError nested)

inductive Compare where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

def Compare.run (op : Compare) (a b : Nat) : Bool :=
  match op with
  | .eq => a == b
  | .ne => a != b
  | .lt => a < b
  | .le => a ≤ b
  | .gt => a > b
  | .ge => a ≥ b

def Compare.read : String → Option Compare
  | "Eq" => some .eq
  | "Ne" => some .ne
  | "Lt" => some .lt
  | "Le" => some .le
  | "Gt" => some .gt
  | "Ge" => some .ge
  | _ => none

def between (s lead suffix : String) : Option String := do
  let ["", t] := s.splitOn lead | none
  let [v, ""] := t.splitOn suffix | none
  return v

def assignment (line dst : String) : Option (Compare × String × String) := do
  let inner ← between line (dst ++ " = ") ");"
  let [op, operands] := inner.splitOn "(" | none
  let [a,b] := operands.splitOn ", " | none
  return (← Compare.read op,a,b)

def natConst (s : String) : Option Nat := do
  (← between s "const " "_usize").toNat?

def charConst (s : String) : Option Nat := do
  let [c] := (← between s "const '" "'").toList | none
  return c.toNat

structure Branch where
  compare : Compare
  zero : Nat
  one : Nat
  deriving DecidableEq, Repr

def Branch.run (b : Branch) (a z : Nat) : Nat :=
  if b.compare.run a z then b.one else b.zero

def branch (b : Block) (dst : String) :
    Option (Branch × String × String) := do
  let [line] := b.statements | none
  let (op,a,z) ← assignment line dst
  let tail ← between b.terminator ("switchInt(move " ++ dst ++ ") -> [0: bb") "];"
  let [zero,one] := tail.splitOn ", otherwise: bb" | none
  return (⟨op,← zero.toNat?,← one.toNat?⟩,a,z)

def entries : List (Nat × String) := [
  (14671, r###"fn validate_match_witness(_1: &mut report::Report, _2: &Nfa, _3: &str) -> Result<(), AnalyzeError> {"###),
  (54102, r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_alt(_1: &mut Parser<'_>) -> Result<Expr, FrontendError> {"###),
  (56705, r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_escape(_1: &mut Parser<'_>, _2: bool) -> Result<Expr, FrontendError> {"###),
  (58181, r###"fn validate_anchors(_1: &Expr) -> Result<(), FrontendError> {"###),
  (5613, r###"fn analysis::<impl at src/analysis.rs:31:43: 31:52>::eq(_1: &Orientation, _2: &Orientation) -> bool {"###),
  (33053, r###"fn config::<impl at src/config.rs:7:56: 7:65>::eq(_1: &Alphabet, _2: &Alphabet) -> bool {"###),
  (52975, r###"fn parser::<impl at src/parser.rs:7:34: 7:43>::eq(_1: &FrontendErrorKind, _2: &FrontendErrorKind) -> bool {"###),
  (64098, r###"fn report::<impl at src/report.rs:13:34: 13:43>::eq(_1: &Verdict, _2: &Verdict) -> bool {"###)]

def select (bs : List Body) (first : Nat) : Option Body := do
  let signature ← entries.lookup first
  let [b] := bs.filter (·.first == first) | none
  guard (b.occurrences == 1 && b.signature == signature)
  return b

def atBranch (b : Body) (bb : Nat) (dst : String) :
    Option (Branch × String × String) := do
  branch (← b.blocks[bb]?) dst

structure Threshold where
  branch : Branch
  value : Nat
  deriving DecidableEq, Repr

def readRight (b : Body) (bb : Nat) (dst lhs : String)
    (constant : String → Option Nat) : Option Threshold := do
  let (br,a,z) ← atBranch b bb dst
  guard (a == lhs)
  return ⟨br,← constant z⟩

def readLeft (b : Body) (bb : Nat) (dst rhs : String)
    (constant : String → Option Nat) : Option Threshold := do
  let (br,a,z) ← atBranch b bb dst
  guard (z == rhs)
  return ⟨br,← constant a⟩

/-- Two discriminant reads, one comparison and a return. -/
def enumRead (b : Body) : Option Compare := do
  let [bb] := b.blocks | none
  let [p,q,op] := bb.statements | none
  guard (p == "_3 = discriminant((*_1));" && q == "_4 = discriminant((*_2));" &&
    bb.terminator == "return;")
  let (cmp,a,z) ← assignment op "_0"
  guard (a == "move _3" && z == "move _4")
  return cmp

def enumStarts : List Nat := [5613,33053,52975,64098]
def starts : List Nat := [54102,56705,58181,14671] ++ enumStarts

structure Code where
  alternative : Threshold
  digitLo : Threshold
  digitHi : Threshold
  startAnchor : Threshold
  endAnchor : Branch
  endStep : Nat
  enums : List Compare
  witness : Branch
  deriving DecidableEq, Repr

def Code.canonical : Code :=
  ⟨⟨⟨.eq,32,29⟩,1⟩,⟨⟨.le,35,38⟩,'1'.toNat⟩,
    ⟨⟨.le,35,37⟩,'9'.toNat⟩,⟨⟨.eq,16,8⟩,0⟩,⟨.eq,19,8⟩,1,
    [.eq,.eq,.eq,.eq],⟨.ne,16,9⟩⟩

/-- Recover the increment used by the overflow-checked end-anchor test,
including the result projection and vector length call. The execution
theorem is for normal returns where that increment fits. -/
def readEndStep (anchors : Body) : Option Nat := do
  let plus ← anchors.blocks[14]?
  let [stmt] := plus.statements | none
  let amount ← between stmt "_20 = AddWithOverflow(copy _13, const " "_usize);"
  let n ← amount.toNat?
  let checked := "assert(!move (_20.1: bool), \"attempt to compute `{} + {}`, which would overflow\", copy _13, const " ++ amount ++ "_usize) -> [success: bb17, unwind unreachable];"
  guard (plus.terminator == checked)
  let len ← anchors.blocks[17]?
  guard (len.statements == ["_19 = move (_20.0: usize);"] &&
    len.terminator == "_21 = Vec::<Expr>::len(copy _4) -> [return: bb18, unwind unreachable];")
  return n

def decodeBodies (bodies : List Body) : Option Code := do
  let alt ← select bodies 54102
  let esc ← select bodies 56705
  let anchors ← select bodies 58181
  let validate ← select bodies 14671
  let (witness,actual,claimed) ← atBranch validate 8 "_11"
  guard (actual == "copy _7" && claimed == "copy _8")
  let replay ← validate.blocks[6]?
  let verdict ← validate.blocks[7]?
  guard (replay.statements.isEmpty &&
    replay.terminator == "_7 = Nfa::matches(copy _2, copy _3) -> [return: bb7, unwind unreachable];" &&
    verdict.statements == ["_9 = &((*_1).4: report::Verdict);",
      "_10 = const analysis::validate_match_witness::promoted[0];"] &&
    verdict.terminator == "_8 = <Verdict as PartialEq>::eq(move _9, move _10) -> [return: bb8, unwind unreachable];")
  let len ← alt.blocks[27]?
  guard (len.statements == ["_31 = &_4;"] &&
    len.terminator == "_30 = Vec::<Expr>::len(move _31) -> [return: bb28, unwind unreachable];")
  let (br,a,z) ← atBranch anchors 18 "_18"
  guard (a == "move _19" && z == "move _21")
  let enums ← enumStarts.mapM fun n => do enumRead (← select bodies n)
  return ⟨← readRight alt 28 "_29" "move _30" natConst,
    ← readLeft esc 36 "_42" "copy _14" charConst,
    ← readRight esc 38 "_43" "copy _14" charConst,
    ← readRight anchors 15 "_17" "copy _13" natConst,
    br, ← readEndStep anchors, enums, witness⟩

def admit (bodies : List Body) : Bool :=
  match decodeBodies bodies with
  | none => false
  | some code => decide (code = Code.canonical)

structure Image (rows : List String) where
  code : Code
  decoded : decodeBodies Fix04.PublicPin.pinBodies = some code
  canonical : code = Code.canonical
  bound : GuardMir.check rows starts = true

def load (rows : List String) : Option (Image rows) := do
  if h : GuardMir.check rows starts = true then
    match eq : decodeBodies Fix04.PublicPin.pinBodies with
    | none => none
    | some code => if hc : code = Code.canonical then some ⟨code,eq,hc,h⟩ else none
  else none

theorem Image.selected (im : Image rows) (mem : first ∈ starts) :
    ∃ b, Fix04.PublicPin.pinBodies.find? (·.first == first) = some b ∧ Bound b rows :=
  GuardMir.selected im.bound mem

theorem Image.admitted (im : Image rows) : admit Fix04.PublicPin.pinBodies = true := by
  simp [admit, im.decoded, im.canonical]

def Code.altDestination (c : Code) (count : Nat) : Nat :=
  c.alternative.branch.run count c.alternative.value

def Code.digitDestination (c : Code) (n : Nat) : Nat :=
  let dst := c.digitLo.branch.run c.digitLo.value n
  if dst == 38 then c.digitHi.branch.run n c.digitHi.value else dst

def Code.startDestination (c : Code) (index : Nat) : Nat :=
  c.startAnchor.branch.run index c.startAnchor.value

def Code.endDestination (c : Code) (index length : Nat) : Nat :=
  c.endAnchor.run (index + c.endStep) length

theorem alternative_exact (im : Image rows) (count : Nat) :
    im.code.altDestination count = if count = 1 then 29 else 32 := by
  rw [im.canonical]
  simp [Code.altDestination, Code.canonical, Branch.run, Compare.run]

def Code.finishAlternative (c : Code) (input : String) (start stop : Nat)
    (first : RustAstAdapter.Expr) (later : List RustAstAdapter.Expr) : RustAstAdapter.Expr :=
  if c.altDestination (later.length + 1) = 29 then first
  else .alt (first :: later) (RustParserStream.sourceSpan input start stop)

theorem alt_node_exact (im : Image rows) (input : String) (start stop : Nat)
    (first : RustAstAdapter.Expr) (later : List RustAstAdapter.Expr) :
    im.code.finishAlternative input start stop first later =
      RustParserRecursive.altNode input start stop first later := by
  cases later <;> simp [Code.finishAlternative, alternative_exact, RustParserRecursive.altNode]

theorem digit_exact (im : Image rows) (c : Char) :
    im.code.digitDestination c.toNat =
      if '1'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat then 37 else 35 := by
  rw [im.canonical]
  by_cases lo : 49 ≤ c.toNat <;> by_cases hi : c.toNat ≤ 57 <;>
    simp [Code.digitDestination, Code.canonical, Branch.run, Compare.run, lo, hi]

theorem start_exact (im : Image rows) (index : Nat) :
    im.code.startDestination index = if index = 0 then 8 else 16 := by
  rw [im.canonical]
  simp [Code.startDestination, Code.canonical, Branch.run, Compare.run]

theorem end_exact (im : Image rows) (index length : Nat) :
    im.code.endDestination index length = if index + 1 = length then 8 else 19 := by
  rw [im.canonical]
  simp [Code.endDestination, Code.canonical, Branch.run, Compare.run]

theorem enum_exact (im : Image rows) (k : Nat) (h : k < 4) (a b : Nat) :
    (im.code.enums[k]?).map (fun op => op.run a b) = some (a == b) := by
  rw [im.canonical]
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk with rfl | rfl | rfl | rfl <;> rfl

/-- Select the actual mismatch continuation using the two one-bit
operands copied by bb8; the replay call and claimed-verdict adapter have
their own contracts. -/
theorem witness_exact (im : Image rows) (actual claimed : Bool) :
    im.code.witness.run (if actual then 1 else 0) (if claimed then 1 else 0) =
      (if actual = claimed then 16 else 9) := by
  rw [im.canonical]
  cases actual <;> cases claimed <;> rfl

/-- The decoded tests determine the model outcome at each enumerated
part; the nested traversal and enumeration are separate obligations. -/
def Code.checkPart (c : Code) (length : Nat)
    (item : RustAstAdapter.Expr × Nat) : Option AnchorError :=
  match item.1 with
  | .anchorStart span =>
    if c.startDestination item.2 = 8 then none else some ⟨.start,span⟩
  | .anchorEnd span =>
    if c.endDestination item.2 length = 8 then none else some ⟨.finish,span⟩
  | expr => nested expr

theorem part_exact (im : Image rows) (length : Nat)
    (item : RustAstAdapter.Expr × Nat) :
    Code.checkPart im.code length item = RustParserAnchors.checkPart length item := by
  obtain ⟨e,i⟩ := item
  cases e <;> simp [Code.checkPart, RustParserAnchors.checkPart, start_exact, end_exact]

end RegexRel.SourceMatch.Trust.ParserBranch12
