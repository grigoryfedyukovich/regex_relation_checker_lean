module

public import RegexRel.SourceMatch.Trust.ClassExec12
public import RegexRel.SourceMatch.Trust.Atom

/-! Bind the class decision regions to the Fix 04 MIR image. The walk
refinement covers every input, cursor and fuel, using the admitted decisions
for negation, closing, atom dispatch, range lookahead and range ordering.
The admitted wiring checks the remaining blocks of both functions. The walk
uses the existing contracts for cursor calls, escape and literal interpretation,
diagnostics, checked span arithmetic, charset operations and storage. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassAdmission12

open PublicPin (Body Bound)
open ClassCode12 (Head Atom Range Negation Probe)
open RegexSourceLanguage (Escape Policy)
open RustParserClass (ClassWalk)
open ParserSites (Result)
open MatchRelB2MirEndpoint (Address)
open RustParserRecursive (Parsed)

structure Code where
  head : Head
  atom : Atom
  range : Range
  negation : Negation
  probe : Probe
  deriving DecidableEq, Repr

def Code.canonical : Code :=
  ⟨Head.canonical, ClassCode12.Atom.canonical, Range.canonical, Negation.canonical, Probe.canonical⟩

def starts : List Nat := [57282, 57855, 58128, 58163]

def select (bodies : List Body) (id : Nat) (signature : String) (blocks : Nat) : Option Body := do
  let body ← bodies.find? (·.first == id)
  guard (body.signature == signature && body.occurrences == 1 && body.blocks.length == blocks)
  return body

def missingCallback (body : Body) : Bool :=
  RepeatCode11.matchesBlocks body [
    (0, ⟨[r###"_5 = no_retag copy (_1.0: &usize);"###, r###"_3 = copy (*_5);"###,
      r###"_6 = no_retag copy (_1.1: &str);"###],
      r###"_4 = core::str::<impl str>::len(copy _6) -> [return: bb1, unwind unreachable];"###⟩),
    (1, ⟨[], r###"_2 = Span::new(move _3, move _4) -> [return: bb2, unwind unreachable];"###⟩),
    (2, ⟨[], r###"_0 = FrontendError::syntax::<&str>(const "unterminated character class", move _2) -> [return: bb3, unwind unreachable];"###⟩),
    (3, ⟨[], "return;"⟩)]

def literalConstructor (body : Body) : Bool :=
  RepeatCode11.matchesBlocks body [
    (0, ⟨[], r###"_3 = CharSet::singleton(copy _1) -> [return: bb1, unwind unreachable];"###⟩),
    (1, ⟨[r###"_4 = std::option::Option::<char>::Some(copy _1);"###,
      r###"_0 = ClassAtom { set: move _3, literal: move _4, span: copy _2 };"###], "return;"⟩)]

def readBodies (bodies : List Body) : Option Code := do
  let cls ← select bodies 57282
    r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_class(_1: &mut Parser<'_>, _2: usize) -> Result<Expr, FrontendError> {"### 77
  let atom ← select bodies 57855
    r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_class_atom(_1: &mut Parser<'_>, _2: usize, _3: bool) -> Result<ClassAtom, FrontendError> {"### 34
  let missing ← select bodies 58128
    r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_class_atom::{closure#0}(_1: {closure@src/parser.rs:504:50: 504:52}) -> FrontendError {"### 4
  let lit ← select bodies 58163
    r###"fn parser::<impl at src/parser.rs:537:1: 537:15>::literal(_1: char, _2: Span) -> ClassAtom {"### 2
  guard (missingCallback missing && literalConstructor lit)
  return ⟨← ClassCode12.readHead cls, ← ClassCode12.readAtom atom, ← ClassCode12.readRange cls,
    ← ClassCode12.readNegation cls, ← ClassCode12.readProbe cls⟩

def admit (bodies : List Body) : Bool :=
  match readBodies bodies with
  | some code => decide (code = Code.canonical)
  | none => false

theorem admit_iff (bodies : List Body) : admit bodies = true ↔
    readBodies bodies = some Code.canonical := by
  cases h : readBodies bodies <;> simp [admit, h]

structure Image (rows : List String) where
  code : Code
  bound : GuardMir.check rows starts = true
  decoded : readBodies Fix04.PublicPin.pinBodies = some code
  canonical : code = Code.canonical

def load (rows : List String) : Option (Image rows) := do
  if bound : GuardMir.check rows starts = true then
    match h : readBodies Fix04.PublicPin.pinBodies with
    | none => none
    | some code =>
      if correct : code = Code.canonical then some ⟨code, bound, h, correct⟩
      else none
  else none

theorem Image.admitted {rows : List String} (image : Image rows) :
    admit Fix04.PublicPin.pinBodies = true := by
  simp [admit, image.decoded, image.canonical]

theorem reject {rows : List String} (bad : admit Fix04.PublicPin.pinBodies = false) :
    load rows = none := by
  cases result : load rows with
  | none => rfl
  | some image =>
    have accepted := image.admitted
    simp [bad] at accepted

theorem Image.selected {rows : List String} (image : Image rows) {id : Nat}
    (used : id ∈ starts) :
    ∃ body, Fix04.PublicPin.pinBodies.find? (·.first == id) = some body ∧ Bound body rows :=
  GuardMir.selected image.bound used

theorem Image.close_edge {rows : List String} (image : Image rows)
    (seen : Bool) (item : Option RustParserStream.Entry) :
    ClassExec12.head image.code.head seen item = ClassLoop.head ClassLoop.control seen item := by
  rw [image.canonical]
  exact ClassExec12.head_exact seen item

theorem Image.atom_edge {rows : List String} (image : Image rows) (seen : Bool) (ch : Char) :
    ClassExec12.atomEdge image.code.atom seen ch =
      ClassLoop.atomEdge ClassLoop.atomControl seen ch := by
  rw [image.canonical]
  exact ClassExec12.atom_edge_exact seen ch

theorem Image.range_exact {rows : List String} (image : Image rows)
    (s : String) (i j k : Nat) (left right : Escape) :
    ClassExec12.combine image.code.range s i j k left right =
      ClassLoop.combine ClassLoop.control s i j k left right := by
  rw [image.canonical]
  exact ClassExec12.combine_exact s i j k left right

def Image.walk {rows : List String} (image : Image rows) (p : Policy) (input : String)
    (start fuel : Nat) (seen : Bool) (cursor : Nat) : Result ClassWalk :=
  ClassExec12.walk image.code.head image.code.atom image.code.range image.code.probe
    p input start fuel seen cursor

theorem Image.walk_exact {rows : List String} (image : Image rows) (p : Policy) (input : String)
    (start fuel : Nat) (seen : Bool) (cursor : Nat) :
    image.walk p input start fuel seen cursor =
      ClassLoop.walk ClassLoop.control p input start fuel seen cursor := by
  rw [Image.walk, image.canonical]
  exact ClassExec12.walk_exact p input start fuel seen cursor

def Image.entries {rows : List String} (image : Image rows) (p : Policy) (input : String)
    (start : Nat) : Result (Bool × ClassWalk) := do
  let invert := ClassExec12.negated image.code.negation input start
  let scanned ← image.walk p input start (input.toList.length + 1) false
    (start + if invert then 2 else 1)
  return (invert, scanned)

theorem Image.entries_exact {rows : List String} (image : Image rows) (p : Policy)
    (input : String) (start : Nat) :
    image.entries p input start = MatchRelB2MirClassCaptured.captured.entries p input start := by
  rw [← ClassLoop.entries_exact ClassLoop.control rfl]
  have negated : ClassExec12.negated image.code.negation input start =
      ClassLoop.negated ClassLoop.control input start := by
    rw [image.canonical]
    exact ClassExec12.negated_exact input start
  simp only [Image.entries, ClassLoop.entries, negated, image.walk_exact]

def Image.ranges {rows : List String} (image : Image rows) (a : Address)
    (p : Policy) (input : String) (start : Nat) : Result (List Interval × Nat) :=
  match scanned : image.entries p input start with
  | .error fault => .error fault
  | .ok (invert, walked) =>
    let same := (image.entries_exact p input start).symm.trans scanned
    .ok (MatchRelB2MirEndpoint.classFinish a p input start invert walked same, walked.stop)

theorem Image.ranges_exact {rows : List String} (image : Image rows) (a : Address)
    (p : Policy) (input : String) (start : Nat) :
    image.ranges a p input start = MatchRelB2MirEndpoint.classResult a p input start := by
  unfold Image.ranges MatchRelB2MirEndpoint.classResult
  split
  all_goals
    rename_i scanned
    have same := (image.entries_exact p input start).symm.trans scanned
    split <;> rename_i read <;> rw [read] at same <;> cases same
    rfl

def Image.classNode {rows : List String} (image : Image rows) (a : Address)
    (p : Policy) (input : String) (start : Nat) : Result Parsed :=
  MatchRelB2MirClassRefine.decodeClass p input start (image.ranges a p input start)
    ((image.ranges_exact a p input start).trans (MatchRelB2MirEndpoint.class_result_exact a p input start))

theorem Image.class_node_exact {rows : List String} (image : Image rows) (a : Address)
    (p : Policy) (input : String) (start : Nat) :
    image.classNode a p input start = ClassLoop.run ClassLoop.canonical a p input start := by
  rw [ClassLoop.run_canonical]
  exact (MatchRelB2MirClassRefine.decode_class_exact p input start _ _).trans
    (MatchRelB2MirClassRefine.decode_class_exact p input start _ _).symm

theorem Image.class_arm_exact {rows : List String} (image : Image rows)
    (caller : RegexRel.SourceMatch.Trust.Atom.Program) (a : Address) (p : Policy) (input : String)
    (alt : Nat → Result Parsed) (start : Nat) (ch : Char)
    (selected : caller.select.target ch = 16) :
    image.classNode a p input start =
      RegexRel.SourceMatch.Trust.Atom.dispatch caller a p input alt start ch := by
  have brackets : caller.brackets = ClassLoop.canonical := by
    cases caller.brackets with
    | mk cfg supported =>
      cases supported
      rfl
  simp only [image.class_node_exact, RegexRel.SourceMatch.Trust.Atom.dispatch, selected, brackets]

end RegexRel.SourceMatch.Trust.ClassAdmission12
