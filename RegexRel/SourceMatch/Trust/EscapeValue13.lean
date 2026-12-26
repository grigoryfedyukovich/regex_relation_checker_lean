module

public import RegexRel.SourceMatch.Trust.EscapeCursor13
public import RegexRel.SourceMatch.Trust.CharsetMatch
public import RegexRel.SourceMatch.Trust.CharsetAdmission12

/-! Decode the escape value and its literal construction path from checked
normal-return instruction blocks. The returned control characters are read
from the assignments rather than being inferred from the switch labels.
The shorthand service uses the actual admitted set operation image. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.EscapeValue13

open PublicPin (Body pin56705 pin57159 pin57271)
open CharsetGraph12 (bodyFor certify)
open RegexSourceLanguage (Diagnostic Escape Policy)
open RustParserLeaves (Failure ReadLeaf)
open RustParserStream (Entry)
open MatchRelB2MirShorthandRefine (NativeLeaf setOf)
open MatchRelB2MirEndpoint (Address)
open ShorthandRoute (CallFault)

structure Code where
  flow : Atom.Escape.Program
  newline : Char
  carriage : Char
  tab : Char
  nul : Char
  backspace : Char
  deriving DecidableEq, Repr

def canonical : Code := ⟨Atom.Escape.canonical,'\n','\r','\t',Char.ofNat 0,Char.ofNat 8⟩

def branches (b : Body) (pc reg : Nat) : Option Atom.Targets := do
  let block ← b.blocks[pc]?
  Parser.branchPairs ["        " ++ block.terminator.replace ("copy _" ++ toString reg) ("move _" ++ toString reg)] reg

def readTable (b : Body) (pc : Nat) : Option Atom.Table := do
  let block ← b.blocks[pc]?
  guard block.statements.isEmpty
  Atom.parseTable "switchInt(copy _14) -> [" block.terminator

def charValue (text : String) : Option Char :=
  match text with
  | "\\n" => some '\n'
  | "\\r" => some '\r'
  | "\\t" => some '\t'
  | "\\0" => some (Char.ofNat 0)
  | "\\u{8}" => some (Char.ofNat 8)
  | other => match other.toList with | [c] => some c | _ => none

def readScalar (b : Body) (pc : Nat) : Option Char := do
  let block ← b.blocks[pc]?
  let [line] := block.statements | none
  guard (block.terminator == "goto -> bb62;")
  charValue (← ParserBranch12.between line "_41 = const '" "';")

/-- Validate the normal-return call, assignment and result wiring.
The reference layout supplies exact operand order and continuation
checks; the mutable value, threshold, and switch instructions are read
separately. No claim is made that equality of body strings interprets
allocation or formatter effects. -/
def wiring (b reference : Body) (pcs : List Nat) : Bool :=
  pcs.all fun pc => match b.blocks[pc]?,reference.blocks[pc]? with
    | some x,some y => x.statements == y.statements && x.terminator == y.terminator
    | _,_ => false

def plainBlocks : List Nat := [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,
  32,33,35,37,39,49,52,53,54,55,56,57,58,59,60,61,62,63,64]

def read (b lit promoted : Body) : Option Code := do
  guard (b.blocks.length == 65 && lit.blocks.length == 13 &&
    wiring b pin56705 plainBlocks &&
    wiring lit pin57159 [0,3,4,5,6,7,8,9,10,11,12] && wiring promoted pin57271 [0])
  let lo ← b.blocks[36]?
  let hi ← b.blocks[38]?
  let cutoff ← lit.blocks[2]?
  guard (lo.statements == ["_42 = Le(const '1', copy _14);"] &&
    hi.statements == ["_43 = Le(copy _14, const '9');"])
  let [cast,compare] := cutoff.statements | none
  guard (cast == "_8 = copy _2 as u32 (IntToInt);")
  let limit ← (← ParserBranch12.between compare "_7 = Gt(move _8, const " "_u32);").toNat?
  let contexts ← [40,41,42,43,44,51].mapM (fun pc => branches b pc 2)
  return ⟨⟨← branches b 9 16,← readTable b 14,← branches b 31 37,← readTable b 34,
    ← branches b 36 42,← branches b 38 43,contexts,← branches lit 1 4,limit,← branches lit 2 7⟩,
    ← readScalar b 48,← readScalar b 47,← readScalar b 46,← readScalar b 45,← readScalar b 50⟩

def templates : List Body := [pin56705,pin57159,pin57271]

def decodeBodies (bs : List Body) : Option {c : Code // c = canonical} := do
  certify canonical (read (← bodyFor pin56705 bs) (← bodyFor pin57159 bs) (← bodyFor pin57271 bs))

def admit (bs : List Body) : Bool := (decodeBodies bs).isSome

def dispatch (code : Code) (inside : Bool) (ch : Char) : Except Diagnostic Escape :=
  match Atom.Escape.dispatch code.flow inside ch with
  | .ok (.literal literal) =>
    .ok (.literal (match code.flow.plain.target ch with
      | 48 => code.newline
      | 47 => code.carriage
      | 46 => code.tab
      | 45 => code.nul
      | 44 => code.backspace
      | _ => literal))
  | other => other

theorem dispatch_exact (inside : Bool) (ch : Char) :
    dispatch canonical inside ch = RegexSourceLanguage.escape inside ch := by
  unfold dispatch
  rw [show canonical.flow = Atom.Escape.canonical from rfl,Atom.Escape.dispatch_exact]
  by_cases hn : ch = 'n'
  · subst ch; rfl
  by_cases hr : ch = 'r'
  · subst ch; rfl
  by_cases ht : ch = 't'
  · subst ch; rfl
  by_cases hz : ch = '0'
  · subst ch; rfl
  by_cases hb : ch = 'b'
  · subst ch; cases inside <;> rfl
  have tag : Atom.Escape.canonical.plain.target ch ≠ 48 ∧
      Atom.Escape.canonical.plain.target ch ≠ 47 ∧
      Atom.Escape.canonical.plain.target ch ≠ 46 ∧
      Atom.Escape.canonical.plain.target ch ≠ 45 ∧
      Atom.Escape.canonical.plain.target ch ≠ 44 := by
    simp [Atom.Escape.canonical,Atom.Table.target,Atom.lookup,hn,hr,ht,hz,hb,
      Atom.Escape.punctuation]
    by_cases ha : ch = 'A' <;> by_cases hzz : ch = 'z' <;> by_cases hZ : ch = 'Z' <;>
      by_cases hg : ch = 'G' <;> by_cases hp : ch ∈ RegexSourceLanguage.escapedPunctuation <;>
        simp [ha,hzz,hZ,hg,hp]
  cases result : RegexSourceLanguage.escape inside ch with
  | error reason => rfl
  | ok value =>
    cases value with
    | charSet s => rfl
    | literal c =>
      change Except.ok (Escape.literal (match Atom.Escape.canonical.plain.target ch with
        | 48 => canonical.newline | 47 => canonical.carriage | 46 => canonical.tab
        | 45 => canonical.nul | 44 => canonical.backspace | _ => c)) = Except.ok (Escape.literal c)
      split <;> simp_all

structure Image (rows : List String) where
  code : {c : Code // c = canonical}
  decoded : decodeBodies Fix04.PublicPin.pinBodies = some code
  bound : templates.all (fun template => (bodyFor template Fix04.PublicPin.pinBodies).any (·.check rows)) = true

def load (rows : List String) : Option (Image rows) := do
  match h : decodeBodies Fix04.PublicPin.pinBodies with
  | none => none
  | some c =>
    if hb : templates.all (fun t => (bodyFor t Fix04.PublicPin.pinBodies).any (·.check rows)) = true then
      some ⟨c,h,hb⟩ else none

theorem Image.dispatch_exact (im : Image rows) (inside : Bool) (ch : Char) :
    dispatch im.code.val inside ch = RegexSourceLanguage.escape inside ch := by
  rw [im.code.property,EscapeValue13.dispatch_exact]

/-- Replace the old subtraction operation by the Stage 12 decoded graph
while preserving the bound shorthand constructor and domain calls. -/
def linkedComplement {mir : String} (sets : CharsetMatch.Image mir)
    (code : CharsetAdmission12.Program) (alphabet : Alphabet) (ranges : List Interval) :
    Option (Except MatchRelA3Charset.SetFault (List Interval)) := do
  let sh := sets.norm.classes.sh.program
  let domain ← ClassMatch.domain sets.norm.program sh alphabet
  return if sh.universeRight then code.subtract.val.run ranges domain
    else code.subtract.val.run domain ranges

theorem linked_complement_exact {mir : String} (sets : CharsetMatch.Image mir)
    (code : CharsetAdmission12.Program) (alphabet : Alphabet) (ranges : List Interval) :
    linkedComplement sets code alphabet ranges =
      CharsetMatch.complement sets.ops.program sets.norm.program sets.norm.classes.sh.program alphabet ranges := by
  simp only [linkedComplement,CharsetMatch.complement,code.subtract_exact,SetPrimitive.subtract_exact]

def linkedProduce {mir : String} (sets : CharsetMatch.Image mir) (code : CharsetAdmission12.Program)
    (arm : ShorthandRoute.Arm) (alphabet : Alphabet) (allocation : Option UInt64) :
    Option (Except CallFault (List Interval)) := do
  let sh := sets.norm.classes.sh.program
  let base := (ShorthandRoute.construct sh allocation arm.kind).mapError Sum.inl
  guard (arm.optionDest == 21 && arm.next == 31)
  match arm.negate with
  | none =>
    guard (arm.optionArg == arm.dest && arm.dropLocal.isNone)
    return base
  | some neg =>
    guard (neg.base == arm.dest && neg.borrowArg == neg.borrow &&
      neg.parserLocal == 1 && neg.configField == 3 && neg.configLocal == neg.config &&
      neg.alphabetField == 0 && neg.alphabetArg == neg.alphabet && neg.output != arm.dest &&
      arm.optionArg == neg.output && arm.dropLocal == some arm.dest)
    match base with
    | .error fault => return .error fault
    | .ok live => (linkedComplement sets code alphabet live).map (Except.mapError Sum.inr)

theorem linked_produce_exact {mir : String} (sets : CharsetMatch.Image mir) (code : CharsetAdmission12.Program)
    (arm : ShorthandRoute.Arm) (alphabet : Alphabet) (allocation : Option UInt64) :
    linkedProduce sets code arm alphabet allocation =
      CharsetMatch.produce sets.ops.program sets.norm.program sets.norm.classes.sh.program arm alphabet allocation := by
  simp only [linkedProduce,CharsetMatch.produce,linked_complement_exact]
  rfl

def linkedShorthand {mir : String} (sets : CharsetMatch.Image mir) (code : CharsetAdmission12.Program)
    (alphabet : Alphabet) (allocation : Option UInt64) (c : Char) :
    Option (Except CallFault (Option (List Interval))) := do
  let sh := sets.norm.classes.sh.program
  let label := sh.table.target c
  if label = 15 then
    guard (Parser.branchTarget sh.targets "0" == some 34)
    return .ok none
  else
    let (_,arm) ← sh.arms.find? (·.1 == label)
    if sh.commit.accept sh.targets then
      (linkedProduce sets code arm alphabet allocation).map (Except.map some)
    else none

theorem linked_shorthand_exact {mir : String} (sets : CharsetMatch.Image mir) (code : CharsetAdmission12.Program)
    (alphabet : Alphabet) (allocation : Option UInt64) (c : Char) :
    linkedShorthand sets code alphabet allocation c =
      CharsetMatch.runShorthand sets.ops.program sets.norm.program sets.norm.classes.sh.program alphabet allocation c := by
  simp only [linkedShorthand,CharsetMatch.runShorthand,linked_produce_exact]

/-- Values are consumed from the checked cursor receipt. Negative and
positive shorthand intervals come from the bound set implementation,
not from the logical encoding inserted as a replacement for its call. -/
def run {mir : String} (im : Image (Artifact.rows mir)) (esc : EscapeCursor13.Image (Artifact.rows mir))
    (cursor : CursorRoute.Image mir) (sets : CharsetMatch.Image mir) (code : CharsetAdmission12.Program) (a : Address)
    (p : Policy) (inside : Bool) (s : CursorRoute.State) (slash : Nat) :
    Option (Except CallFault (Except Failure NativeLeaf)) := do
  let r ← EscapeCursor13.run esc.code.val cursor s (slash+1)
  match r.item with
  | none => return .ok (.error ⟨.trailingBackslash,r.span⟩)
  | some ch =>
    let result ← linkedShorthand sets code p.alphabet (some a.value) ch
    match result with
    | .error err => return .error err
    | .ok (some ranges) => return .ok (.ok ⟨.inr ranges,r.span,r.next⟩)
    | .ok none =>
      return .ok (match dispatch im.code.val inside ch with
        | .error reason => .error ⟨reason,r.span⟩
        | .ok (.literal v) =>
          if Atom.Escape.literalAllowed im.code.val.flow p v then .ok ⟨.inl v,r.span,r.next⟩
          else .error ⟨.nonAlphabetLiteral,r.span⟩
        | .ok (.charSet _) => .error ⟨.unknownEscape,r.span⟩)

theorem Image.exact {mir : String} (im : Image (Artifact.rows mir)) (esc : EscapeCursor13.Image (Artifact.rows mir))
    (cursor : CursorRoute.Image mir) (sets : CharsetMatch.Image mir) (code : CharsetAdmission12.Program) (a : Address)
    (p : Policy) (inside : Bool) (s : CursorRoute.State) (slash : Nat) (e : Entry)
    (entries : s.entries = RustParserStream.charIndices s.input)
    (width : s.input.utf8ByteSize < 2^64)
    (seen : RustParserStream.peek s.input slash = some e) :
    run im esc cursor sets code a p inside s slash =
      some (.ok ((RustParserLeaves.parseEscape p inside s.input (slash+1)).map (NativeLeaf.encode p))) := by
  unfold run
  rw [esc.exact cursor s entries width slash e seen,im.code.property]
  unfold RustParserLeaves.parseEscape
  cases found : RustParserStream.peek s.input (slash+1) with
  | none => rfl
  | some next =>
    simp only [Bind.bind,Option.bind_some]
    rw [linked_shorthand_exact,CharsetMatch.shorthand_exact,sets.norm.classes.sh.expected,
      ShorthandRoute.run_policy_exact p a inside,EscapeValue13.dispatch_exact]
    cases result : RegexSourceLanguage.escape inside next.character with
    | error reason => rfl
    | ok value =>
      cases value with
      | charSet values => rfl
      | literal c =>
        simp only [MatchRelB2MirShorthandRefine.setOf,Option.map_none,Option.bind_some]
        rw [show canonical.flow = Atom.Escape.canonical from rfl,Atom.Escape.literal_exact]
        unfold RustParserLeaves.literal
        cases RegexSourceLanguage.acceptsChar p c <;> rfl

end RegexRel.SourceMatch.Trust.EscapeValue13
