module

public import RegexRel.SourceMatch.Trust.EscapeValue13
public import RegexRel.SourceMatch.Trust.PackedLabel

/-! Decode constructor, normalization, and membership operands directly
from the selected body table. The interpreted normal forms and packed
binary search are the existing verified implementations; the additional
gate binds the decoded fields to the same captured rows, and refuses
changed fields before that local execution. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.CharsetInputs13

open PublicPin (Body pin29140 pin29484 pin29550 pin29690 pin29951 pin30018)
open CharsetGraph12 (bodyFor certify)
open MatchRelA1MirDecode (Lookup)
open MatchRelA1Image (Comparison Field)
open RustAstAdapter (CheckedSet)
open ShorthandRoute (block edgeText)

abbrev Order := SpanOperands13.Order

def readField : String → Option Field
  | "0" => some .start
  | "1" => some .finish
  | _ => none

def cmp : ParserBranch12.Compare → Option Comparison
  | .lt => some .lt
  | .le => some .le
  | .gt => some .gt
  | .ge => some .ge
  | _ => none

def lookupRead (b closure : Body) : Option Lookup := do
  guard (b.blocks.length == 8 && closure.blocks.length == 1 &&
    EscapeValue13.wiring b pin29951 [0,1,5,7])
  let guardBlock ← b.blocks[2]?
  let sub ← b.blocks[3]?
  let short ← b.blocks[4]?
  let endBlock ← b.blocks[6]?
  let [predicate] := closure.blocks | none
  let [predicateProjection,capture,deref,operation] := predicate.statements | none
  guard (capture == "_5 = no_retag copy ((*_1).0: &u32);" && deref == "_4 = copy (*_5);" &&
    predicate.terminator == "return;")
  let predField ← readField (← edgeText predicateProjection "_3 = copy ((*_2)." ": u32);")
  let (pc,a,bv) ← ParserBranch12.assignment operation "_0"
  guard (a == "move _3" && bv == "move _4")
  let [condition] := guardBlock.statements | none
  let (gc,a,bv) ← ParserBranch12.assignment condition "_9"
  guard (a == "copy _4")
  let threshold ← ParserBranch12.natConst bv
  let onTrue ← if guardBlock.terminator == "switchInt(move _9) -> [0: bb4, otherwise: bb3];" then some true
    else if guardBlock.terminator == "switchInt(move _9) -> [0: bb3, otherwise: bb4];" then some false else none
  let [borrow,arithmetic] := sub.statements | none
  guard (borrow == "_12 = &((*_1).0: std::vec::Vec<charset::Interval>);")
  let offset ← (← edgeText arithmetic "_14 = SubWithOverflow(copy _4, const " "_usize);").toNat?
  guard (sub.terminator == ("assert(!move (_14.1: bool), \"attempt to compute `{} - {}`, which would overflow\", copy _4, const " ++
      toString offset ++ "_usize) -> [success: bb5, unwind unreachable];"))
  let [result] := short.statements | none
  guard (short.terminator == "goto -> bb7;")
  let shortResult ← if result == "_0 = const false;" then some false else
    if result == "_0 = const true;" then some true else none
  let [endpoint,compare] := endBlock.statements | none
  guard (endBlock.terminator == "goto -> bb7;")
  let field ← readField (← edgeText endpoint "_10 = copy ((*_11)." ": u32);")
  let (ec,a,bv) ← ParserBranch12.assignment compare "_0"
  guard (a == "move _10" && bv == "copy _3")
  return ⟨predField,← cmp pc,threshold,← cmp gc,onTrue,offset,field,← cmp ec,shortResult⟩

abbrev NormCode := ClassMatch.Normalization.Program

def normRead (b closure : Body) : Option NormCode := do
  guard (b.blocks.length == pin29550.blocks.length && closure.blocks.length == 1 &&
    EscapeValue13.wiring b pin29550 [0,1,2,3,4,5,6,8,9,11,17,18])
  let rows := Artifact.rows b.program
  let [dropIter] ← block rows 10 | none
  let release := (edgeText dropIter "drop(_10) -> [return: bb" ", unwind unreachable];").bind String.toNat?
  return ⟨← ClassMatch.Normalization.readKey (Artifact.rows closure.program),
    ← ClassMatch.Normalization.readMerge rows,← Parser.branchPairs rows 13,
    ← Parser.branchPairs rows 18,← Parser.branchPairs rows 20,release⟩

structure Constructor where
  compare : ParserBranch12.Compare
  test : RepeatGuard10.Switch
  fields : Order
  input : Order
  deriving DecidableEq, Repr

def canonicalConstructor : Constructor :=
  ⟨.le,⟨[(0,1)],2⟩,.forward,.forward⟩

def constructorRead (b fromBody : Body) : Option Constructor := do
  guard (b.blocks.length == 3 && fromBody.blocks.length == pin29484.blocks.length &&
    EscapeValue13.wiring b pin29140 [1] &&
    EscapeValue13.wiring fromBody pin29484 [0,2,3,4,5])
  let branch ← b.blocks[0]?
  let ret ← b.blocks[2]?
  let [line] := branch.statements | none
  let (compare,a,bv) ← ParserBranch12.assignment line "_3"
  guard (a == "copy _1" && bv == "copy _2" && ret.terminator == "return;")
  let fields ← if ret.statements == ["_0 = Interval { start: copy _1, end: copy _2 };"] then some .forward
    else if ret.statements == ["_0 = Interval { start: copy _2, end: copy _1 };"] then some .reverse else none
  let call ← fromBody.blocks[1]?
  guard (call.statements == ["_6 = copy _1 as u32 (IntToInt);","_7 = copy _2 as u32 (IntToInt);"])
  let input ← if call.terminator == "_5 = Interval::new(move _6, move _7) -> [return: bb2, unwind unreachable];" then some .forward
    else if call.terminator == "_5 = Interval::new(move _7, move _6) -> [return: bb2, unwind unreachable];" then some .reverse else none
  return ⟨compare,← ParserControls13.readSwitch branch.terminator "switchInt(move _3) -> [",fields,input⟩

structure Code where
  lookup : Lookup
  norm : NormCode
  ctor : Constructor
  deriving DecidableEq, Repr

def canonical : Code := ⟨MatchRelA1MirCaptured.captured,ClassMatch.Normalization.canonical,canonicalConstructor⟩

def templates : List Body := [pin29140,pin29484,pin29550,pin29690,pin29951,pin30018]

def read (bs : List Body) : Option Code := do
  return ⟨← lookupRead (← bodyFor pin29951 bs) (← bodyFor pin30018 bs),
    ← normRead (← bodyFor pin29550 bs) (← bodyFor pin29690 bs),
    ← constructorRead (← bodyFor pin29140 bs) (← bodyFor pin29484 bs)⟩

def decodeBodies (bs : List Body) : Option {p : Code // p = canonical} := certify canonical (read bs)

def admit (bs : List Body) : Bool := (decodeBodies bs).isSome

structure Image (rows : List String) where
  code : {p : Code // p = canonical}
  decoded : decodeBodies Fix04.PublicPin.pinBodies = some code
  bound : templates.all (fun t => (bodyFor t Fix04.PublicPin.pinBodies).any (·.check rows)) = true

def load (rows : List String) : Option (Image rows) := do
  match h : decodeBodies Fix04.PublicPin.pinBodies with
  | none => none
  | some p =>
    if hb : templates.all (fun t => (bodyFor t Fix04.PublicPin.pinBodies).any (·.check rows)) = true then
      some ⟨p,h,hb⟩ else none

def interval (p : Constructor) (lo hi : Nat) : Option Interval :=
  if p.test.target (if p.compare.run lo hi then 1 else 0) = 2 then
    let r := p.fields.run lo hi
    some ⟨r.start,r.stop⟩
  else none

theorem Image.interval_exact (im : Image rows) (lo hi : Nat) :
    interval im.code.val.ctor lo hi = if lo ≤ hi then some ⟨lo,hi⟩ else none := by
  rw [im.code.property]
  by_cases ordered : lo ≤ hi <;> simp [interval,canonical,canonicalConstructor,ParserBranch12.Compare.run,
    RepeatGuard10.Switch.target,SpanOperands13.Order.run,ordered]

def fromInterval (p : Code) (lo hi : Scalar) : Option (List Interval) := do
  let ordered := p.ctor.input.run lo.val hi.val
  let value ← interval p.ctor ordered.start ordered.stop
  ClassMatch.Normalization.run p.norm [value]

theorem Image.normalize_exact (im : Image rows) (xs : List Interval) :
    ClassMatch.Normalization.run im.code.val.norm xs = some (MatchRelA3Charset.pinnedNormalize.run xs) := by
  rw [im.code.property]
  exact ClassMatch.Normalization.run_exact xs

theorem Image.from_interval_exact (im : Image rows) (lo hi : Scalar) :
    fromInterval im.code.val lo hi = RustCharsetPrimitives.checkedRange lo hi := by
  unfold fromInterval
  rw [im.code.property]
  change (do
    let i ← interval canonicalConstructor lo.val hi.val
    ClassMatch.Normalization.run ClassMatch.Normalization.canonical [i]) = _
  have correct := im.interval_exact lo.val hi.val
  rw [im.code.property] at correct
  change interval canonicalConstructor lo.val hi.val = _ at correct
  rw [correct]
  unfold RustCharsetPrimitives.checkedRange
  by_cases ordered : lo.val ≤ hi.val
  · simp only [ordered,ite_true,Bind.bind,Option.bind_some,ClassMatch.Normalization.run_exact,
      RustCharsetPrimitives.range,MatchRelA3Charset.pinned_normalize_exact]
  · simp [ordered]

theorem Image.lookup_exact (im : Image rows) (xs : CheckedSet) (ch : Scalar) :
    PackedLabel.contains im.code.val.lookup xs ch = some (RustIntervals.test xs.val ch) := by
  rw [im.code.property]
  change PackedLabel.contains MatchRelA1MirCaptured.captured xs ch = _
  rw [PackedLabel.contains_exact,Execution.runBody_eq,MatchRelA1MirRefine.captured_eval]
  rfl

theorem Image.membership (im : Image rows) (xs : CheckedSet) (ch : Scalar) :
    PackedLabel.contains im.code.val.lookup xs ch = some true ↔ ∃ edge ∈ xs.val, edge.contains ch = true := by
  rw [im.lookup_exact]
  simpa only [Option.some.injEq] using RustIntervals.test_iff xs.val ch xs.property.1 xs.property.2

end RegexRel.SourceMatch.Trust.CharsetInputs13
