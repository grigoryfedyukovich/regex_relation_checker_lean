module

public import RegexRel.SourceMatch.Trust.ClassMatch

/-! Decode the first-party intersection and subtraction loops. The block
templates constrain service calls, operand transport, checked arithmetic
and return edges. Execution uses the interval specifications of the vec
and slice services on the decoded loop operands. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.SetPrimitive

open PublicPin (Body pin30293 pin30460)
open ClassCompilation (boundField)
open ShorthandRoute (block edgeText)
open MatchRelA3Charset (BoundField IntersectProgram SubtractProgram pinnedIntersect pinnedSubtract SetFault)

structure Program where
  intersect : IntersectProgram
  subtract : SubtractProgram
  deriving DecidableEq, Repr

def canonical : Program := ⟨pinnedIntersect, pinnedSubtract⟩

def operand (line lead : String) : Option BoundField := do
  let n ← (← edgeText line lead ": u32);").toNat?
  boundField n

def comparison (line lead suffix : String) : Option Bool := do
  match ← edgeText line lead suffix with
  | "Le" => some true
  | "Lt" => some false
  | _ => none

def number (line lead suffix : String) : Option Nat := do
  let n ← (← edgeText line lead suffix).toNat?
  guard (n < 2^32)
  return n

def verifyTemplate (p : Body) (edits : List (String × String)) (image : List String) : Bool :=
  let rewrite := fun (s : String) => edits.foldl (fun (t : String) (old, new) => t.replace old new) s
  let instanceBody := { p with blocks := p.blocks.map fun (b : PublicPin.Block) =>
    ⟨b.statements.map rewrite, rewrite b.terminator⟩ }
  instanceBody.check image

def decodeIntersect (image : List String) : Option IntersectProgram := do
  let rows := Artifact.rows (pin30293.codeAt image)
  let [_, al, bl, _] ← block rows 8 | none
  let [ah, bh, _] ← block rows 9 | none
  let [keep, _] ← block rows 10 | none
  let [ae, be, advance, _] ← block rows 13 | none
  let program : IntersectProgram :=
    ⟨← operand al "_23 = copy (_14.", ← operand bl "_24 = copy (_18.",
      ← operand ah "_26 = copy (_14.", ← operand bh "_27 = copy (_18.",
      ← comparison keep "_28 = " "(copy _22, copy _25);",
      ← operand ae "_33 = copy (_14.", ← operand be "_34 = copy (_18.",
      ← comparison advance "_32 = " "(move _33, move _34);"⟩
  guard (verifyTemplate pin30293 [
    ("_23 = copy (_14.0: u32);", al), ("_24 = copy (_18.0: u32);", bl),
    ("_26 = copy (_14.1: u32);", ah), ("_27 = copy (_18.1: u32);", bh),
    ("_28 = Le(copy _22, copy _25);", keep), ("_33 = copy (_14.1: u32);", ae),
    ("_34 = copy (_18.1: u32);", be), ("_32 = Lt(move _33, move _34);", advance)] image)
  return program

def decodeSubtract (image : List String) : Option SubtractProgram := do
  let rows := Artifact.rows (pin30460.codeAt image)
  let [_, initial, _, _] ← block rows 6 | none
  let [_, upper, _, _, _] ← block rows 11 | none
  let [lower, ending, _, _] ← block rows 12 | none
  let [_, _, fromStart, sub, assertion] ← block rows 14 | none
  let [_, fromEnd, added] ← block rows 17 | none
  let low ← operand lower "_23 = copy ((*_18)."
  let high ← operand upper "_20 = copy ((*_18)."
  -- Both projections of each end of the removed interval must agree.
  guard ((← operand fromStart "_33 = copy ((*_18).") == low)
  guard ((← operand fromEnd "_38 = copy ((*_18).") == high)
  let cut ← number sub "_34 = SubWithOverflow(copy _33, const " "_u32);"
  let successor ← number added "_37 = core::num::<impl u32>::saturating_add(move _38, const "
    "_u32) -> [return: bb18, unwind unreachable];"
  guard (assertion ==
    (r#"assert(!move (_34.1: bool), "attempt to compute `{} - {}`, which would overflow", move _33, const "# ++
      toString cut ++ "_u32) -> [success: bb15, unwind unreachable];"))
  -- Cursor/final-bound and repeated skip/start comparisons have fixed
  -- projections. The two arithmetic instructions carry their own operands.
  guard (initial == "_11 = copy ((*_10).0: u32);" && ending == "_24 = copy ((*_10).1: u32);" &&
    lower == "_23 = copy ((*_18).0: u32);" && upper == "_20 = copy ((*_18).1: u32);")
  guard (verifyTemplate pin30460 [
    ("_34 = SubWithOverflow(copy _33, const 1_u32);", sub),
    (r#"assert(!move (_34.1: bool), "attempt to compute `{} - {}`, which would overflow", move _33, const 1_u32) -> [success: bb15, unwind unreachable];"#,
      assertion),
    ("_37 = core::num::<impl u32>::saturating_add(move _38, const 1_u32) -> [return: bb18, unwind unreachable];",
      added)] image)
  return ⟨.lower, high, low, .upper, cut, successor⟩

def candidate (mir : String) : Option Program := do
  let image := Artifact.rows mir
  return ⟨← decodeIntersect image, ← decodeSubtract image⟩

structure Image (mir : String) where
  program : Program
  extracted : candidate mir = some program
  expected : program = canonical
  intersection : PublicPin.Bound pin30293 (Artifact.rows mir)
  subtraction : PublicPin.Bound pin30460 (Artifact.rows mir)

def attach {mir : String} (classes : ClassCompilation.Image mir) : Option (Image mir) := do
  let p ← match h : candidate mir with
    | some p => some (⟨p, h⟩ : {p : Program // candidate mir = some p})
    | none => none
  if canonicalOperands : p.val = canonical then
    return ⟨p.val, p.property, canonicalOperands,
      classes.bound pin30293 (by simp [ClassCompilation.bodies]),
      classes.bound pin30460 (by simp [ClassCompilation.bodies])⟩
  else none

def decode (mir : String) : Option (Image mir) := do
  let p ← candidate mir
  guard (decide (p = canonical))
  (ClassCompilation.decode mir).bind attach

/-- Vec indexing is represented by the current pair of suffix heads. The
captured index increments consume one cell of the selected suffix. -/
def intersect (p : Program) (left right : List Interval) : Except SetFault (List Interval) :=
  p.intersect.execute left right

/-- Each source interval gets a fresh iterator over the removed ranges.
The split prefix is appended before advancing the saturating cursor. -/
def subtract (p : Program) (source removed : List Interval) : Except SetFault (List Interval) :=
  p.subtract.execute source removed

theorem intersect_exact {mir : String} (im : Image mir) (left right : List Interval) :
    intersect im.program left right = pinnedIntersect.execute left right := by
  rw [im.expected]
  rfl

theorem subtract_exact {mir : String} (im : Image mir) (source removed : List Interval) :
    subtract im.program source removed = pinnedSubtract.execute source removed := by
  rw [im.expected]
  rfl

theorem no_overflow_step {index length : Nat} (valid : index < length) (fit : length < 2^64) :
    index + 1 < 2^64 :=
  MatchRelA3Charset.intersection_index_fit valid fit

theorem cut_succeeds {mir : String} (im : Image mir) (cursor start : Nat) (lt : cursor < start) :
    im.program.subtract.cut cursor start = .ok [⟨cursor, start - 1⟩] := by
  rw [im.expected]
  have positive : 1 ≤ start := by omega
  have ordered : cursor ≤ start - 1 := by omega
  simp [canonical, pinnedSubtract, SubtractProgram.cut, lt, positive, ordered]

end RegexRel.SourceMatch.Trust.SetPrimitive
