module

public import RegexRel.SourceMatch.Trust.GroupCaller13
public import RegexRel.SourceMatch.Trust.EscapeValue13

/-! The atom's initial bump, result tag, scalar discriminator and UTF-8
extent are recovered from the captured body. This projection is separate
from the residual leaf services. The group branch is linked to the
reached group caller, not a separately supplied group implementation. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.AtomDispatch13

open PublicPin (Body pin56131 pin56668)
open CharsetGraph12 (bodyFor certify)
open RustParserStream (Entry sourceSpan)
open RustParserRecursive (Parsed)
open RustAstAdapter (Span)

structure Code where
  result : RepeatGuard10.Switch
  scalar : RepeatGuard10.Switch
  deriving DecidableEq, Repr

def canonical : Code :=
  ⟨⟨[(0,5),(1,6)],4⟩,⟨[(40,17),(91,16),(46,15),(92,14),(94,13),(36,12),
    (42,11),(43,11),(63,11),(123,11),(41,10)],9⟩⟩

def read (b closure : Body) : Option Code := do
  guard (b.blocks.length == pin56131.blocks.length &&
    EscapeValue13.wiring b pin56131 [0,1,2,4,5,6,7,9,10,11,12,13,14,15,16,
      54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,71] &&
    closure.blocks.length == pin56668.blocks.length &&
    EscapeValue13.wiring closure pin56668 [0,1,2,3,4])
  let tag ← b.blocks[3]?
  let scalar ← b.blocks[8]?
  guard (tag.statements == ["_8 = discriminant(_4);"] &&
    scalar.statements == ["_11 = move (_13.0: usize);"])
  return ⟨← ParserControls13.readSwitch tag.terminator "switchInt(move _8) -> [",
    ← ParserControls13.readSwitch scalar.terminator "switchInt(copy _3) -> ["⟩

def templates : List Body := [pin56131,pin56668]

def decodeBodies (bs : List Body) : Option {c : Code // c = canonical} := do
  certify canonical (read (← bodyFor pin56131 bs) (← bodyFor pin56668 bs))

def admit (bs : List Body) : Bool := (decodeBodies bs).isSome

structure Image (rows : List String) where
  code : {c : Code // c = canonical}
  decoded : decodeBodies Fix04.PublicPin.pinBodies = some code
  bound : templates.all (fun t => (bodyFor t Fix04.PublicPin.pinBodies).any (·.check rows)) = true

def load (rows : List String) : Option (Image rows) := do
  match h : decodeBodies Fix04.PublicPin.pinBodies with
  | none => none
  | some c => if hb : templates.all (fun t => (bodyFor t Fix04.PublicPin.pinBodies).any (·.check rows)) = true then
      some ⟨c,h,hb⟩ else none

def destination (ch : Char) : Nat :=
  if ch = '(' then 17 else if ch = '[' then 16 else if ch = '.' then 15
  else if ch = '\\' then 14 else if ch = '^' then 13 else if ch = '$' then 12
  else if ch = '*' then 11 else if ch = '+' then 11 else if ch = '?' then 11
  else if ch = '{' then 11 else if ch = ')' then 10 else 9

theorem dispatch_exact (ch : Char) : canonical.scalar.target ch.toNat = destination ch := by
  have tag (n : Nat) (c : Char) (hn : n = c.toNat) :
      (ch.toNat == n) = decide (ch = c) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,decide_eq_true_eq,hn,Char.toNat_inj]
  simp only [canonical,RepeatGuard10.Switch.target,List.lookup,destination]
  rw [tag 40 '(' rfl,tag 91 '[' rfl,tag 46 '.' rfl,tag 92 '\\' rfl,
    tag 94 '^' rfl,tag 36 '$' rfl,tag 42 '*' rfl,tag 43 '+' rfl,
    tag 63 '?' rfl,tag 123 '{' rfl,tag 41 ')' rfl]
  repeat' (split <;> simp_all)

structure Reached where
  dest : Nat
  item : Entry
  span : Span
  next : Nat
  deriving DecidableEq

def route {mir : String} (im : Image (Artifact.rows mir))
    (cursor : CursorRoute.Image mir) (s : CursorRoute.State) (i : Nat) : Option (Option Reached) := do
  let bump ← CursorRoute.bump cursor.program {s with pos := i}
  match im.code.val.result.target (if bump.item.isSome then 0 else 1),bump.item with
  | 6,none => return none
  | 5,some e =>
    let finish ← CursorRoute.checked .add e.offset e.character.utf8Size
    return some ⟨im.code.val.scalar.target e.character.toNat,e,⟨e.offset,finish⟩,bump.next⟩
  | _,_ => none

theorem Image.route_exact {mir : String} (im : Image (Artifact.rows mir))
    (cursor : CursorRoute.Image mir) (s : CursorRoute.State)
    (entries : s.entries = RustParserStream.charIndices s.input)
    (width : s.input.utf8ByteSize < 2^64) (i : Nat) :
    route im cursor s i = some ((RustParserStream.peek s.input i).map fun e =>
      ⟨destination e.character,e,sourceSpan s.input i (i+1),i+1⟩) := by
  unfold route
  rw [CursorRoute.bump_exact cursor s entries width,im.code.property]
  cases seen : RustParserStream.peek s.input i with
  | none => rfl
  | some e =>
    have fit := Parser.trailing_stop_fits s.input i e width seen
    have step := RustParserStream.bump_success s.input i e seen
    change e.offset + e.character.utf8Size < 18446744073709551616 at fit
    simp [canonical,RepeatGuard10.Switch.target,CursorRoute.checked,fit,sourceSpan,step.2.2.2.1,← step.2.2.1,
      ← dispatch_exact]

end RegexRel.SourceMatch.Trust.AtomDispatch13
