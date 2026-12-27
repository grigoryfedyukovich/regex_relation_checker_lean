module

public import RegexRel.SourceMatch.Trust.MirCursorBridge14
public import RegexRel.SourceMatch.Trust.EscapeCursor13

/-! Execute the escape cursor prefix using the same live mutable receiver
for the preceding byte read and the actual typed bump. The returned
character, end index and byte span cannot be chosen independently.
Arithmetic and tuple-field selection retain the admitted escape body
operands. This is a local execution, not a proof of native allocation. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirEscapeCursor14

open MirBorrow14 (Cell Ref read)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related updated advance)
open RustParserStream (Entry sourceSpan)
open EscapeCursor13 (Code Receipt)

structure Result (cfg : Type) where
  cell : Cell (Cursor cfg)
  receipt : Receipt

def run (code : Code) (c : Cell (Cursor cfg)) (r : Ref) : Option (Result cfg) := do
  let before ← read c r
  let initial := EscapeCursor13.previousByte code (MirCursorBridge14.state before) before.pos
  let bumped ← MirBump14.body c (MirBump14.parentArgs r)
  let after ← read bumped.cell r
  let receipt : Option Receipt :=
    match code.branch.target (if bumped.item.isSome then 1 else 0),bumped.item with
    | 11,none => some ⟨none,code.absentOrder.run initial before.input.utf8ByteSize,after.pos⟩
    | 10,some entry =>
      (CursorRoute.checked .add entry.offset entry.character.utf8Size).map
        (fun stop => ⟨some entry.character,code.presentOrder.run initial stop,after.pos⟩)
    | _,_ => none
  receipt.map (fun out => ⟨bumped.cell,out⟩)

theorem transfer (im : CursorRoute.Image mir) (code : Code) (c : Cell (Cursor cfg)) (r : Ref)
    (s : Cursor cfg) (live : read c r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64) :
    run code c r =
      (EscapeCursor13.run code im (MirCursorBridge14.state s) s.pos).map
        (fun out => ⟨updated c s,out⟩) := by
  let state := MirCursorBridge14.state s
  have scalarWidth := Nat.lt_of_le_of_lt (MatchRelB2MirSafety.scalar_count_input s.input) width
  have bump := MirCursorModel14.bump_model c r s live exclusive related scalarWidth
  have next := MirCursorModel14.read_updated c r s live
  have route := CursorRoute.bump_exact im state related width s.pos
  change CursorRoute.bump im.program {state with pos := s.pos} =
    (match RustParserStream.peek s.input s.pos with
      | none => some ⟨none,s.pos,[0,1,2,5]⟩
      | some e => some ⟨some e,s.pos+1,[0,1,2,3,4,5]⟩) at route
  unfold run EscapeCursor13.run
  rw [live,bump]
  simp only [Bind.bind,Option.bind_some]
  rw [next]
  change _ = (do
    let consumed ← CursorRoute.bump im.program {state with pos := s.pos}
    match code.branch.target (if consumed.item.isSome then 1 else 0),consumed.item with
    | 11,none => pure (⟨none,code.absentOrder.run (EscapeCursor13.previousByte code state s.pos) state.input.utf8ByteSize,consumed.next⟩ : Receipt)
    | 10,some entry =>
      let stop ← CursorRoute.checked .add entry.offset entry.character.utf8Size
      pure (⟨some entry.character,code.presentOrder.run (EscapeCursor13.previousByte code state s.pos) stop,consumed.next⟩ : Receipt)
    | _,_ => none).map (fun out => (⟨updated c s,out⟩ : Result cfg))
  rw [route]
  cases seen : RustParserStream.peek s.input s.pos <;>
    simp [RustParserStream.bump,seen,advance,state,MirCursorBridge14.state]
  all_goals split <;> simp_all [Option.map, Option.bind]
  all_goals rename_i entry tag eq
  all_goals cases checked : CursorRoute.checked .add entry.offset entry.character.utf8Size <;> rfl

/-- On the actual reached escape prefix, the typed cursor returns the
same span and item as the logical UTF-8 stream, with its original
exclusive receiver retained. -/
theorem reached (image : EscapeCursor13.Image (Artifact.rows mir)) (im : CursorRoute.Image mir)
    (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg) (slash : Nat) (e : Entry)
    (live : read c r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64)
    (afterSlash : s.pos = slash+1) (seen : RustParserStream.peek s.input slash = some e) :
    run image.code.val c r = some
      ⟨updated c s,match RustParserStream.peek s.input (slash+1) with
        | none => ⟨none,sourceSpan s.input slash (slash+1),slash+1⟩
        | some next => ⟨some next.character,sourceSpan s.input slash (slash+1+1),slash+1+1⟩⟩ := by
  rw [transfer im image.code.val c r s live exclusive related width,afterSlash]
  exact congrArg (Option.map (fun out => (⟨updated c s,out⟩ : Result cfg)))
    (image.exact im (MirCursorBridge14.state s) related width slash e seen)

theorem receiver (im : CursorRoute.Image mir) (code : Code) (c : Cell (Cursor cfg)) (r : Ref)
    (s : Cursor cfg) (result : Result cfg)
    (live : read c r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64)
    (returned : run code c r = some result) :
    read result.cell r = some (advance s) ∧ result.cell.loans = c.loans ∧
      result.cell.next = c.next+1 := by
  rw [transfer im code c r s live exclusive related width] at returned
  cases h : EscapeCursor13.run code im (MirCursorBridge14.state s) s.pos with
  | none => simp [h] at returned
  | some out =>
    simp [h] at returned
    subst result
    exact ⟨MirCursorModel14.read_updated c r s live,rfl,rfl⟩

end RegexRel.SourceMatch.Trust.MirEscapeCursor14
