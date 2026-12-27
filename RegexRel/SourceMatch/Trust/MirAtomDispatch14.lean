module

public import RegexRel.SourceMatch.Trust.MirClassCursor14
public import RegexRel.SourceMatch.Trust.AtomDispatch13

/-! The atom dispatcher consumes one actual typed bump. Both the
Result tag and scalar switch are computed from the returned entry.
The resulting span and next index come from that same entry/receiver.
All subsequent typed atom arms can use this shared receipt instead
of reconstructing an independent scalar or issuing another bump. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirAtomDispatch14

open MirBorrow14 (Cell Ref read)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related updated advance)
open RustParserStream (Entry sourceSpan)

structure Result (cfg : Type) where
  cell : Cell (Cursor cfg)
  reached : Option AtomDispatch13.Reached

def route {mir : String} (i : AtomDispatch13.Image (Artifact.rows mir))
    (c : Cell (Cursor cfg)) (r : Ref) : Option (Result cfg) := do
  let bumped ← MirBump14.body c (MirBump14.parentArgs r)
  let next ← read bumped.cell r
  match i.code.val.result.target (if bumped.item.isSome then 0 else 1),bumped.item with
  | 6,none => return ⟨bumped.cell,none⟩
  | 5,some e =>
    let finish ← CursorRoute.checked .add e.offset e.character.utf8Size
    return ⟨bumped.cell,some ⟨i.code.val.scalar.target e.character.toNat,e,⟨e.offset,finish⟩,next.pos⟩⟩
  | _,_ => none

theorem route_exact {mir : String} (i : AtomDispatch13.Image (Artifact.rows mir))
    (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg)
    (live : read c r = some s) (exclusive : r.loan.kind = .exclusive) (related : Related s)
    (width : s.input.utf8ByteSize < 2^64) :
    route i c r = some ⟨updated c s,(RustParserStream.peek s.input s.pos).map fun e =>
      ⟨AtomDispatch13.destination e.character,e,sourceSpan s.input s.pos (s.pos+1),s.pos+1⟩⟩ := by
  unfold route
  rw [MirCursorModel14.bump_model c r s live exclusive related
    (Nat.lt_of_le_of_lt (MatchRelB2MirSafety.scalar_count_input s.input) width)]
  simp only [Bind.bind,Option.bind_some]
  rw [MirCursorModel14.read_updated c r s live,i.code.property]
  cases seen : RustParserStream.peek s.input s.pos with
  | none => simp [RustParserStream.bump,seen,AtomDispatch13.canonical,RepeatGuard10.Switch.target,List.lookup]
  | some e =>
    have fit := Parser.trailing_stop_fits s.input s.pos e width seen
    have step := RustParserStream.bump_success s.input s.pos e seen
    change e.offset + e.character.utf8Size < 18446744073709551616 at fit
    simp [RustParserStream.bump,advance,seen,AtomDispatch13.canonical,RepeatGuard10.Switch.target,
      CursorRoute.checked,fit,sourceSpan,step.2.2.2.1,← step.2.2.1,← AtomDispatch13.dispatch_exact]

theorem transfer {mir : String} (i : AtomDispatch13.Image (Artifact.rows mir)) (im : CursorRoute.Image mir)
    (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg)
    (live : read c r = some s) (exclusive : r.loan.kind = .exclusive) (related : Related s)
    (width : s.input.utf8ByteSize < 2^64) :
    (route i c r).map (·.reached) = AtomDispatch13.route i im (MirCursorBridge14.state s) s.pos := by
  rw [route_exact i c r s live exclusive related width,
    i.route_exact im (MirCursorBridge14.state s) related width s.pos]
  rfl

end RegexRel.SourceMatch.Trust.MirAtomDispatch14
