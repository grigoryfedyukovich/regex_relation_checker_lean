module

public import RegexRel.SourceMatch.Trust.TypedRegions14
public import RegexRel.SourceMatch.Trust.CursorRoute

/-! A commuting projection from the typed parser cells/frames to the
existing checked cursor image. The relation is preserved by repeated
consumption and is not restricted to a fixed example or bounded fuel. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirCursorBridge14

open MirCursor14 (Cursor Value)
open MirBorrow14 (Cell Ref read)
open RustParserStream (Entry)
open MirCursorModel14 (Related)

def state (s : Cursor cfg) : CursorRoute.State := ⟨s.input,s.entries,s.pos⟩

def parserView : Value cfg → Option CursorRoute.State
  | .parser s => some (state s)
  | _ => none

def peekView : Value cfg → Option (Option Entry)
  | .optionalEntry e => some e
  | _ => none

def indexView : Value cfg → Option Nat
  | .index n => some n
  | _ => none

def consumeView (r : MirBump14.Result cfg) : Option CursorRoute.Consumption := do
  let s ← r.cell.contents
  return ⟨r.item,s.pos,r.blocks⟩

theorem init_transfer (im : CursorRoute.Image mir) (input : String) (data : cfg) :
    (MirCursor14.newBody (MirCursor14.createArgs input data)).bind parserView =
      CursorRoute.init im.program input := by
  rw [MirCursor14.new_exact,CursorRoute.init_exact]
  rfl

theorem peek_transfer (im : CursorRoute.Image mir) (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg)
    (live : read c r = some s) (shared : r.loan.kind = .shared) (related : Related s) :
    (MirCursor14.peekBody c (MirCursor14.peekArgs r)).bind peekView =
      CursorRoute.peek im.program (state s) := by
  rw [MirCursorModel14.peek_model c r s live shared related]
  exact (CursorRoute.peek_exact im (state s) related s.pos).symm

theorem ahead_transfer (im : CursorRoute.Image mir) (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg)
    (d : Nat) (live : read c r = some s) (shared : r.loan.kind = .shared) (related : Related s) :
    (MirCursor14.aheadBody c (MirCursor14.aheadArgs r d)).bind peekView =
      CursorRoute.peekN im.program (state s) d := by
  rw [MirCursorModel14.ahead_model c r s d live shared related]
  have exactRoute := CursorRoute.ahead_exact im (state s) related s.pos d
  change CursorRoute.peekN im.program (state s) d =
    (if s.pos+d < 2^64 then some (RustParserStream.peekN s.input s.pos d) else none) at exactRoute
  rw [exactRoute]
  by_cases h : s.pos+d < 18446744073709551616 <;> simp [h,peekView]

theorem offset_transfer (im : CursorRoute.Image mir) (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg)
    (live : read c r = some s) (shared : r.loan.kind = .shared) (related : Related s) :
    (MirOffset14.body c (MirCursor14.peekArgs r)).bind indexView =
      CursorRoute.offset im.program (state s) := by
  rw [MirCursorModel14.offset_model c r s live shared related]
  exact (CursorRoute.offset_exact im (state s) related s.pos).symm

theorem bump_transfer (im : CursorRoute.Image mir) (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg)
    (live : read c r = some s) (exclusive : r.loan.kind = .exclusive) (related : Related s)
    (width : s.input.utf8ByteSize < 2^64) :
    (MirBump14.body c (MirBump14.parentArgs r)).bind consumeView =
      CursorRoute.bump im.program (state s) := by
  have scalarWidth := Nat.lt_of_le_of_lt (MatchRelB2MirSafety.scalar_count_input s.input) width
  rw [MirCursorModel14.bump_model c r s live exclusive related scalarWidth]
  have exactRoute := CursorRoute.bump_exact im (state s) related width s.pos
  change CursorRoute.bump im.program (state s) =
    (match RustParserStream.peek s.input s.pos with
      | none => some ⟨none,s.pos,[0,1,2,5]⟩
      | some e => some ⟨some e,s.pos+1,[0,1,2,3,4,5]⟩) at exactRoute
  rw [exactRoute]
  cases observed : RustParserStream.peek s.input s.pos <;>
    simp [consumeView,MirCursorModel14.updated,MirCursorModel14.advance,MirCursorModel14.trace,
      RustParserStream.bump,observed]

end RegexRel.SourceMatch.Trust.MirCursorBridge14
