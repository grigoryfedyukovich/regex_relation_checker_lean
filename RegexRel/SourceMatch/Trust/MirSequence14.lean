module

public import RegexRel.SourceMatch.Trust.MirParsed14

/-! Live receiver and sequence publication, along with the typed shared
current_offset call used by the captured sequence finalizers. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirSequence14

open MirBorrow14 (Cell Ref read active push handle reborrowShared release)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related)
open MirClassCursor14 (inspected)
open MirClassItem14 (finalCell)
open RegexSourceLanguage (Policy)
open RustParserRecursive (Sequence)
open ParserSites (Result)
open RustParserStream (currentOffset)

structure SeqResult where
  cell : Cell (Cursor Policy)
  seq : Sequence

abbrev Service := Cell (Cursor Policy) → Ref → Option (Result SeqResult)

def projected (c : Cell (Cursor Policy)) (s : Cursor Policy) (n : Nat)
    (out : Result Sequence) : Result SeqResult :=
  out.map (fun x => ⟨finalCell c s n x.next,x⟩)

def ServiceRefines (run : Service) (p : Policy) (input : String)
    (model : Nat → Result Sequence) : Prop :=
  ∀ (c : Cell (Cursor Policy)) (r : Ref) (s : Cursor Policy),
    read c r = some s → r.loan.kind = .exclusive → Related s →
    s.input.utf8ByteSize < 2^64 → s.input = input → s.config = p →
    ∃ n, run c r = some (projected c s n (model s.pos))

theorem final_compose (c : Cell (Cursor cfg)) (s : Cursor cfg) (n m i j : Nat) :
    finalCell (finalCell c s n i) {s with pos := i} m j = finalCell c s (n+m) j := by
  simp [finalCell,Nat.add_assoc]

theorem final_inspected (c : Cell (Cursor cfg)) (s : Cursor cfg) (n i : Nat) :
    finalCell (inspected c) s n i = finalCell c s (1+n) i := by
  simp [finalCell,inspected,Nat.add_assoc]

theorem inspected_final (c : Cell (Cursor cfg)) (s : Cursor cfg)
    (live : read c r = some s) : inspected c = finalCell c s 1 s.pos := by
  have content : c.contents = some s := by
    unfold MirBorrow14.read at live
    split at live <;> [exact live; contradiction]
  cases c
  cases s
  simp_all [inspected,finalCell]

structure Offset (cfg : Type) where
  cell : Cell (Cursor cfg)
  byte : Nat

def offset (c : Cell (Cursor cfg)) (r : Ref) : Option (Offset cfg) := do
  guard (r.loan.kind = .exclusive)
  let (child,locked) ← reborrowShared c r
  let .index byte ← MirOffset14.body locked (MirCursor14.peekArgs child) | none
  let parent ← release locked child
  return ⟨parent,byte⟩

theorem offset_exact (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg)
    (live : read c r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) :
    offset c r = some ⟨inspected c,currentOffset s.input s.pos⟩ := by
  have issued : active c r = true := by
    unfold MirBorrow14.read at live
    split at live <;> [assumption; contradiction]
  have content : c.contents = some s := by simpa [MirBorrow14.read,issued] using live
  have child : read (push c .shared) (handle c .shared) = some s :=
    (MirBorrow14.read_new c .shared).trans content
  have returned := MirOffset14.offset_exact (push c .shared) (handle c .shared) s child rfl
  change s.entries = RustParserStream.charIndices s.input at related
  rw [related] at returned
  change MirOffset14.body (push c .shared) (MirCursor14.peekArgs (handle c .shared)) =
    some (.index (currentOffset s.input s.pos)) at returned
  unfold offset
  simp [exclusive,reborrowShared,issued,content,returned,MirBorrow14.child_release,inspected]

theorem projected_map (c : Cell (Cursor Policy)) (s : Cursor Policy) (n : Nat)
    (out : Result Sequence) : (projected c s n out).map (·.seq) = out := by cases out <;> rfl

end RegexRel.SourceMatch.Trust.MirSequence14
