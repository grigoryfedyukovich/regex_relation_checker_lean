module

public import RegexRel.SourceMatch.Trust.MirPaid14

/-! Prefix of the typed parse entry, with actual constructor, exclusive
receiver, current_offset and uninitialized alternation seed. Neither
the recursive parser nor a completed allocation trace is evaluated on a
denied cursor or seed request. The continuation receives the exact live
receiver and reservation. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirPaidEntry14

open MirPaid14 (Exec Meter lift seed Seed newCut)
open MirBorrow14 (Cell Ref fresh borrow push handle read)
open MirCursor14 (Cursor initial)
open MirCursorModel14 (Related)
open MirClassCursor14 (inspected)
open RegexSourceLanguage (Policy)
open ParserClassTimeline (Cut)

structure Entered where
  cell : Cell (Cursor Policy)
  receiver : Ref
  startByte : Nat
  reservation : Seed

def ready (owner : Nat) (p : Policy) (input : String) : Entered :=
  let init := fresh owner (initial input p)
  ⟨inspected (push init .exclusive),handle init .exclusive,0,MirPaid14.vacantSeed (owner+1)⟩

def seedCut : Cut := .parser ⟨.alternateSeed,1⟩

def begin (m : Meter) (owner : Nat) (p : Policy) (input : String)
    (next : Entered → Exec α) : Exec α :=
  MirPaid14.bind (MirPaid14.newBody m (MirCursor14.createArgs input p)) fun value =>
    match value with
    | .parser s =>
      MirPaid14.bind (lift (borrow (fresh owner s) .exclusive)) fun (r,cell) =>
        MirPaid14.bind (lift (MirSequence14.offset cell r)) fun atStart =>
          MirPaid14.bind (seed m (owner+1)) fun reservation =>
            next ⟨atStart.cell,r,atStart.byte,reservation⟩
    | _ => lift none

theorem cursor_denial (m : Meter) (owner : Nat) (p : Policy) (input : String)
    (next : Entered → Exec α) (short : m.limits .cursorCollect < input.toList.length) :
    begin m owner p input next =
      ⟨[],.error ⟨newCut input,.cursor :: m.parents⟩⟩ := by
  unfold begin
  exact MirPaid14.new_denial m input p short _

theorem offset_at_start (owner : Nat) (p : Policy) (input : String) :
    MirSequence14.offset (push (fresh owner (initial input p)) .exclusive)
      (handle (fresh owner (initial input p)) .exclusive) =
      some ⟨inspected (push (fresh owner (initial input p)) .exclusive),0⟩ := by
  rw [MirSequence14.offset_exact _ _ (initial input p)
    (MirBorrow14.read_new (fresh owner (initial input p)) .exclusive) rfl rfl]
  simp [initial,RustParserStream.currentOffset,RustParserStream.peek,RustParserStream.charIndices,
    String.length_toList]
  cases listEq : input.toList with
  | nil => simp [RustParserStream.charIndicesFrom]; exact String.toList_eq_nil_iff.mp listEq
  | cons h t => simp [RustParserStream.charIndicesFrom]

theorem seed_denial (m : Meter) (owner : Nat) (p : Policy) (input : String)
    (next : Entered → Exec α) (fits : input.toList.length ≤ m.limits .cursorCollect)
    (short : m.limits .alternateSeed = 0) :
    begin m owner p input next =
      ⟨[newCut input],.error ⟨seedCut,.alternate :: m.parents⟩⟩ := by
  unfold begin
  rw [MirPaid14.new_paid m input p fits,MirCursor14.new_exact,MirPaid14.bind_prepend,
    MirPaid14.lift_some]
  dsimp only
  rw [MirBorrow14.borrow_fresh,MirPaid14.lift_some]
  dsimp only
  rw [offset_at_start,MirPaid14.lift_some,MirPaid14.seed_stop m (owner+1) short,MirPaid14.denied_bind]
  rfl

theorem entered (m : Meter) (owner : Nat) (p : Policy) (input : String)
    (next : Entered → Exec α) (fits : input.toList.length ≤ m.limits .cursorCollect)
    (funded : 1 ≤ m.limits .alternateSeed) :
    begin m owner p input next = (next (ready owner p input)).prepend [newCut input,seedCut] := by
  unfold begin
  rw [MirPaid14.new_paid m input p fits,MirCursor14.new_exact,MirPaid14.bind_prepend,
    MirPaid14.lift_some]
  dsimp only
  rw [MirBorrow14.borrow_fresh,MirPaid14.lift_some]
  dsimp only
  rw [offset_at_start,MirPaid14.lift_some,show seed m (owner+1) =
      (lift (some (MirPaid14.vacantSeed (owner+1)))).prepend [seedCut] from
        MirPaid14.seed_paid _ _ funded,MirPaid14.bind_prepend,MirPaid14.lift_some]
  change ((next (ready owner p input)).prepend [seedCut]).prepend [newCut input] = _
  cases h : next (ready owner p input) <;> simp [Journal.Receipt.prepend,h]

theorem ready_live (owner : Nat) (p : Policy) (input : String) :
    read (ready owner p input).cell (ready owner p input).receiver = some (initial input p) := by
  unfold ready
  rw [MirClassCursor14.read_inspected]
  exact MirBorrow14.read_new (fresh owner (initial input p)) .exclusive

end RegexRel.SourceMatch.Trust.MirPaidEntry14
