module

public import RegexRel.SourceMatch.Trust.NativeJointSpare14

public import RegexRel.SourceMatch.Trust.NativeJointLabel14

/-! An admitted first dot produces an owned, normalized label accessible
through the parts payload. The caller need not supply a label invariant. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointDotRead14

open NativeJointLabel14 (Label)
open NativeJointCursor14 (Active start reattach)
open NativeJointStart14 (advanced)
open NativeJointRoute14 (Admission)
open NativeJointPaid14 (run)
open NativeVecPayRoot14 (price DotReport)
open NativeVecPayStore14 (State Space withArena request relocated)
open NativeVecPayCaller14 (atEntry liftPush)
open NativeVecPayRoute14 (quote)
open NativeRootRoute14 (Program)
open NativeRootEntry14 (expected concatBase)
open NativeConcatFrame14 (childBase)
open NativeRepeatDot14 (Payload span)
open NativeParserFrame14 (repeatFrame)
open NativeRepeatReturn14 (Expr)
open MirPaid14 (Meter newCut)
open MirPaidEntry14 (seedCut)
open MirCursor14 (initial)
open RustParserStream (peek Entry)
open RegexSourceLanguage (Policy)

set_option maxHeartbeats 1200000 in
theorem execute (im : Program raw manifest) {m : Meter} {frame cap funds : Nat}
    {p : Policy} {input : String}
    (h : Admission m frame cap p input) {e : Entry} (first : peek input 0 = some e)
    (dot : e.character = '.') (plain : NativeConcatApply14.bare {initial input p with pos := 1})
    (paid : price p+160 ≤ funds) :
    ∃ r out x, run im m frame cap funds p input =
        .ok ⟨[newCut input,seedCut],.ok (some r)⟩ ∧
      r.outcome = .ok (.appended out) ∧ r.conserves funds ∧ r.remaining = funds-price p-160 ∧
      out.parts.items = [x] ∧ out.payload.2.items = some [x] ∧
      Active out.payload.2 [x] {initial input p with pos := 1} (advanced p input).loans 5 ∧
      Label out.payload.2.arena x (RustCharsetAlphabet.dotIntervals p.alphabet p.dotMatchesNewline) ∧
      x.start = 0 ∧ x.stop = RustParserStream.currentOffset input 1 ∧
      out.payload.2.arena.limit + 512 < 2^63 := by
  rw [NativeJointPaid14.entered im h first dot funds]
  let b := concatBase frame
  let caller := (expected frame p input).concat
  let s := start p input
  let cursor := initial input p
  let image := im.guardImage.root.concat
  have active := NativeJointCursor14.initial_active h.fits first
  have valid := active.shared.storage.census
  have width : input.utf8ByteSize < 2^64 := active.ready.readable.stable.width
  obtain ⟨_,live,exclusive,related⟩ := NativeRootEntry14.receiver_live frame p input
  have entry := NativeRootArena14.first h.room p first (Or.inl dot)
  have space := NativeJointStart14.dot_space h.fits
  have enough : price p ≤ funds := by omega
  obtain ⟨ret,next,past,child,success,arena,carries,_,fits,account⟩ :=
    NativeVecPayDotPrefix14.funded_carries im.dotSite entry.room entry.fresh valid live exclusive
      related width first dot enough space (show 3+4 ≤ 2^64 by decide)
  obtain ⟨y,label,lo,hi,head⟩ := NativeJointLabel14.paid im.dotSite entry.room entry.fresh valid
    live exclusive related width first dot enough space child
  let x := span cursor ret
  have same : y = x := by
    rw [arena] at head
    have owner : ret.result = y.place := (List.cons.inj head).1
    cases y
    simp only at owner lo hi
    simp [x,span,cursor,owner,lo,hi]
  subst y
  let state := withArena s next.state.2.arena
  let left := funds-price p
  have synced := reattach active (NativeJointHeap14.extend active.shared carries)
  have bound : state.arena.limit < 2^63 := by
    change next.state.2.arena.limit < _
    rw [arena]
    exact space
  have placement : Space state := by
    refine ⟨(show 160 < 2^63 by decide),?_⟩
    change 8 * max 1 ((state.arena.limit+7)/8) + 160 ≤ 2^64
    omega
  have enoughPush : (request b state).bytes ≤ left := by
    change 160 ≤ funds-price p
    omega
  obtain ⟨t,z,_,sameRet,checkpoint,_⟩ := success
  cases sameRet
  have back := NativeRepeatReturn14.onLook_plain (repeatFrame (childBase b)) t x
    (MirClassCursor14.inspected (MirCursorModel14.updated caller.cell cursor),
      NativeRepeatDot14.carry s.arena p ret left)
    (NativeRepeatReturnCursor14.project (peek input 1)) plain
  have block : next.block = 59 := by rw [checkpoint]; exact back.1
  have slot : next.stack (childBase b) = .initialized (.result (.ok x)) := by
    rw [checkpoint]; exact back.2.1
  have ready : NativeConcatFrame14.Ready b caller.stack (NativeVecPay14.parts state []) := entry.ready
  have quoteRan := NativeVecPayRoute14.quote_exact (funds := left) image entry.room ready block slot
    synced.shared.storage fits
  have childRan : NativeVecPayCaller14.dot im.dotSite (childBase b) cap caller.stack
      caller.receiver caller.cell s.arena funds = some ⟨past,left,.ok next⟩ := by
    unfold NativeVecPayCaller14.dot
    erw [child]
    rfl
  have call : atEntry image (NativeVecPayCaller14.dot im.dotSite) Payload.arena cap b caller s funds =
      some (liftPush past (quote b caller.stack next x state [] left)) := by
    rw [NativeVecPayCaller14.atEntry_child image _ _ entry.called (show caller.parts.owner = s.buffer.owner from rfl)
      childRan,NativeVecPayCaller14.child_complete image block slot]
    erw [quoteRan]
    rfl
  have balance := NativeVecPayCaller14.liftPush_conserves (κ := NativePlacementPay14.Checkpoint)
    (left := left) (funds := funds) (history := past) account (NativeVecPay14.resume_conserves image quoteRan)
  have full : ¬state.buffer.length < state.buffer.capacity := Nat.lt_irrefl 0
  have grown := NativeJointHeap14.grow synced.shared rfl fits placement (by simp) label.resident
  have accessible := NativeJointLabel14.relocate synced.shared.storage label
  have small : (relocated state [] x).arena.limit + 512 < 2^63 := by
    have high : state.arena.limit + 1024 < 2^63 := by
      change next.state.2.arena.limit + 1024 < 2^63
      rw [arena]
      exact NativeJointSpare14.dot_space h.fits
    change 8 * max 1 ((state.arena.limit+7)/8) + 160 + 512 < 2^63
    omega
  erw [call]
  rw [quote,ite_eq_right full,ite_eq_left enoughPush,ite_eq_left placement] at balance ⊢
  exact ⟨_,_,x,rfl,rfl,balance,rfl,rfl,grown.storage.decoded,reattach synced grown,
    accessible,NativeRootEntry14.offset_zero p input,rfl,small⟩

end RegexRel.SourceMatch.Trust.NativeJointDotRead14
