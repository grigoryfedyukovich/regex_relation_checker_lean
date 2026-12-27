module

public import RegexRel.SourceMatch.Trust.NativeRangeRequest14
public import RegexRel.SourceMatch.Trust.NativeClassEndpoints14
public import RegexRel.SourceMatch.Trust.NativeCleanupFence14

/-! Compose the paid union with both drops. The survivors of the union are
the owners consumed by the cleanup. Neither drop changes the ledger. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeRangeFinish14

open NativeClassUpdate14 (Result)
open NativeClassCleanup14 (Aggregate Aggregates)
open NativeClassEntry14 (Owned Loop)
open NativeClassCost14 (physical)
open NativeDomainOwners14 (State)
open NativeRangeRequest14 (token)
open NativeFrame14 (Region Stack)
open NativeSetCall14 (Value)
open NativeLoan14 (Place)
open NativeSuffix14 (Fence Space nextIndex)
open NativeClassEndpoints14 (markAfter Prepared)
open MirPaid14 (Meter)
open MirCharsetConstruct14 (endpoints)

def index (limit : Nat) := nextIndex (markAfter (markAfter limit))

def vacant (f : Region) (locals : Aggregates) : Prop :=
  locals (f.base+53) = .vacant ∧ locals (f.base+34) = .vacant

def paid (meter : Meter) (cursor cap : Nat) (f : Region) (s : Stack Value)
    (out : NativeClassEndpoints14.Result) (kept : List Place) (limit : Nat)
    (lo hi : Scalar) : MirPaid14.Exec (Result × Aggregates) :=
  MirPaid14.bind (NativeRangeCost14.run meter cursor cap f s ⟨out.bytes,out.memory⟩
    (out.second.owner :: out.first.owner :: kept) (index limit) lo hi)
    (fun r => MirPaid14.lift (NativeClassCleanup14.range cap f r out.locals))

variable {cap limit : Nat} {f : Region} {s : Stack Value} {p : Place} {u : State}
  {locals : Aggregates} {kept : List Place} {lo hi : Scalar} {old : MirPaidClassUnion14.State}
  {loSpan hiSpan : Nat × Nat} {out : NativeClassEndpoints14.Result}

theorem prepared (entry : Prepared cap f s limit locals lo hi loSpan hiSpan u.bytes u.owners p kept out)
    (read : physical u.bytes u.owners p = some old)
    (ordered : lo.val ≤ hi.val) (room : NativeRangeSuffix14.mark (index limit) ≤ 2^64) :
    Nonempty (NativeRangeRequest14.Ready cap f s ⟨out.bytes,out.memory⟩ p
      (out.second.owner :: out.first.owner :: kept) (index limit) lo hi old) := by
  exact NativeRangeRequest14.prepare entry.loop entry.fence
    ((entry.oldPhysical p (by simp)).trans read) ordered
    (NativeSuffix14.nextIndex_above _) (NativeSuffix14.nextIndex_positive _) room

structure Closed (cap : Nat) (f : Region) (u : State) (p : Place) (kept : List Place)
    (limit : Nat) (old : MirPaidClassUnion14.State) (lo hi : Scalar)
    (r : Result) (remaining : Aggregates) (typed : MirClassFold14.Step) : Prop where
  observed : physical r.bytes r.memory r.owner =
    some (MirPaidClassUnion14.after (token lo hi) old [endpoints lo hi] typed)
  loop : Loop cap f r.stack r.bytes r.memory r.owner kept
  fence : Fence r.bytes r.memory (r.owner :: kept) (NativeRangeCost14.bound (index limit) old)
  block : r.next = 11
  stack : vacant f remaining
  future : NativeHistory14.Future u.owners r.memory
  retired : NativeHistory14.Gone r.memory p
  counter : r.memory.nextId = u.owners.nextId+5
  identity : r.owner.id = u.owners.nextId+4

theorem succeeds (entry : Prepared cap f s limit locals lo hi loSpan hiSpan u.bytes u.owners p kept out)
    (read : physical u.bytes u.owners p = some old)
    (ordered : lo.val ≤ hi.val) (im : NativeClassCleanup14.Image raw manifest)
    (code : ClassCompilation.Image im.update.calls.raw.capture.image)
    (meter : Meter) (cursor owner : Nat)
    (room : Space (NativeRangeSuffix14.mark (index limit))
      (nextIndex (NativeRangeSuffix14.mark (index limit))) (old.words.length+1))
    (fits : MirPaidClassUnion14.peak (token lo hi) old [endpoints lo hi] ≤ meter.bytes) :
    ∃ r remaining typed,
      paid meter cursor cap f s out kept limit lo hi =
        ⟨[MirPaidClassUnion14.cut cursor (token lo hi) old [endpoints lo hi]], .ok (some (r,remaining))⟩ ∧
      MirClassFold14.step code.program owner old.words (token lo hi) [endpoints lo hi] = some typed ∧
      MirPaidClassUnion14.step meter code.program cursor owner old (token lo hi) [endpoints lo hi] =
        ⟨[MirPaidClassUnion14.cut cursor (token lo hi) old [endpoints lo hi]],
          .ok (some (MirPaidClassUnion14.after (token lo hi) old [endpoints lo hi] typed))⟩ ∧
      Closed cap f u p kept limit old lo hi r remaining typed ∧
      NativeHistory14.Gone r.memory out.second.owner ∧ NativeHistory14.Gone r.memory out.first.owner := by
  have storage := room.forward.trans room.endpoint
  obtain ⟨ready⟩ := prepared (u := u) entry read ordered storage
  obtain ⟨result,typed,ran⟩ := ready.succeeds im.update code meter cursor owner room fits
  have snd := entry.secondOwned.frame (ran.allocations _ (by simp))
  have fst := entry.firstOwned.frame (ran.allocations _ (by simp))
  obtain ⟨r,remaining,drops,effect,_⟩ :=
    im.execution ran.block ran.loop entry.bound snd fst entry.distinct entry.secondNew entry.firstNew
  have frame := NativeCleanupFence14.preserved effect ran.fence
  refine ⟨r,remaining,typed,?_,ran.step,ran.paid,
    ⟨?_,effect.loop,frame.fence,effect.block,frame.vacant,
      entry.future.trans (ran.future.trans effect.future),ran.retired.later effect.future,?_,?_⟩,
    effect.gone⟩
  · rw [paid,ran.native]
    simp only [MirPaid14.bind,Journal.Receipt.bind,MirPaid14.lift,drops,Journal.Receipt.pure,
      Journal.Receipt.prepend,List.append_nil]
  · have alloc := frame.allocation
    rw [frame.owner] at alloc
    rw [physical,frame.readback,frame.owner,NativeHeapGuard14.registered_frame alloc]
    exact ran.observed
  · rw [effect.nextId,ran.counter]
    change out.memory.nextId + 3 = _
    rw [entry.counter]
  · rw [effect.owner,ran.ownerEq]
    change out.memory.nextId + 2 = _
    rw [entry.counter]

theorem denied (entry : Prepared cap f s limit locals lo hi loSpan hiSpan u.bytes u.owners p kept out)
    (read : physical u.bytes u.owners p = some old)
    (ordered : lo.val ≤ hi.val) (meter : Meter) (code : ClassCompilation.Program)
    (cursor owner : Nat) (room : NativeRangeSuffix14.mark (index limit) ≤ 2^64)
    (size : 8 * (old.words.length+1) < 2^63)
    (short : meter.bytes < MirPaidClassUnion14.peak (token lo hi) old [endpoints lo hi]) :
    let event := MirPaidClassUnion14.cut cursor (token lo hi) old [endpoints lo hi]
    let halt : Journal.Halt := ⟨event, .member cursor :: meter.parents⟩
    paid meter cursor cap f s out kept limit lo hi = ⟨[],.error halt⟩ ∧
    MirPaidClassUnion14.step meter code cursor owner old (token lo hi) [endpoints lo hi] =
      ⟨[],.error halt⟩ := by
  obtain ⟨ready⟩ := prepared (u := u) entry read ordered room
  obtain ⟨failed,typed,_⟩ := ready.denied meter code cursor owner size short
  exact ⟨by rw [paid,failed]; rfl,typed⟩

end RegexRel.SourceMatch.Trust.NativeRangeFinish14
