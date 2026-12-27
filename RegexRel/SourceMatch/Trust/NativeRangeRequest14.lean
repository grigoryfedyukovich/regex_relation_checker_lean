module

public import RegexRel.SourceMatch.Trust.NativeRangeCost14

/-! The charged range update on a free suffix, with no reset of the
caller state. Layout failure, budget denial, and normal continuation are
different outcomes. Only normal continuation needs space for the union. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeRangeRequest14

open NativeClassUpdate14 (Initial Result Effect Input)
open NativeClassLocals14 (install)
open NativeClassEntry14 (Loop)
open NativeClassGuard14 (Tracking Guarded)
open NativeClassCost14 (physical oldState itemState)
open NativeDomainOwners14 (State)
open NativeRangeCost14 (operand bound dest run)
open NativeFrame14 (Region Stack)
open NativeSetCall14 (Value)
open NativeLoan14 (Place)
open NativeSuffix14 (Fence Space nextIndex)
open NativeRangeSuffix14 (layout mark)
open MirPaid14 (Meter)
open MirCharsetConstruct14 (endpoints)
open RegexSourceLanguage (ClassItem)
open RustDebugChar (toChar)

abbrev token (lo hi : Scalar) : ClassItem := .range (.raw (toChar lo)) (.raw (toChar hi))

structure Ready (cap : Nat) (f : Region) (s : Stack Value) (u : State) (p : Place)
    (kept : List Place) (index : Nat) (lo hi : Scalar) (old : MirPaidClassUnion14.State) where
  after : State
  q : Place
  i : Initial (NativeClassCost14.kind (token lo hi)) cap f (install .range f s q) after.bytes after.owners
  loop : Loop cap f s u.bytes u.owners p kept
  made : NativeRangeOwner14.run u (layout index) (p :: kept) lo hi = some (.returned after q)
  left : i.old = p
  right : i.item = q
  tracking : Tracking i kept
  fence : Fence after.bytes after.owners (i.old :: i.item :: kept) (mark index)
  counter : after.owners.nextId = u.owners.nextId+2
  lhs : oldState i = old
  rhs : itemState i = operand lo hi

variable {cap index limit : Nat} {f : Region} {s : Stack Value} {p : Place} {u : State}
  {kept : List Place} {lo hi : Scalar} {old : MirPaidClassUnion14.State}

theorem prepare (loop : Loop cap f s u.bytes u.owners p kept)
    (fence : Fence u.bytes u.owners (p :: kept) limit)
    (read : physical u.bytes u.owners p = some old)
    (ordered : lo.val ≤ hi.val) (above : limit ≤ NativeSuffix14.header index)
    (positive : 0 < index) (room : mark index ≤ 2^64) :
    Nonempty (Ready cap f s u p kept index lo hi old) := by
  have pos : 0 < u.owners.nextId :=
    Nat.zero_lt_of_lt (NativeEarlyClass14.id_bound loop.heap (r := p) (by simp))
  obtain ⟨a,b⟩ := NativeRangeSuffix14.spaces above positive room
  obtain ⟨after,q,made,_,reg,counter,_,next⟩ :=
    NativeRangeSuffix14.succeeds (s := u) loop.heap fence pos ordered a b
  obtain ⟨i,l,r,tr⟩ := NativeEarlyClass14.initial loop made
  exact ⟨⟨after,q,i,loop,made,l,r,tr,by
    erw [l,r]
    exact next.restrict (by simp [or_left_comm]),counter,
    NativeRangeCost14.keep_read made read i l,NativeRangeCost14.range_read made i r reg⟩⟩

theorem Ready.total (r : Ready cap f s u p kept index lo hi old) :
    r.i.leftWords.length + r.i.rightWords.length = old.words.length + 1 := by
  change (oldState r.i).words.length + (itemState r.i).words.length = _
  rw [r.lhs,r.rhs]
  rfl

theorem Ready.itemCap (r : Ready cap f s u p kept index lo hi old) :
    (itemState r.i).capacity = ClassUnionBudget.operandCapacity (token lo hi) (itemState r.i).words.length := by
  rw [r.rhs]
  rfl

theorem Ready.denied (r : Ready cap f s u p kept index lo hi old)
    (meter : Meter) (code : ClassCompilation.Program) (cursor owner : Nat)
    (size : 8 * (old.words.length + 1) < 2^63)
    (short : meter.bytes < MirPaidClassUnion14.peak (token lo hi) old [endpoints lo hi]) :
    let event := MirPaidClassUnion14.cut cursor (token lo hi) old [endpoints lo hi]
    let halt : Journal.Halt := ⟨event, .member cursor :: meter.parents⟩
    run meter cursor cap f s u kept index lo hi = ⟨[], .error halt⟩ ∧
    MirPaidClassUnion14.step meter code cursor owner old (token lo hi) [endpoints lo hi] =
      ⟨[], .error halt⟩ ∧
    r.after.owners.atAddress (dest index old (operand lo hi)).header = none ∧
    r.after.bytes (dest index old (operand lo hi)).header = none := by
  have peak := NativeClassCost14.peak_eq (token lo hi) 2 (oldState r.i) (itemState r.i) r.itemCap rfl
  have h := NativeClassCost14.denied_exact
    (pool := [dest index (oldState r.i) (itemState r.i)])
    meter code cursor owner 2 (token lo hi) r.i kept r.itemCap rfl
    (by rw [r.total]; exact size) (by rw [peak,r.lhs,r.rhs]; exact short)
  have same := NativeClassCost14.cut_eq cursor (token lo hi) 2 (oldState r.i) (itemState r.i) r.itemCap rfl
  dsimp only at h ⊢
  erw [NativeRangeCost14.run_eq r.loop r.made r.i r.left]
  refine ⟨?_,?_,r.fence.memory _ (NativeSuffix14.nextIndex_above _),
    r.fence.bytes _ (NativeSuffix14.nextIndex_above _)⟩
  · erw [h.1,same,r.lhs,r.rhs]
    rfl
  · have t := h.2
    erw [same,r.lhs,r.rhs] at t
    exact t

structure Returned (meter : Meter) (code : ClassCompilation.Program)
    (cursor owner : Nat) (cap : Nat) (f : Region) (s : Stack Value) (u : State)
    (p : Place) (kept : List Place) (index : Nat) (lo hi : Scalar)
    (old : MirPaidClassUnion14.State) (out : Result) (typed : MirClassFold14.Step) : Prop where
  native : run meter cursor cap f s u kept index lo hi =
    ⟨[MirPaidClassUnion14.cut cursor (token lo hi) old [endpoints lo hi]], .ok (some out)⟩
  step : MirClassFold14.step code owner old.words (token lo hi) [endpoints lo hi] = some typed
  paid : MirPaidClassUnion14.step meter code cursor owner old (token lo hi) [endpoints lo hi] =
    ⟨[MirPaidClassUnion14.cut cursor (token lo hi) old [endpoints lo hi]],
      .ok (some (MirPaidClassUnion14.after (token lo hi) old [endpoints lo hi] typed))⟩
  observed : physical out.bytes out.memory out.owner =
    some (MirPaidClassUnion14.after (token lo hi) old [endpoints lo hi] typed)
  loop : Loop cap f out.stack out.bytes out.memory out.owner kept
  fence : Fence out.bytes out.memory (out.owner :: kept) (bound index old)
  block : out.next = 68
  future : NativeHistory14.Future u.owners out.memory
  retired : NativeHistory14.Gone out.memory p
  counter : out.memory.nextId = u.owners.nextId + 3
  ownerEq : out.owner = ⟨(dest index old (operand lo hi)).header,u.owners.nextId+2,0⟩
  allocations : ∀ q ∈ kept, out.memory.atAddress q.address = u.owners.atAddress q.address

theorem Ready.succeeds (r : Ready cap f s u p kept index lo hi old)
    (im : Input raw manifest) (code : ClassCompilation.Image mir)
    (meter : Meter) (cursor owner : Nat)
    (space : Space (mark index) (nextIndex (mark index)) (old.words.length+1))
    (fits : MirPaidClassUnion14.peak (token lo hi) old [endpoints lo hi] ≤ meter.bytes) :
    ∃ out typed, Returned meter code.program cursor owner cap f s u p kept index lo hi old out typed := by
  have peak := NativeClassCost14.peak_eq (token lo hi) 2 (oldState r.i) (itemState r.i) r.itemCap rfl
  have same := NativeClassCost14.cut_eq cursor (token lo hi) 2 (oldState r.i) (itemState r.i) r.itemCap rfl
  have room := space
  rw [← r.total] at room
  obtain ⟨safe,available⟩ := NativeClassPool14.available r.i r.tracking r.fence room
  obtain ⟨c,out,typed,mem,native,effect,guarded,step,paid,observed⟩ :=
    NativeClassCost14.succeeds (pool := [dest index (oldState r.i) (itemState r.i)])
      code meter cursor owner 2 (token lo hi) im r.i r.tracking r.itemCap rfl
      (by rw [peak,r.lhs,r.rhs]; exact fits)
      ⟨_,List.mem_singleton_self _,rfl,fun q member => safe q (by simp [member]),available⟩
  obtain rfl := List.mem_singleton.mp mem
  have updated := NativeClassPool14.post_fence r.fence room effect guarded
  have ownerEq := effect.owner
  rw [r.total] at updated
  rw [r.counter,r.lhs,r.rhs] at ownerEq
  erw [same] at paid native
  rw [r.lhs,r.rhs] at paid step observed
  refine ⟨out,typed,?_,step,paid,observed,
    NativeClassEntry14.resume (NativeEarlyClass14.returned r.loop r.made).1 effect guarded,
    updated,effect.block,
    (NativeRangeOwner14.future r.made).trans (NativeClassLocals14.future effect),?_,
    by rw [effect.nextId,r.counter],ownerEq,?_⟩
  · erw [NativeRangeCost14.run_eq r.loop r.made r.i r.left,native,r.lhs,r.rhs]
    rfl
  · rw [← r.left]
    exact (NativeClassLocals14.retired r.tracking.heap.registry effect).1
  · intro q member
    exact (guarded.allocations q member).trans
      (NativeRangeOwner14.kept_slot r.made (List.mem_cons_of_mem p member))

end RegexRel.SourceMatch.Trust.NativeRangeRequest14
