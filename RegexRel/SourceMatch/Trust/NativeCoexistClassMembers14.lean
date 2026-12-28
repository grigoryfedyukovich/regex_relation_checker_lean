module

public import RegexRel.SourceMatch.Trust.NativeCoexistClassSuffix14
public import RegexRel.SourceMatch.Trust.NativeCoexistReplay14

/-! Both unit and range members preserve every caller byte below the
starting frontier. Their temporary owners and the next accumulator
are proved to be in the suffix from the executed reservations. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCoexistClassMembers14

open NativeCoexist14 (Keeps)
open NativeCoexistClassSuffix14 (Owner)
open NativeClassStep14 (Valid advance space_of_end)
open NativeClassCost14 (oldState itemState)
open NativeCoexistUnion14 (lift_output)
open NativeClassLocals14 (install)
open NativeNormalize14 (registered view)
open NativeSuffix14 (header data nextIndex endAddress)
open NativeCoexistRange14 (mark_forward endpoint_forward index_forward)
open NativeDomainOwners14 (State Storage)

private theorem present {m p r}
    (reg : registered m p = some r) : m.atAddress p.address ≠ none := by
  obtain ⟨a,located,_⟩ := NativeHeapGuard14.locate_registered reg
  rw [(NativeLoan14.locate_sound located).1]
  simp

private theorem checked_present {bytes m places address data capacity items p out after}
    (ran : NativeHeapGuard14.checkedAllocatePublish bytes m places address data capacity items =
      some (p,out,after)) : after.atAddress p.address ≠ none := by
  obtain ⟨_,made⟩ := NativeHeapGuard14.checked_allocatePublish_spec ran
  unfold NativeHeapGuard14.allocatePublish at made
  obtain ⟨⟨_,_⟩,allocated,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp made
  cases same
  exact present (NativeHeapGuard14.allocate_registered allocated)

private theorem reserved {cut} {s : State} {t : Storage} {p after}
    (head : cut ≤ t.header) (body : 0 < t.capacity → cut ≤ t.data)
    (ran : NativeDomainOwners14.reserve s t = some (p,after)) : Owner cut after.owners p := by
  unfold NativeDomainOwners14.reserve at ran
  split at ran
  · contradiction
  · simp only [Pure.pure,Bind.bind] at ran
    obtain ⟨⟨_,_⟩,allocated,same⟩ := Option.bind_eq_some_iff.mp ran
    cases same
    exact NativeCoexistClassSuffix14.allocated head body allocated

private theorem packed {cut bytes} {src : NativeLoan14.Place} {address : MirBox14.Usize} {lo hi : Scalar} {array}
    (head : cut ≤ src.address) (payload : cut ≤ address.val) (ordered : lo.val ≤ hi.val)
    (ran : NativeConstruct14.rangeInput NativeRangeOwner14.capacity NativeRangeOwner14.caller
      NativeRangeOwner14.callee (NativeRangeOwner14.entry lo hi) bytes (src.id-1)
      address (view src) = some array) :
    Keeps cut bytes array := by
  have alloc : IntervalPack14.AllocationReady bytes (src.id-1) address := by
    by_contra failed
    have refused := IntervalPack14.range_pack_refused (NativeRangeOwner14.entry_ready lo hi) ordered failed
    simp [NativeConstruct14.rangeInput,refused] at ran
  rw [NativeConstruct14.rangeInput,IntervalPack14.range_exact (NativeRangeOwner14.entry_ready lo hi) alloc,
    ite_eq_left ordered] at ran
  change NativeConstruct14.finishHeader bytes _ _ (view src) = some array at ran
  unfold NativeConstruct14.finishHeader at ran
  split at ran
  · cases ran
    intro j before
    exact (VecHeader14.write_outside _ (view src).header _ j
      (.inl (before.trans_le head))).trans
      (MirIntervalBytes14.write_noninterference _ _ j _ (.inl (before.trans_le payload)))
  · contradiction

theorem interval {cut} {s : State} {index kept lo hi after dst}
    (starts : cut ≤ header index)
    (ran : NativeRangeOwner14.run s (NativeRangeSuffix14.layout index) kept lo hi = some (.returned after dst)) :
    Keeps cut s.bytes after.bytes ∧ Owner cut after.owners dst := by
  obtain ⟨src,one,two,address,array,scratch,destination,width,built,sort⟩ :=
    NativeRangeOwner14.pipeline ran
  have scratchAbove : cut ≤ data index := starts.trans (by unfold data; omega)
  have headAbove : cut ≤ header (index+4) := by
    rw [NativeRangeSuffix14.consecutive]
    unfold endAddress data
    omega
  have destAbove : cut ≤ data (index+4) := headAbove.trans (by unfold data; omega)
  have scratchOwner := reserved starts (fun _ => scratchAbove) scratch
  have destOwner := reserved headAbove (fun _ => destAbove) destination
  obtain ⟨_,_,srcReg,_,_⟩ := NativeDomainOwners14.reserve_spec scratch
  obtain ⟨_,_,destReg,_,frame⟩ := NativeDomainOwners14.reserve_spec destination
  have same := frame src.address (present srcReg)
  have srcReg' := (NativeHeapGuard14.registered_frame same).trans srcReg
  have dataAddr : address.val = data index := width
  have bytes := packed scratchOwner.header (dataAddr.symm ▸ scratchAbove)
    (NativeRangeOwner14.built ran).1 built
  have sortedFrame : Keeps cut array after.bytes := fun q below =>
    (NativeSortLoop14.byte_effects sort srcReg' destReg).2 q
      ((scratchOwner.frame same).outside srcReg' below) (destOwner.outside destReg below)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,separate,_,_,_,_,freed,_⟩ := NativeSortLoop14.run_spec sort
  have keepsOwner := (NativeLoan14.free_spec freed).2.2.2 dst.address (NativeNormalize14.separate_headers separate)
  exact ⟨bytes.trans sortedFrame,destOwner.frame keepsOwner⟩

theorem endpoints {cut frontier f locals lo hi a b bytes m p kept out}
    (enclosed : cut ≤ frontier)
    (ran : NativeClassEndpoints14.prepare frontier f locals lo hi a b bytes m p kept = some out) :
    Keeps cut bytes out.bytes ∧ Owner cut out.memory out.first.owner ∧ Owner cut out.memory out.second.owner := by
  unfold NativeClassEndpoints14.prepare at ran
  obtain ⟨⟨first,_,_⟩,one,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_,_,_⟩,two,same⟩ := Option.bind_eq_some_iff.mp ran
  cases same
  obtain ⟨frame,firstOwner⟩ := NativeCoexistClassSuffix14.unit enclosed one
  obtain ⟨after,secondOwner⟩ := NativeCoexistClassSuffix14.unit
    (enclosed.trans (mark_forward frontier 1)) two
  exact ⟨frame.trans after,firstOwner.frame (NativeCoexistClassSuffix14.checked_old two (checked_present one)),
    secondOwner⟩

theorem member_step {raw manifest cap cursor} {f : NativeFrame14.Region} {kept}
    {w actual : NativeClassStep14.Machine} {old : MirPaidClassUnion14.State} {x : NativeClassStep14.Member}
    {meter : MirPaid14.Meter} {cut}
    (im : NativeClassRange14.Image raw manifest) (valid : Valid cap f kept w old)
    (before : Owner cut w.heap.owners w.owner) (enclosed : cut ≤ w.limit)
    (order : x.ordered) (room : NativeClassStep14.Room meter w.limit old x) (yes : x.cost old ≤ meter.bytes)
    (ran : (advance meter cursor cap f w x kept).output = .ok (some actual)) :
    Keeps cut w.heap.bytes actual.heap.bytes ∧ Owner cut actual.heap.owners actual.owner ∧ cut ≤ actual.limit := by
  unfold advance at ran
  rw [valid.read] at ran
  dsimp only at ran
  cases x with
  | unit tok words =>
    obtain ⟨res,unit,eq⟩ := NativeClassOutcome14.normal ran
    cases eq
    obtain ⟨q,b,m,prepared⟩ :=
      NativeClassRequests14.prepare_exact valid.loop valid.fence tok words (space_of_end room.source)
    obtain ⟨i,iOld,iItem,tracking⟩ := NativeClassEntry14.derive prepared.loop prepared.item prepared.fresh .item
    have oldEq : oldState i = old := by
      have read := NativeClassCost14.old_physical i
      rw [iOld,prepared.oldProjection,valid.read] at read
      exact Option.some.inj read.symm
    have itemEq : itemState i = ⟨words,NativeClassRequests14.itemCapacity tok words⟩ := by
      have read := NativeClassCost14.item_physical i
      rw [iItem,prepared.itemProjection] at read
      exact Option.some.inj read.symm
    rw [prepared.run_eq meter cursor oldEq itemEq] at unit
    obtain ⟨front,itemOwner⟩ := NativeCoexistClassSuffix14.unit enclosed prepared.ran
    obtain ⟨r,_,reg,_⟩ := valid.loop.heap.live w.owner (by simp)
    have earlier := before.frame (NativeCoexistClassSuffix14.checked_old prepared.ran (present reg))
    have mark := enclosed.trans (mark_forward w.limit (NativeClassRequests14.itemCapacity tok words))
    obtain ⟨merged,owner,_⟩ := NativeCoexistClassSuffix14.paid im.cleanup.update i tracking
      (iOld.symm ▸ earlier) (iItem.symm ▸ itemOwner)
      (fun c mem => by cases List.mem_singleton.mp mem; exact NativeCoexistUnion14.candidate mark) unit
    exact ⟨front.trans merged,owner,mark.trans (mark_forward _ _)⟩
  | range l r lo hi a b =>
    obtain ⟨⟨finished,rem⟩,made,eq⟩ := NativeClassOutcome14.normal ran
    cases eq
    have dest := room.dest yes
    obtain ⟨st,entry,_,_,path⟩ := NativeClassRange14.branch im valid.loop valid.fence valid.vacant
      a b order (dest.forward.trans dest.endpoint) meter cursor
    rw [path] at made
    unfold NativeRangeFinish14.paid at made
    obtain ⟨res,chargedRun,closed⟩ := NativeClassOutcome14.normal made
    obtain ⟨ready⟩ := NativeRangeFinish14.prepared (u := w.heap) entry valid.read order
      (dest.forward.trans dest.endpoint)
    obtain ⟨res',_,receipt⟩ := ready.succeeds im.cleanup.update im.code meter cursor 0 dest yes
    have sameResult := Option.some.inj (Except.ok.inj
      ((congrArg Journal.Receipt.output receipt.native).symm.trans chargedRun))
    subst res'
    have snd := entry.secondOwned.frame (receipt.allocations _ (by simp))
    have fst := entry.firstOwned.frame (receipt.allocations _ (by simp))
    obtain ⟨finished',rem',drops,effect,_⟩ := im.cleanup.execution receipt.block receipt.loop
      entry.bound snd fst entry.distinct entry.secondNew entry.firstNew
    have closeEq := lift_output closed
    have equal := Option.some.inj (closeEq.symm.trans drops)
    cases equal
    rw [NativeRangeCost14.run_eq ready.loop ready.made ready.i ready.left] at chargedRun
    obtain ⟨prefixBytes,firstOwner,secondOwner⟩ := endpoints enclosed entry.ran
    have startRange := enclosed.trans (index_forward w.limit)
    obtain ⟨built,rangeOwner⟩ := interval startRange ready.made
    have old := (before.frame (entry.allocations _ (by simp))).frame
      (NativeRangeOwner14.kept_slot ready.made (by simp))
    have first := firstOwner.frame (NativeRangeOwner14.kept_slot ready.made (by simp))
    have second := secondOwner.frame (NativeRangeOwner14.kept_slot ready.made (by simp))
    have mark := (enclosed.trans (endpoint_forward w.limit)).trans (NativeClassRange14.above w.limit)
    obtain ⟨merged,owner,keptFrame⟩ := NativeCoexistClassSuffix14.paid im.cleanup.update ready.i ready.tracking
      (ready.left.symm ▸ old) (ready.right.symm ▸ rangeOwner)
      (fun c mem => by cases List.mem_singleton.mp mem; exact NativeCoexistUnion14.candidate mark) chargedRun
    obtain ⟨sr,fr,regSecond,regFirst,cleared⟩ := effect.byteFrame
    have keptSecond := second.frame (keptFrame st.second.owner (by simp))
    have keptFirst := first.frame (keptFrame st.first.owner (by simp))
    have dropped : Keeps cut res.bytes finished.bytes := by
      rw [cleared]
      exact (keptSecond.clear regSecond).trans (keptFirst.clear regFirst)
    have endOwner : Owner cut finished.memory finished.owner := effect.owner.symm ▸
      owner.frame (effect.allocations res.owner (by simp))
    exact ⟨((prefixBytes.trans built).trans merged).trans dropped,endOwner,mark.trans (mark_forward _ _)⟩

end RegexRel.SourceMatch.Trust.NativeCoexistClassMembers14
