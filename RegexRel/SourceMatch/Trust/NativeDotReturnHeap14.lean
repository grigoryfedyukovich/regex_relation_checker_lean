module

public import RegexRel.SourceMatch.Trust.NativeDotReturnEntry14

/-! Heap and registry effects of a completed dot call at the end of the
admitted growth bank. The returned owner is live at the grown epoch. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeDotReturnHeap14

open NativeDotReturn14 (Effect resultPlace)
open NativeDotGrowth14 (Prepared)
open NativeDotPlan14 (Admitted upper)
open NativeSuffix14 (Fence data)
open NativeGrowSuffix14 (Bounds mark)
open NativeLoan14 (Place locate)
open NativeNormalize14 (registered view footprint clear)
open NativeClassEntry14 (Owned)
open NativeHeapGuard14 (Valid)

private theorem resolved {m ptr a}
    (live : NativeFrameGuard14.LiveShared m ptr)
    (hit : NativeTransfer14.receiver m ptr = some a) :
    a.place = view ptr.place ∧ registered m ptr.place = some a.region := by
  obtain ⟨a,loc,found,id,_,_⟩ := live.locate
  simp [NativeTransfer14.receiver,live.1,NativeLoan14.read] at hit
  obtain ⟨r,got,eq⟩ := Option.bind_eq_some_iff.mp hit
  cases eq
  exact ⟨rfl,by simpa [registered,locate,found,id,loc] using got⟩

private theorem initialMemory {before kept mode index p} (plan : Admitted before kept mode index p)
    {q : Nat} (present : before.owners.atAddress q ≠ none) :
    p.memory.atAddress q = before.owners.atAddress q := by
  obtain ⟨_,ran⟩ := NativeHeapGuard14.checked_allocatePublish_spec plan.allocated
  unfold NativeHeapGuard14.allocatePublish at ran
  obtain ⟨⟨_,_⟩,a,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ran
  cases eq
  obtain ⟨vacant,_,_,_,frame⟩ := NativeLoan14.allocate_spec a
  exact frame q (fun equal => present (equal ▸ vacant))

private theorem fold_floor {operands s xs out floor}
    (ran : NativeGrow14.fold operands s xs = some out)
    (start : s.slot.region.capacity = 0 ∨ floor ≤ s.slot.region.data)
    (bank : ∀ a, ∀ (_mem : a ∈ s.plan), floor ≤ a.data) :
    out.slot.region.capacity = 0 ∨ floor ≤ out.slot.region.data := by
  induction xs generalizing s with
  | nil => cases ran; exact start
  | cons x xs ih =>
    obtain ⟨mid,pushed,rest⟩ := Option.bind_eq_some_iff.mp ran
    apply ih rest _ (fun a mem => bank a (NativeGrow14.push_plan_subset pushed a mem))
    obtain ⟨words,read⟩ := NativeGrow14.push_loaded pushed
    cases NativeGrow14.push_cases read pushed with
    | spare => exact start
    | grow a tail _ _ response _ _ _ =>
      exact Or.inr (bank a (by simp [response]))

private theorem publish_owned {p g m} (ran : NativeDotReturn14.publish p g = some m) :
    Owned m (resultPlace p g) := by
  unfold NativeDotReturn14.publish at ran
  obtain ⟨a,old,ran⟩ := Option.bind_eq_some_iff.mp ran
  dsimp only at ran
  split at ran
  · rename_i admit
    cases ran
    obtain ⟨_,eq⟩ := NativeLoan14.locate_sound old
    have id := congrArg Place.id eq
    change a.id = p.result.id at id
    refine ⟨{a with epoch := (resultPlace p g).epoch, payload := some g.slot.region},?_,admit.1⟩
    simp [locate,NativeLoan14.store,NativeLoan14.place,resultPlace,id]
  · contradiction

private theorem retire_frame {m ptr after} (ran : NativeDotReturn14.retire m ptr = some after) :
    NativeLoan14.PreservesElsewhere m after ptr.place.address := by
  unfold NativeDotReturn14.retire at ran
  obtain ⟨mid,released,freed⟩ := Option.bind_eq_some_iff.mp ran
  have dropFrame := (NativeLoan14.free_spec freed).2.2.2
  unfold NativeLoan14.release at released
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp released
  cases eq
  intro q away
  exact (dropFrame q away).trans (NativeLoan14.store_elsewhere _ _ _ _ away)

theorem returned_owned {p funds out} (effect : Effect p funds out)
    (ran : NativeDotReturn14.run p funds = some out)
    (left : p.result.address ≠ p.leftLoan.place.address)
    (right : p.result.address ≠ p.rightLoan.place.address) :
    Owned out.state.owners out.result := by
  unfold NativeDotReturn14.run at ran
  dsimp only at ran
  split at ran
  · unfold NativeDotReturn14.finish at ran
    obtain ⟨m,published,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨frame,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    cases cell : (frame 3).value with
    | none => simp [cell] at ran
    | some v =>
      cases v with
      | shared => simp [cell] at ran
      | owned l =>
        simp only [cell,Option.bind_some,Bind.bind] at ran
        split at ran
        · contradiction
        obtain ⟨ml,retiredLeft,ran⟩ := Option.bind_eq_some_iff.mp ran
        obtain ⟨moved,_,ran⟩ := Option.bind_eq_some_iff.mp ran
        cases cell : (moved 9).value with
        | none => simp [cell] at ran
        | some v =>
          cases v with
          | shared => simp [cell] at ran
          | owned r =>
            simp only [cell,Option.bind_some] at ran
            split at ran
            · contradiction
            obtain ⟨mr,retiredRight,ran⟩ := Option.bind_eq_some_iff.mp ran
            obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ran
            cases eq
            have same := (retire_frame retiredRight _ right).trans (retire_frame retiredLeft _ left)
            exact (publish_owned published).frame same
  · contradiction

structure Preserved (before : NativeDomainOwners14.State) (kept : List Place) (mode : Alphabet)
    (index : Nat) (p : Prepared) (out : NativeDomainOwners14.Returned) : Prop where
  heap : Valid out.state.bytes out.state.owners (out.result :: kept)
  fence : Fence out.state.bytes out.state.owners (out.result :: kept) (mark (data index) (upper mode))
  owned : Owned out.state.owners out.result
  fresh : out.result ∉ kept
  identity : out.result.address = p.result.address ∧ out.result.id = p.result.id
  operandRetired : NativeHistory14.Gone out.state.owners p.leftLoan.place ∧
    NativeHistory14.Gone out.state.owners p.rightLoan.place
  oldEpoch : p.result.epoch < out.result.epoch → NativeHistory14.Gone out.state.owners p.result
  allocations : ∀ q, ∀ (_mem : q ∈ kept),
    out.state.owners.atAddress q.address = before.owners.atAddress q.address
  reserved : ∀ q, ∀ (_mem : q ∈ kept), ∀ r, registered before.owners q = some r →
    ∀ j, footprint q r j → out.state.bytes j = before.bytes j
  reads : ∀ q, ∀ (_mem : q ∈ kept),
    NativeNormalize14.read out.state.bytes out.state.owners q =
      NativeNormalize14.read before.bytes before.owners q

theorem preserves {before kept mode index p funds out}
    (plan : Admitted before kept mode index p) (success : (p.pay funds).stop = none)
    (effect : Effect p funds out) (ran : NativeDotReturn14.run p funds = some out)
    (leftFresh : p.leftLoan.place ∉ kept) (rightFresh : p.rightLoan.place ∉ kept) :
    Preserved before kept mode index p out := by
  let g := (p.pay funds).state
  let limit := mark (data index) (upper mode)
  have folded : NativeGrow14.fold p.operands p.growth p.emitted = some g :=
    NativePaidGrowth14.fold_success success
  have address : out.result.address = p.result.address := by rw [effect.result]; rfl
  have identity : out.result.id = p.result.id := by rw [effect.result]; rfl
  obtain ⟨lView,lReg⟩ := resolved plan.ready.leftActive plan.ready.leftResolved
  obtain ⟨rView,rReg⟩ := resolved plan.ready.rightActive plan.ready.rightResolved
  have leftAway := NativeDomainOwners14.apart_address
    (p := p.leftLoan.place) (q := p.result) (a := p.left.region) (b := p.growth.slot.region)
    (by
      have h := plan.ready.separated.2.1
      change NativeBinary14.separate p.left.region p.left.place _ _ at h
      rw [lView,plan.ready.outputLocation] at h
      exact h)
  have rightAway := NativeDomainOwners14.apart_address
    (p := p.rightLoan.place) (q := p.result) (a := p.right.region) (b := p.growth.slot.region)
    (by
      have h := plan.ready.separated.2.2
      change NativeBinary14.separate p.right.region p.right.place _ _ at h
      rw [rView,plan.ready.outputLocation] at h
      exact h)
  have owner := returned_owned effect ran (Ne.symm leftAway) (Ne.symm rightAway)
  obtain ⟨_,allocated⟩ := NativeHeapGuard14.checked_allocatePublish_spec plan.allocated
  have oldVacant : before.owners.atAddress p.result.address = none := by
    unfold NativeHeapGuard14.allocatePublish at allocated
    obtain ⟨⟨_,_⟩,allocation,tail⟩ := Option.bind_eq_some_iff.mp allocated
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    obtain ⟨vacant,placeEq,_⟩ := NativeLoan14.allocate_spec allocation
    simpa [placeEq] using vacant
  have inPlan (q : Place) (mem : q ∈ kept) :
      q ∈ p.result :: p.leftLoan.place :: p.rightLoan.place :: kept :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))
  have keepAway (q : Place) (mem : q ∈ kept) (r : NativeSet14.Region)
      (reg : registered p.memory q = some r) : q.address ≠ p.result.address := by
    have beforeReg := (plan.regions q mem).symm.trans reg
    obtain ⟨_,found,_⟩ := NativeHeapGuard14.locate_registered beforeReg
    have hit := (NativeLoan14.locate_sound found).1
    intro eq
    rw [eq,oldVacant] at hit
    contradiction
  have sepLeft (q : Place) (mem : q ∈ kept) (r : NativeSet14.Region)
      (reg : registered p.memory q = some r) :
      NativeNormalize14.separate q p.leftLoan.place r p.left.region :=
    plan.ready.heap.separated q (inPlan q mem) p.leftLoan.place (by simp)
      (fun e => leftFresh (e ▸ mem)) r _ reg lReg
  have sepRight (q : Place) (mem : q ∈ kept) (r : NativeSet14.Region)
      (reg : registered p.memory q = some r) :
      NativeNormalize14.separate q p.rightLoan.place r p.right.region :=
    plan.ready.heap.separated q (inPlan q mem) p.rightLoan.place (by simp)
      (fun e => rightFresh (e ▸ mem)) r _ reg rReg
  have sepOld (q : Place) (mem : q ∈ kept) (r : NativeSet14.Region)
      (reg : registered p.memory q = some r) :
      NativeNormalize14.separate q p.result r p.growth.slot.region :=
    plan.ready.heap.separated q (inPlan q mem) _ (by simp)
      (fun e => keepAway q mem r reg (congrArg Place.address e)) r _ reg plan.ready.outputRegion
  have memory (q : Place) (mem : q ∈ kept) :
      out.state.owners.atAddress q.address = p.memory.atAddress q.address := by
    obtain ⟨r,_,reg,_⟩ := plan.ready.heap.live q (inPlan q mem)
    exact effect.memoryFrame _ (keepAway q mem r reg)
      (Ne.symm (NativeNormalize14.separate_headers (sepLeft q mem r reg)))
      (Ne.symm (NativeNormalize14.separate_headers (sepRight q mem r reg)))
  have regions (q : Place) (mem : q ∈ kept) :
      registered out.state.owners q = registered p.memory q :=
    NativeHeapGuard14.registered_frame (memory q mem)
  have addresses (q : Place) (mem : q ∈ kept) :
      out.state.owners.atAddress q.address = before.owners.atAddress q.address := by
    obtain ⟨r,_,reg,_⟩ := plan.ready.heap.live q (inPlan q mem)
    obtain ⟨_,loc,_⟩ := NativeHeapGuard14.locate_registered ((plan.regions q mem).symm.trans reg)
    have h := (NativeLoan14.locate_sound loc).1
    exact (memory q mem).trans (initialMemory plan (by simp [h]))
  have head : p.growth.slot.place.header = p.result.address := by rw [plan.ready.outputLocation]; rfl
  have endpoint (a : NativeGrow14.Allocation) (mem : a ∈ p.growth.plan) :
      a.data + 8*a.capacity ≤ limit := by
    rw [plan.bank] at mem
    exact NativeGrowSuffix14.plan_bounds mem
  have floor (a : NativeGrow14.Allocation) (mem : a ∈ p.growth.plan) : data index ≤ a.data := by
    rw [plan.bank] at mem
    exact NativeGrowSuffix14.plan_floor mem
  have above : data index ≤ limit := by unfold limit mark; omega
  have initialBounds : Bounds (data index) p.growth.slot := by
    obtain ⟨h,d⟩ := plan.fence.bounds p.result (by simp) _ plan.ready.outputRegion
    exact ⟨by rw [head]; exact h,d⟩
  have finalBounds := NativeGrowSuffix14.fold_bounds folded
    (show Bounds limit p.growth.slot from ⟨initialBounds.1.trans above,initialBounds.2.trans above⟩)
    endpoint
  have dataFloor := fold_floor folded (Or.inl plan.capacity) floor
  have preserved (q : Place) (mem : q ∈ kept) (r : NativeSet14.Region)
      (reg : registered p.memory q = some r) (j : Nat) (hit : footprint q r j) :
      out.state.bytes j = p.growth.bytes j := by
    have untouched := NativeHeapGuard14.footprint_disjoint (sepOld q mem r reg) hit
    have bound := plan.fence.bounds q (inPlan q mem) r reg
    have below : j < data index := by unfold footprint at hit; omega
    have headOut : NativeGrow14.Outside p.growth.slot.place.header 24 j := by
      rw [head]
      unfold NativeGrow14.Outside footprint at *
      omega
    have dataOut : NativeGrow14.Outside p.growth.slot.region.data (8*p.growth.slot.region.capacity) j := by
      unfold NativeGrow14.Outside footprint at *
      omega
    have noLeft := NativeHeapGuard14.footprint_disjoint (sepLeft q mem r reg) hit
    have noRight := NativeHeapGuard14.footprint_disjoint (sepRight q mem r reg) hit
    rw [effect.bytes]
    simpa [clear,noLeft,noRight] using
      NativeGrow14.fold_frame folded j headOut dataOut (fun a mem => Or.inl (by have h := floor a mem; omega))
  have bytes (q : Place) (mem : q ∈ kept) (r : NativeSet14.Region)
      (reg : registered before.owners q = some r) (j : Nat) (hit : footprint q r j) :
      out.state.bytes j = before.bytes j := by
    have oldReg := (plan.regions q mem).trans reg
    exact (preserved q mem r oldReg j hit).trans (plan.ready.callerBytes j
      (NativeHeapGuard14.footprint_disjoint (sepOld q mem r oldReg) hit))
  have reads (q : Place) (mem : q ∈ kept) :
      NativeNormalize14.read out.state.bytes out.state.owners q =
        NativeNormalize14.read before.bytes before.owners q := by
    obtain ⟨r,words,reg,read⟩ := plan.ready.heap.live q (inPlan q mem)
    have oldReg := (plan.regions q mem).symm.trans reg
    have beforeRead := NativeHeapGuard14.read_frame read (fun j hit =>
      (plan.ready.callerBytes j (NativeHeapGuard14.footprint_disjoint (sepOld q mem r reg) hit)).symm)
    have newRead := NativeHeapGuard14.read_frame read (preserved q mem r reg)
    simp [NativeNormalize14.read,regions q mem,reg,oldReg,beforeRead,newRead]
  have fresh : out.result ∉ kept := by
    intro mem
    obtain ⟨r,_,reg,_⟩ := plan.ready.heap.live out.result (inPlan out.result mem)
    exact keepAway out.result mem r reg address
  have sepNew (q : Place) (mem : q ∈ kept) (r : NativeSet14.Region)
      (reg : registered p.memory q = some r) :
      NativeNormalize14.separate q out.result r g.slot.region := by
    obtain ⟨ids,hh,_,dh,_⟩ := sepOld q mem r reg
    obtain ⟨headEnd,dataEnd⟩ := plan.fence.bounds q (inPlan q mem) r reg
    rw [NativeNormalize14.separate,address,identity]
    refine ⟨ids,hh,?_,dh,?_⟩ <;> unfold NativeNormalize14.disjoint <;> omega
  have keepHeap := NativeHeapGuard14.preserve
    (NativeClassEntry14.restrict plan.ready.heap inPlan) effect.registry regions preserved
  have heap : Valid out.state.bytes out.state.owners (out.result :: kept) := by
    refine ⟨effect.registry,?_,?_⟩
    · intro q mem
      rcases List.mem_cons.mp mem with rfl | keep
      · exact ⟨_,_,effect.region,by simpa [NativeNormalize14.read,effect.region] using effect.value⟩
      · exact keepHeap.live q keep
    · intro q qm t tm ne r w rq wt
      rcases List.mem_cons.mp qm with rfl | qm <;> rcases List.mem_cons.mp tm with rfl | tm
      · exact False.elim (ne rfl)
      · cases Option.some.inj (rq.symm.trans effect.region)
        exact NativeHeapGuard14.separate_symm (sepNew t tm w ((regions t tm).symm.trans wt))
      · cases Option.some.inj (wt.symm.trans effect.region)
        exact sepNew q qm r ((regions q qm).symm.trans rq)
      · exact keepHeap.separated q qm t tm ne r w rq wt
  have fenced : Fence out.state.bytes out.state.owners (out.result :: kept) limit := by
    have lBound := plan.fence.bounds p.leftLoan.place (by simp) _ lReg
    have rBound := plan.fence.bounds p.rightLoan.place (by simp) _ rReg
    have dBound := plan.fence.bounds p.result (by simp) _ plan.ready.outputRegion
    refine ⟨?_,?_,?_⟩
    · intro j free
      have below : data index ≤ j := above.trans free
      rw [effect.memoryFrame j (by omega) (by omega) (by omega)]
      exact plan.fence.memory j below
    · intro j free
      have below : data index ≤ j := above.trans free
      have lOutside := plan.fence.outside p.leftLoan.place (by simp) _ lReg below
      have rOutside := plan.fence.outside p.rightLoan.place (by simp) _ rReg below
      rw [effect.bytes]
      simp only [clear,lOutside,rOutside,ite_false]
      exact (NativeGrow14.fold_frame folded j (Or.inr (initialBounds.1.trans below))
        (Or.inr (initialBounds.2.trans below)) (fun a mem => Or.inr ((endpoint a mem).trans free))).trans
        (plan.fence.bytes j below)
    · intro q mem r reg
      rcases List.mem_cons.mp mem with rfl | keep
      · cases Option.some.inj (reg.symm.trans effect.region)
        rw [address,← head,← (NativeGrow14.fold_identity folded).1]
        exact finalBounds
      · obtain ⟨h,d⟩ := plan.fence.bounds q (inPlan q keep) r ((regions q keep).symm.trans reg)
        exact ⟨h.trans above,d.trans above⟩
  refine ⟨heap,fenced,owner,fresh,⟨address,identity⟩,⟨effect.leftGone,effect.rightGone⟩,
    ?_,addresses,bytes,reads⟩
  intro changed
  obtain ⟨a,loc,_⟩ := owner
  obtain ⟨found,eq⟩ := NativeLoan14.locate_sound loc
  have aId := congrArg Place.id eq
  have aEpoch := congrArg Place.epoch eq
  refine ⟨?_,?_⟩
  · rw [← identity,← aId]
    exact NativeRegistry14.id_lt_nextId effect.registry found
  · intro other otherFound _
    rw [← address,found] at otherFound
    cases otherFound
    change a.epoch = out.result.epoch at aEpoch
    exact aEpoch.symm ▸ changed

theorem Preserved.kept_owned {before kept mode index p out}
    (post : Preserved before kept mode index p out) {q : Place}
    (member : q ∈ kept) (owned : Owned before.owners q) : Owned out.state.owners q :=
  owned.frame (post.allocations q member)

theorem Preserved.kept_shared {before kept mode index p out}
    (post : Preserved before kept mode index p out) {ptr : NativeLoan14.Pointer}
    (member : ptr.place ∈ kept) :
    NativeSharedState14.readShared out.state.bytes out.state.owners ptr =
      NativeSharedState14.readShared before.bytes before.owners ptr := by
  by_cases live : NativeFrameGuard14.LiveShared before.owners ptr
  · have now := NativeFrameGuard14.LiveShared.memory live (post.allocations ptr.place member)
    rw [NativeSharedState14.readShared_eq now,NativeSharedState14.readShared_eq live]
    exact post.reads ptr.place member
  · have same := post.allocations ptr.place member
    rw [NativeSharedState14.readShared,NativeSharedState14.readShared]
    by_cases shared : ptr.loan.kind = .shared
    · have gone : NativeLoan14.read before.owners ptr.place.address ptr = none := by
        cases h : NativeLoan14.read before.owners ptr.place.address ptr with
        | none => rfl
        | some r => exact (live ⟨shared,r,h⟩).elim
      have gone' : NativeLoan14.read out.state.owners ptr.place.address ptr = none := by
        simpa only [NativeLoan14.read,NativeLoan14.locateLoan,locate,same] using gone
      simp [shared,gone,gone']
    · simp [shared]

theorem Preserved.stale_destination {before kept mode index p out}
    (post : Preserved before kept mode index p out) (changed : p.result.epoch < out.result.epoch) :
    registered out.state.owners p.result = none := by
  simp [registered,(post.oldEpoch changed).reject]

end RegexRel.SourceMatch.Trust.NativeDotReturnHeap14
