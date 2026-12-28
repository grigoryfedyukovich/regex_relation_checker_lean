module

public import RegexRel.SourceMatch.Trust.NativeCoexistUnion14
public import RegexRel.SourceMatch.Trust.NativeCoexistSort14
public import RegexRel.SourceMatch.Trust.NativeClassBoot14

/-! The class writes only through its own suffix owners. Old caller
vectors may reside anywhere below the original frontier. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCoexistClassSuffix14

open NativeCoexist14 (Keeps)
open NativeNormalize14 (Memory registered footprint clear view)
open NativeLoan14 (Place)
open NativeSuffix14 (header data nextIndex endAddress)
open NativeDomainOwners14 (State)
open NativeClassUpdate14 (Candidate Initial Effect)
open NativeCoexistUnion14 (Above lift_output charged)

structure Owner (cut : Nat) (m : Memory) (p : Place) : Prop where
  header : cut ≤ p.address
  payload : ∀ r, registered m p = some r → 0 < r.capacity → cut ≤ r.data

theorem Owner.known {cut m p r} (head : cut ≤ p.address)
    (data : 0 < r.capacity → cut ≤ r.data) (reg : registered m p = some r) :
    Owner cut m p := by
  refine ⟨head,?_⟩
  intro s known
  cases Option.some.inj (known.symm.trans reg)
  exact data

theorem Owner.outside {cut m p r q} (owner : Owner cut m p)
    (reg : registered m p = some r) (before : q < cut) :
    ¬ footprint p r q := by
  have head := owner.header
  have body := owner.payload r reg
  unfold footprint
  by_cases cap : 0 < r.capacity
  · have := body cap
    omega
  · omega

theorem Owner.frame {cut m after p} (owner : Owner cut m p)
    (same : after.atAddress p.address = m.atAddress p.address) : Owner cut after p :=
  ⟨owner.header,fun r reg => owner.payload r ((NativeHeapGuard14.registered_frame same).symm.trans reg)⟩

theorem Owner.clear {cut m p r bytes} (owner : Owner cut m p)
    (reg : registered m p = some r) : Keeps cut bytes (clear bytes p r) :=
  fun q before => by simp [NativeNormalize14.clear,owner.outside reg before]

theorem allocated {cut m after address p} {r : NativeSet14.Region}
    (head : cut ≤ address) (body : 0 < r.capacity → cut ≤ r.data)
    (ran : NativeLoan14.allocate m address r = some (p,after)) : Owner cut after p := by
  apply Owner.known _ body (NativeHeapGuard14.allocate_registered ran)
  rw [(NativeLoan14.allocate_spec ran).2.1]
  exact head

theorem checked {cut bytes m places address data capacity items p out after}
    (head : cut ≤ address) (body : 0 < capacity → cut ≤ data)
    (ran : NativeHeapGuard14.checkedAllocatePublish bytes m places address data capacity items =
      some (p,out,after)) :
    Keeps cut bytes out ∧ Owner cut after p := by
  obtain ⟨_,allocatedRun⟩ := NativeHeapGuard14.checked_allocatePublish_spec ran
  unfold NativeHeapGuard14.allocatePublish at allocatedRun
  obtain ⟨⟨q,next⟩,stored,allocatedRun⟩ := Option.bind_eq_some_iff.mp allocatedRun
  obtain ⟨written,created,same⟩ := Option.bind_eq_some_iff.mp allocatedRun
  have own := allocated head body stored
  have frame := NativeCoexistFrames14.publish_keeps own.header body created
  cases same
  exact ⟨frame,own⟩

theorem checked_old {bytes m places address data capacity items p out after}
    (ran : NativeHeapGuard14.checkedAllocatePublish bytes m places address data capacity items =
      some (p,out,after)) {q : Place} (live : m.atAddress q.address ≠ none) :
    after.atAddress q.address = m.atAddress q.address := by
  obtain ⟨_,made⟩ := NativeHeapGuard14.checked_allocatePublish_spec ran
  unfold NativeHeapGuard14.allocatePublish at made
  obtain ⟨⟨_,_⟩,alloc,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp made
  cases same
  obtain ⟨vacant,_,_,_,elsewhere⟩ := NativeLoan14.allocate_spec alloc
  exact elsewhere q.address (fun eq => live (eq.symm ▸ vacant))

theorem boot {cut frontier cap f s bytes m out}
    (enclosed : cut ≤ frontier)
    (ran : NativeClassBoot14.run cap f s bytes m (nextIndex frontier) = some out) :
    Keeps cut bytes out.bytes ∧ Owner cut out.memory out.owner ∧ cut ≤ endAddress (nextIndex frontier) 0 := by
  unfold NativeClassBoot14.run at ran
  obtain ⟨⟨p,after⟩,allocatedRun,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨written,published,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp ran
  cases same
  have bound := enclosed.trans (NativeSuffix14.nextIndex_above frontier)
  have endBound : cut ≤ endAddress (nextIndex frontier) 0 := by unfold endAddress data; omega
  have empty : NativeSet14.publish bytes (NativeConstruct14.emptyRegion (NativeClassBoot14.cell m))
      (NativeClassBoot14.constructorView m (nextIndex frontier)) [] = some written := by
    unfold NativeConstruct14.emptySet at published
    rw [MirCharsetEmptyCall14.empty_exact (NativeClassBoot14.cell m) rfl rfl] at published
    exact published
  refine ⟨?_,allocated bound (by simp [NativeHeapGuard14.fresh]) allocatedRun,endBound⟩
  intro q below
  apply NativeSet14.frame empty q
  · exact .inl (below.trans_le bound)
  · simp [NativeConstruct14.emptyRegion]; omega

theorem unit {cut frontier tok words bytes m p q kept out after}
    (enclosed : cut ≤ frontier)
    (ran : NativeClassRequests14.prepare frontier tok words bytes m p kept = some (q,out,after)) :
    Keeps cut bytes out ∧ Owner cut after q := by
  have above := enclosed.trans (NativeSuffix14.nextIndex_above frontier)
  exact checked above (fun _ => by unfold data; omega) ran

theorem registered_old {k cap f s bytes m} (i : Initial k cap f s bytes m) :
    registered m i.old = some i.oldRegion := by
  simp [registered,NativeLoan14.locate,Initial.old,NativeLoan14.place,i.oldFound,i.oldPayload]

theorem registered_item {k cap f s bytes m} (i : Initial k cap f s bytes m) :
    registered m i.item = some i.itemRegion := by
  simp [registered,NativeLoan14.locate,Initial.item,NativeLoan14.place,i.itemFound,i.itemPayload]

theorem updated {raw manifest k cap f s bytes m} {im : NativeClassUpdate14.Input raw manifest}
    {i : Initial k cap f s bytes m} {cut c out}
    (left : Owner cut m i.old) (right : Owner cut m i.item) (above : Above cut c)
    (effect : Effect im i c out) :
    Keeps cut bytes out.bytes ∧ Owner cut out.memory out.owner := by
  have own : cut ≤ out.owner.address := by rw [effect.owner]; exact above.1
  refine ⟨?_,Owner.known own (fun _ => above.2) effect.registered⟩
  intro q low
  exact effect.bytesFrame q ⟨.inl (low.trans_le above.1),.inl (low.trans_le above.2)⟩
    (left.outside (registered_old i) low) (right.outside (registered_item i) low)

theorem paid {raw manifest k cap f s bytes m} (im : NativeClassUpdate14.Input raw manifest)
    (i : Initial k cap f s bytes m) {cut kept meter cursor endpoints pool out}
    (tracking : NativeClassGuard14.Tracking i kept)
    (left : Owner cut m i.old) (right : Owner cut m i.item)
    (above : ∀ c ∈ pool, Above cut c)
    (ran : (NativeClassCost14.paidRun meter cursor k endpoints cap f s kept pool bytes m).output =
      .ok (some out)) :
    Keeps cut bytes out.bytes ∧ Owner cut out.memory out.owner ∧
      ∀ q ∈ kept, out.memory.atAddress q.address = m.atAddress q.address := by
  rw [NativeClassCost14.paidRun,NativeClassCost14.operands_eq i] at ran
  dsimp only at ran
  split at ran
  · cases ran
  · obtain ⟨c,mem,effect,guarded⟩ := NativeClassGuard14.checked_preserves im i tracking (lift_output (charged ran))
    obtain ⟨frame,own⟩ := updated left right (above c (List.mem_filter.mp mem).1) effect
    exact ⟨frame,own,guarded.allocations⟩

end RegexRel.SourceMatch.Trust.NativeCoexistClassSuffix14
