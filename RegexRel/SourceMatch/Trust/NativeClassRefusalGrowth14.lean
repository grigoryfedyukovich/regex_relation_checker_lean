module

public import RegexRel.SourceMatch.Trust.NativeClassRefusalDomain14

/-! During a growing binary call the destination header belongs to the
original reserved registry slot, while the current buffer and epoch are
in the growth state. Its read-only census representation combines those
two pieces of state by updating that slot, with no extra allocation or
memory write in the paid evaluator. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassRefusalGrowth14

open NativeCensusRegistry14 (Exact)
open NativeLoan14 (Place locate place store)
open NativeNormalize14 (Memory registered view footprint)
open NativeAlphabetReturn14 (resultPlace publish)
open NativeSuffix14 (Fence header data)
open NativeGrowSuffix14 (Bounds mark)

private theorem floor {ops s words g start}
    (ran : NativeGrow14.fold ops s words = some g)
    (initial : s.slot.region.capacity = 0 ∨ start ≤ s.slot.region.data)
    (bank : ∀ a ∈ s.plan, start ≤ a.data) :
    g.slot.region.capacity = 0 ∨ start ≤ g.slot.region.data := by
  induction words generalizing s with
  | nil => cases ran; exact initial
  | cons x xs ih =>
    obtain ⟨mid,pushed,rest⟩ := Option.bind_eq_some_iff.mp ran
    apply ih rest _ (fun a mem => bank a (NativeGrow14.push_plan_subset pushed a mem))
    obtain ⟨_,read⟩ := NativeGrow14.push_loaded pushed
    cases NativeGrow14.push_cases read pushed with
    | spare => exact initial
    | grow a _ _ _ response _ _ _ =>
      exact Or.inr (bank a (by simp [response]))

private theorem project_slot {before kept index p g words}
    (ready : NativeAlphabetGrowth14.Ready before kept index p)
    (ran : NativeGrow14.fold [p.a,p.b] p.growth words = some g) :
    ∃ m, publish p g = some m ∧ NativeAlphabetReturn14.Published p g m := by
  obtain ⟨a, loc, unlocked⟩ : NativeClassEntry14.Owned p.memory p.result :=
    ⟨_, ready.resultLocated, rfl⟩
  obtain ⟨found, oldPlace⟩ := NativeLoan14.locate_sound loc
  obtain ⟨head, _, id⟩ := NativeGrow14.fold_identity ran
  have decoded := NativeGrow14.fold_exact ready.empty ran
  have current := (NativeSet14.read_spec decoded).1
  have initial := (NativeSet14.read_spec ready.empty).1
  have oldEpoch : p.growth.slot.region.epoch = p.result.epoch := by
    have epoch := initial.2.2.1
    rw [ready.outputView] at epoch
    exact epoch
  have addr : g.slot.place.header = p.result.address := by
    simpa only [ready.outputView, view] using head
  have identity : g.slot.place.owner = p.result.id := by
    simpa only [ready.outputView, view] using id
  have qView : view (resultPlace p g) = g.slot.place := by
    change NativeSet14.View.mk p.result.address p.result.id g.slot.region.epoch = g.slot.place
    rw [← addr, ← identity, current.2.2.1]
  have forward : p.result.epoch ≤ (resultPlace p g).epoch := by
    rw [← oldEpoch]
    exact NativeDotReturn14.fold_epoch ran
  let b := {a with epoch := (resultPlace p g).epoch, payload := some g.slot.region}
  let m := store p.memory p.result.address (some b)
  have idOld := congrArg Place.id oldPlace
  have bPlace : place p.result.address b = resultPlace p g := by
    simp [place,b,resultPlace] at idOld ⊢
    exact idOld
  have located : locate m p.result.address (resultPlace p g) = some b := by
    rw [NativeLoan14.locate_eq m p.result.address _ b (NativeLoan14.store_here ..), ite_eq_left bPlace]
  have reg : registered m (resultPlace p g) = some g.slot.region := by
    change (locate m p.result.address (resultPlace p g)).bind _ = _
    simp [located,b]
  have frame : NativeLoan14.PreservesElsewhere p.memory m p.result.address :=
    fun q away => NativeLoan14.store_elsewhere _ _ q _ away
  refine ⟨m, ?_, ⟨⟨NativeLoan14.existing_store_idsValid ready.heap.registry.1 found rfl,?_⟩,
    reg,qView,⟨b,located,unlocked⟩,?_,rfl,frame⟩⟩
  · change publish p g = some m
    simp [publish,loc,unlocked,qView,forward,m,b]
  · intro q c hit
    by_cases here : q = p.result.address
    · subst q
      rw [show m.atAddress p.result.address = some b from NativeLoan14.store_here ..] at hit
      cases hit
      exact (show MirBorrow14.Valid (NativeLoan14.project a) from ready.heap.registry.2 _ _ found)
    · exact ready.heap.registry.2 _ _ ((frame q here).symm.trans hit)
  · apply NativeHistory14.transition found
    refine ⟨rfl,?_,fun _ _ retired => retired⟩
    have eq := congrArg Place.epoch oldPlace
    change a.epoch = p.result.epoch at eq
    simpa [b,eq] using forward

theorem reserved {clip before frame kept index bank p places}
    (exactly : Exact before.owners places)
    (ran : NativeAlphabetGrowth14.prepare clip before frame kept index bank = some p) :
    Exact p.memory (p.result :: places) := by
  unfold NativeAlphabetGrowth14.prepare at ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  dsimp only at ran
  split at ran
  · obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨_, _, _⟩, allocated, same⟩ := Option.bind_eq_some_iff.mp ran
    cases same
    obtain ⟨_, step⟩ := NativeHeapGuard14.checked_allocatePublish_spec allocated
    unfold NativeHeapGuard14.allocatePublish at step
    obtain ⟨⟨_, _⟩, step, tail⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨_, _, same⟩ := Option.bind_eq_some_iff.mp tail
    cases same
    exact (NativeCensusRegistry14.allocated exactly step).1
  · contradiction

theorem held {s raw mode index clip kept} {args : NativeAlphabetHeld14.Arguments}
    (exactly : Exact s.owners (raw :: kept))
    (ran : NativeAlphabetHeld14.prepare s raw mode index clip = some args) :
    Exact args.state.owners (raw :: args.domain :: kept) := by
  unfold NativeAlphabetHeld14.prepare at ran
  obtain ⟨⟨_, _⟩, borrowed, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_, domain⟩, constructed, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_, _, _⟩, loaned, same⟩ := Option.bind_eq_some_iff.mp ran
  cases same
  have borrowedCensus := (NativeCensusRegistry14.borrowed exactly borrowed).1
  have made := (NativeCensusDotInput14.domain borrowedCensus constructed).1
  exact (NativeCensusDotInput14.borrowed_local made loaned).1.perm (List.Perm.swap raw domain kept)

theorem census {s raw kept mode dIndex clip args index words p g used}
    (incoming : NativeAlphabetHeld14.Ready s raw kept mode dIndex clip args)
    (entered : NativeAlphabetGrowthEntry14.Entered args kept clip mode index words p)
    (prepared : NativeAlphabetGrowth14.prepare clip args.state args.frame kept index
      (NativeGrowSuffix14.plan (data index) (NativeAlphabetGrowthEntry14.bound clip mode words) 0) = some p)
    (above : NativeDotDomain14.mark mode dIndex ≤ header index)
    (exactly : Exact p.memory (p.result :: raw :: args.domain :: kept))
    (ran : NativeGrow14.fold [p.a,p.b] p.growth used = some g) :
    ∃ m, publish p g = some m ∧
      NativeCensus14.Valid g.bytes m (resultPlace p g :: raw :: args.domain :: kept)
        (NativeClassDeliver14.mark clip mode words index) ∧
      NativeFrameGuard14.LiveShared m args.accLoan ∧ NativeFrameGuard14.LiveShared m args.domainLoan ∧
      NativeNormalize14.read g.bytes m (resultPlace p g) = some used := by
  let limit := NativeClassDeliver14.mark clip mode words index
  let rest := raw :: args.domain :: kept
  let q := resultPlace p g
  let ready := entered.admitted.ready
  obtain ⟨m, projected, pub⟩ := project_slot ready ran
  have forward : data index ≤ limit := by unfold limit NativeClassDeliver14.mark mark; omega
  have hd : p.result.address = header index := by simpa only [ready.outputView, view] using ready.location
  have tracked (r : Place) (listed : r ∈ rest) :
      r ∈ p.result :: p.left.place :: p.right.place :: kept := by
    apply List.mem_cons_of_mem
    cases clip <;>
      simpa [rest, entered.left, entered.right, NativeAlphabetHeld14.Arguments.left,
        NativeAlphabetHeld14.Arguments.right, incoming.accPlace, incoming.domainPlace, or_left_comm]
        using listed
  have bounds (r : Place) (listed : r ∈ rest) :
      ∃ a, registered args.state.owners r = some a ∧
        r.address + 24 ≤ header index ∧ a.data + 8 * a.capacity ≤ header index := by
    obtain ⟨a, _, reg, _⟩ := incoming.heap.live r listed
    obtain ⟨h,d⟩ := incoming.fence.bounds r listed a reg
    exact ⟨a,reg,h.trans above,d.trans above⟩
  have away (r : Place) (listed : r ∈ rest) : r.address ≠ p.result.address := by
    obtain ⟨_,_,h,_⟩ := bounds r listed
    omega
  have reg (r : Place) (listed : r ∈ rest) : registered m r = registered p.memory r :=
    NativeHeapGuard14.registered_frame (pub.frame r.address (away r listed))
  have fenceBefore : Fence p.growth.bytes p.memory rest (data index) :=
    ready.fence.restrict (fun r listed => tracked r listed)
  have priorHeap := NativeClassEntry14.restrict ready.heap (fun r listed => tracked r listed)
  have bankEnd (a : NativeGrow14.Allocation) (mem : a ∈ p.growth.plan) :
      a.data + 8 * a.capacity ≤ limit := by
    rw [entered.admitted.bank] at mem
    exact NativeGrowSuffix14.plan_bounds mem
  have bankAbove (a : NativeGrow14.Allocation) (mem : a ∈ p.growth.plan) : data index ≤ a.data := by
    rw [entered.admitted.bank] at mem
    exact NativeGrowSuffix14.plan_floor mem
  have outBounds := NativeGrowSuffix14.fold_bounds ran
    (show Bounds limit p.growth.slot from
      ⟨ready.outputBounds.1.trans forward,ready.outputBounds.2.trans forward⟩) bankEnd
  have aboveResult := floor ran (Or.inl ready.cap) bankAbove
  have beforeRegion (r : Place) (listed : r ∈ rest) : registered p.memory r = registered args.state.owners r := by
    obtain ⟨_,_,frame⟩ := NativeAlphabetReturn14.reservation prepared
    exact NativeHeapGuard14.registered_frame (frame r.address (away r listed))
  have below (r : Place) (listed : r ∈ rest) (a) (known : registered p.memory r = some a) :
      r.address + 24 ≤ header index ∧ a.data + 8 * a.capacity ≤ header index :=
    let h := incoming.fence.bounds r listed a ((beforeRegion r listed).symm.trans known)
    ⟨h.1.trans above,h.2.trans above⟩
  have retained := NativeHeapGuard14.preserve (out := g.bytes) priorHeap pub.registry reg (by
    intro r listed a known j inside
    obtain ⟨h,d⟩ := below r listed a known
    have lower : j < header index := by unfold footprint at inside; omega
    exact NativeGrow14.fold_frame ran j (Or.inl (ready.location.symm ▸ lower))
      (by rw [NativeGrow14.Outside,ready.cap]; omega)
      (fun u member => Or.inl (by have high := bankAbove u member; unfold data at high; omega)))
  have decoded : NativeSet14.read g.bytes g.slot.region (view q) = some used := by
    rw [pub.view]
    simpa [NativeDomain14.fetch] using NativeGrow14.fold_exact ready.empty ran
  have separated (r : Place) (listed : r ∈ rest) (a) (known : registered p.memory r = some a) :
      NativeNormalize14.separate r q a g.slot.region := by
    have id := (ready.heap.separated r (tracked r listed) p.result (by simp)
      (fun same => away r listed (congrArg Place.address same)) a _ known ready.outputReg).1
    obtain ⟨h,d⟩ := below r listed a known
    have qAddress : q.address = header index := hd
    have start : header index ≤ data index := by unfold data; omega
    refine ⟨id,?_,?_,?_,?_⟩ <;> unfold NativeNormalize14.disjoint <;> omega
  have good : NativeHeapGuard14.Valid g.bytes m (q :: rest) := by
    refine ⟨pub.registry, ?_, ?_⟩
    · intro r listed
      rcases List.mem_cons.mp listed with rfl | old
      · exact ⟨_, _, pub.region, decoded⟩
      · exact retained.live r old
    · intro x hx y hy ne a b xa yb
      rcases List.mem_cons.mp hx with rfl | hx <;> rcases List.mem_cons.mp hy with rfl | hy
      · exact False.elim (ne rfl)
      · cases Option.some.inj (xa.symm.trans pub.region)
        exact NativeHeapGuard14.separate_symm (separated y hy b ((reg y hy).symm.trans yb))
      · cases Option.some.inj (yb.symm.trans pub.region)
        exact separated x hx a ((reg x hx).symm.trans xa)
      · exact retained.separated x hx y hy ne a b xa yb
  have fence : Fence g.bytes m (q :: rest) limit := by
    refine ⟨?_, ?_, ?_⟩
    · intro j free
      have dataLe := forward.trans free
      have distinct : j ≠ p.result.address := by unfold data at dataLe; omega
      exact (pub.frame j distinct).trans (fenceBefore.memory j dataLe)
    · intro j free
      exact (NativeGrow14.fold_frame ran j (Or.inr (ready.outputBounds.1.trans (forward.trans free)))
        (Or.inr (ready.outputBounds.2.trans (forward.trans free)))
        (fun a mem => Or.inr ((bankEnd a mem).trans free))).trans (fenceBefore.bytes j (forward.trans free))
    · intro r listed a known
      rcases List.mem_cons.mp listed with rfl | old
      · cases Option.some.inj (known.symm.trans pub.region)
        have h := congrArg NativeSet14.View.header pub.view
        change q.address = g.slot.place.header at h
        rw [h]
        exact outBounds
      · obtain ⟨h,d⟩ := fenceBefore.bounds r old a ((reg r old).symm.trans known)
        exact ⟨h.trans forward,d.trans forward⟩
  have overlayExact : Exact m (q :: rest) := by
    obtain ⟨a, loc, _⟩ := pub.owner
    obtain ⟨hit, same⟩ := NativeLoan14.locate_sound loc
    have updated := exactly.update (address := p.result.address) hit same pub.frame
    rwa [exactly.without_head] at updated
  have active (ptr : NativeLoan14.Pointer) (listed : ptr.place ∈ rest)
      (live : NativeFrameGuard14.LiveShared p.memory ptr) : NativeFrameGuard14.LiveShared m ptr :=
    live.memory (pub.frame _ (away _ listed))
  have ll := ready.leftLive
  have rr := ready.rightLive
  rw [entered.left] at ll
  rw [entered.right] at rr
  refine ⟨m,projected,⟨good,fence,overlayExact⟩,?_,?_,by simpa [NativeNormalize14.read,pub.region] using decoded⟩
  · apply active _ (by simp [rest,incoming.accPlace])
    cases clip <;> assumption
  · apply active _ (by simp [rest,incoming.domainPlace])
    cases clip <;> assumption

end RegexRel.SourceMatch.Trust.NativeClassRefusalGrowth14
