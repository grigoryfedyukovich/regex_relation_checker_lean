module

public import RegexRel.SourceMatch.Trust.NativeAlphabetReturn14

/-! The alphabet wrapper leaves one result and the caller's original
owners in the same registry. Its grown result determines the new fence. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeAlphabetReturnHeap14

open NativeAlphabetReturn14 (Effect domainRegion resultPlace)
open NativeAlphabetGrowthEntry14 (Entered bound value)
open NativeLoan14 (Place)
open NativeNormalize14 (registered footprint clear view)
open NativeClassEntry14 (Owned)
open NativeHeapGuard14 (Valid)
open NativeSuffix14 (Fence header data)
open NativeGrowSuffix14 (Bounds mark)

private theorem region_of_receiver {m ptr a} (live : NativeFrameGuard14.LiveShared m ptr)
    (resolved : NativeTransfer14.receiver m ptr = some a) :
    registered m ptr.place = some a.region := by
  obtain ⟨cell,loc,found,id,_,_⟩ := live.locate
  simp [NativeTransfer14.receiver,live.1,NativeLoan14.read] at resolved
  obtain ⟨r,h,eq⟩ := Option.bind_eq_some_iff.mp resolved
  cases eq
  simpa [registered,NativeLoan14.locate,found,id,loc] using h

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
    | grow a tail _ _ response _ _ _ => exact Or.inr (bank a (by simp [response]))

structure Preserved (s : NativeDomainOwners14.State) (raw : Place) (kept : List Place)
    (clip : Bool) (mode : Alphabet) (index : Nat) (words : List MirNormalization14.WordInterval)
    (p : NativeAlphabetGrowth14.Prepared) (out : NativeDomainOwners14.Returned) : Prop where
  heap : Valid out.state.bytes out.state.owners (out.result :: raw :: kept)
  fence : Fence out.state.bytes out.state.owners (out.result :: raw :: kept)
    (mark (data index) (bound clip mode words))
  owned : Owned out.state.owners out.result
  rawOwned : Owned out.state.owners raw
  fresh : out.result ∉ raw :: kept
  value : out.state.read out.result = some (value clip mode words)
  future : NativeHistory14.Future s.owners out.state.owners
  oldEpoch : p.result.epoch < out.result.epoch → NativeHistory14.Gone out.state.owners p.result
  allocations : ∀ q, ∀ (_mem : q ∈ kept),
    out.state.owners.atAddress q.address = s.owners.atAddress q.address
  regions : ∀ q, ∀ (_mem : q ∈ raw :: kept), registered out.state.owners q = registered s.owners q
  reserved : ∀ q, ∀ (_mem : q ∈ raw :: kept), ∀ r, registered s.owners q = some r →
    ∀ j, footprint q r j → out.state.bytes j = s.bytes j
  reads : ∀ q, ∀ (_mem : q ∈ raw :: kept),
    NativeNormalize14.read out.state.bytes out.state.owners q = NativeNormalize14.read s.bytes s.owners q

theorem preserves {s raw kept mode domainIndex index clip args words p funds out}
    (initial : Valid s.bytes s.owners (raw :: kept)) (rawFresh : raw ∉ kept)
    (held : NativeAlphabetHeld14.Ready s raw kept mode domainIndex clip args)
    (rawRegistered : registered args.state.owners raw = registered s.owners raw)
    (entered : Entered args kept clip mode index words p)
    (growthRan : NativeAlphabetGrowth14.prepare clip args.state args.frame kept index
      (NativeGrowSuffix14.plan (data index) (bound clip mode words) 0) = some p)
    (above : NativeDotDomain14.mark mode domainIndex ≤ header index)
    (success : (p.pay clip funds).stop = none) (effect : Effect clip args p funds out) :
    Preserved s raw kept clip mode index words p out := by
  let ready := entered.admitted.ready
  let g := (p.pay clip funds).state
  let limit := mark (data index) (bound clip mode words)
  have folded : NativeGrow14.fold [p.a,p.b] p.growth
      (NativeAlphabetGrowth14.emitted clip p.xs p.ys) = some g :=
    NativePaidGrowth14.fold_success success
  obtain ⟨_,vacant,allocated⟩ := NativeAlphabetReturn14.reservation growthRan
  have resultHeader : p.result.address = header index := by
    have h := ready.location
    rw [ready.outputView] at h
    exact h
  have address : out.result.address = p.result.address := by rw [effect.result]; rfl
  have identity : out.result.id = p.result.id := by rw [effect.result]; rfl
  have reordered (q : Place) :
      q ∈ p.left.place :: p.right.place :: kept ↔ q ∈ raw :: args.domain :: kept := by
    cases clip <;> simp [entered.left,entered.right,NativeAlphabetHeld14.Arguments.left,
      NativeAlphabetHeld14.Arguments.right,held.accPlace,held.domainPlace,or_left_comm]
  have beforeReg (q : Place) (mem : q ∈ raw :: kept) :
      registered args.state.owners q = registered s.owners q := by
    rcases List.mem_cons.mp mem with rfl | old
    · exact rawRegistered
    · exact NativeHeapGuard14.registered_frame (held.slots q old)
  have keptBefore (q : Place) (mem : q ∈ raw :: kept) : q ∈ raw :: args.domain :: kept := by
    rcases List.mem_cons.mp mem with rfl | old
    · simp
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ old)
  have tracked (q : Place) (mem : q ∈ raw :: kept) :
      q ∈ p.result :: p.left.place :: p.right.place :: kept :=
    List.mem_cons_of_mem _ ((reordered q).mpr (keptBefore q mem))
  have keptBounds (q : Place) (mem : q ∈ raw :: kept) (r : NativeSet14.Region)
      (reg : registered s.owners q = some r) :
      q.address + 24 ≤ header index ∧ r.data + 8*r.capacity ≤ header index := by
    obtain ⟨h,d⟩ := held.fence.bounds q (keptBefore q mem) r ((beforeReg q mem).trans reg)
    exact ⟨h.trans above,d.trans above⟩
  have keptAway (q : Place) (mem : q ∈ raw :: kept) : q.address ≠ p.result.address := by
    obtain ⟨r,_,reg,_⟩ := initial.live q mem
    have h := (keptBounds q mem r reg).1
    rw [resultHeader]
    omega
  have preparedReg (q : Place) (mem : q ∈ raw :: kept) :
      registered p.memory q = registered s.owners q :=
    (NativeHeapGuard14.registered_frame (allocated q.address (keptAway q mem))).trans (beforeReg q mem)
  have domainReg : registered p.memory args.domain = some (domainRegion clip p) := by
    have l := region_of_receiver ready.leftLive ready.leftResolved
    have r := region_of_receiver ready.rightLive ready.rightResolved
    cases clip
    · simpa [entered.left,NativeAlphabetHeld14.Arguments.left,held.domainPlace,domainRegion] using l
    · simpa [entered.right,NativeAlphabetHeld14.Arguments.right,held.domainPlace,domainRegion] using r
  have domMem : args.domain ∈ p.left.place :: p.right.place :: kept :=
    (reordered _).mpr (by simp)
  have domainRegBefore : registered args.state.owners args.domain = some (domainRegion clip p) := by
    obtain ⟨r,_,reg,_⟩ := held.heap.live args.domain (by simp)
    have h := (held.fence.bounds args.domain (by simp) r reg).1.trans above
    have away : args.domain.address ≠ p.result.address := by rw [resultHeader]; omega
    exact (NativeHeapGuard14.registered_frame (allocated _ away)).symm.trans domainReg
  have domBounds := held.fence.bounds args.domain (by simp) _ domainRegBefore
  have domSep (q : Place) (mem : q ∈ raw :: kept) (r : NativeSet14.Region)
      (reg : registered s.owners q = some r) :
      NativeNormalize14.separate q args.domain r (domainRegion clip p) :=
    ready.heap.separated q (tracked q mem) args.domain (List.mem_cons_of_mem _ domMem)
      (fun eq => held.distinct (eq ▸ mem)) r _ ((preparedReg q mem).trans reg) domainReg
  have allocations (q : Place) (mem : q ∈ kept) :
      out.state.owners.atAddress q.address = s.owners.atAddress q.address := by
    have member : q ∈ raw :: kept := List.mem_cons_of_mem _ mem
    obtain ⟨r,_,reg,_⟩ := initial.live q member
    obtain ⟨t,_,rawReg,_⟩ := initial.live raw (by simp)
    have awayD := Ne.symm (NativeNormalize14.separate_headers (domSep q member r reg))
    have awayRaw : q.address ≠ raw.address := by
      by_cases same : q = raw
      · subst q
        have impossible : raw ∈ kept := mem
        exact False.elim (rawFresh impossible)
      · exact Ne.symm (NativeNormalize14.separate_headers
          (initial.separated q member raw (by simp) same r t reg rawReg))
    have remaining := effect.memoryFrame q.address (keptAway q member) awayD
      (by simpa only [held.accPlace] using awayRaw)
    exact remaining.trans ((allocated _ (keptAway q member)).trans (held.slots q mem))
  have regions (q : Place) (mem : q ∈ raw :: kept) :
      registered out.state.owners q = registered s.owners q := by
    rcases List.mem_cons.mp mem with eq | old
    · subst q
      rw [← held.accPlace] at *
      exact effect.rawRegion.trans (preparedReg _ (by simp))
    · exact NativeHeapGuard14.registered_frame (allocations q old)
  have bytes (q : Place) (mem : q ∈ raw :: kept) (r : NativeSet14.Region)
      (reg : registered s.owners q = some r) (j : Nat) (hit : footprint q r j) :
      out.state.bytes j = s.bytes j := by
    obtain ⟨hd,dt⟩ := keptBounds q mem r reg
    have below : j < header index := by unfold footprint at hit; omega
    have frame := (NativeAlphabetGrowth14.prefix_preserved entered.admitted funds).2.2.2 j below
    have outside := NativeHeapGuard14.footprint_disjoint (domSep q mem r reg) hit
    rw [effect.bytes]
    simp only [clear,outside,ite_false]
    exact frame.trans (held.bytes q mem r reg j hit)
  have keepHeap := NativeHeapGuard14.preserve initial effect.registry regions bytes
  have reads (q : Place) (mem : q ∈ raw :: kept) :
      NativeNormalize14.read out.state.bytes out.state.owners q =
        NativeNormalize14.read s.bytes s.owners q := by
    obtain ⟨r,_,reg,decoded⟩ := initial.live q mem
    have decoded' := NativeHeapGuard14.read_frame decoded (bytes q mem r reg)
    simp [NativeNormalize14.read,regions q mem,reg,decoded,decoded']
  have aboveData : data index ≤ limit := by unfold limit mark; omega
  have endpoint (a : NativeGrow14.Allocation) (mem : a ∈ p.growth.plan) :
      a.data + 8*a.capacity ≤ limit := by
    rw [entered.admitted.bank] at mem
    exact NativeGrowSuffix14.plan_bounds mem
  have floor (a : NativeGrow14.Allocation) (mem : a ∈ p.growth.plan) : data index ≤ a.data := by
    rw [entered.admitted.bank] at mem
    exact NativeGrowSuffix14.plan_floor mem
  have finalBounds := NativeGrowSuffix14.fold_bounds folded
    (show Bounds limit p.growth.slot from
      ⟨ready.outputBounds.1.trans aboveData,ready.outputBounds.2.trans aboveData⟩) endpoint
  have floor' := fold_floor folded (Or.inl ready.cap) floor
  have fresh : out.result ∉ raw :: kept := fun m => keptAway out.result m address
  have sep (q : Place) (mem : q ∈ raw :: kept) (r : NativeSet14.Region)
      (reg : registered s.owners q = some r) :
      NativeNormalize14.separate q out.result r g.slot.region := by
    have distinct : q ≠ p.result := fun eq => keptAway q mem (congrArg Place.address eq)
    have ids := (ready.heap.separated q (tracked q mem) p.result (by simp) distinct r _
      ((preparedReg q mem).trans reg) ready.outputReg).1
    obtain ⟨hd,dt⟩ := keptBounds q mem r reg
    rw [NativeNormalize14.separate,address,identity,resultHeader]
    have top : header index ≤ data index := by unfold data; omega
    refine ⟨ids,?_,?_,?_,?_⟩ <;> unfold NativeNormalize14.disjoint <;> omega
  have decoded : NativeSet14.read out.state.bytes g.slot.region (view out.result) =
      some (NativeAlphabetGrowth14.emitted clip p.xs p.ys) := by
    apply NativeHeapGuard14.read_frame (bytes := g.bytes)
    · rw [effect.outputView]
      exact NativeGrow14.fold_exact ready.empty folded
    · intro j hit
      have hh : out.result.address = header index := address.trans resultHeader
      have hD := domBounds.1.trans above
      have dD := domBounds.2.trans above
      have top : header index ≤ data index := by unfold data; omega
      have outside : ¬ footprint args.domain (domainRegion clip p) j := by
        unfold footprint at hit ⊢
        omega
      simp [effect.bytes,clear,outside,g]
  have heap : Valid out.state.bytes out.state.owners (out.result :: raw :: kept) := by
    refine ⟨effect.registry,?_,?_⟩
    · intro q mem
      rcases List.mem_cons.mp mem with rfl | keep
      · exact ⟨_,_,effect.registered,decoded⟩
      · exact keepHeap.live q keep
    · intro q qm t tm ne r w rq wt
      rcases List.mem_cons.mp qm with rfl | qm <;> rcases List.mem_cons.mp tm with rfl | tm
      · exact False.elim (ne rfl)
      · cases Option.some.inj (rq.symm.trans effect.registered)
        exact NativeHeapGuard14.separate_symm (sep t tm w ((regions t tm).symm.trans wt))
      · cases Option.some.inj (wt.symm.trans effect.registered)
        exact sep q qm r ((regions q qm).symm.trans rq)
      · exact keepHeap.separated q qm t tm ne r w rq wt
  have fence : Fence out.state.bytes out.state.owners (out.result :: raw :: kept) limit := by
    have resultBound := ready.fence.bounds p.result (by simp) _ ready.outputReg
    have domainBound := ready.fence.bounds args.domain (List.mem_cons_of_mem _ domMem) _ domainReg
    obtain ⟨r,_,reg,_⟩ := initial.live raw (by simp)
    have rawBound := ready.fence.bounds raw (tracked raw (by simp)) r ((preparedReg raw (by simp)).trans reg)
    refine ⟨?_,?_,?_⟩
    · intro j free
      have below := aboveData.trans free
      rw [effect.memoryFrame j (by omega) (by omega) (by rw [held.accPlace]; omega)]
      exact ready.fence.memory j below
    · intro j free
      have below := aboveData.trans free
      have outDom := ready.fence.outside args.domain (List.mem_cons_of_mem _ domMem) _ domainReg below
      rw [effect.bytes]
      simp only [clear,outDom,ite_false]
      exact (NativeGrow14.fold_frame folded j (Or.inr (ready.outputBounds.1.trans below))
        (Or.inr (ready.outputBounds.2.trans below))
        (fun a mem => Or.inr ((endpoint a mem).trans free))).trans (ready.fence.bytes j below)
    · intro q mem r reg
      rcases List.mem_cons.mp mem with rfl | keep
      · cases Option.some.inj (reg.symm.trans effect.registered)
        have h : out.result.address = g.slot.place.header := congrArg NativeSet14.View.header effect.outputView
        rw [h]
        exact finalBounds
      · obtain ⟨h,d⟩ := ready.fence.bounds q (tracked q keep) r
          ((preparedReg q keep).trans ((regions q keep).symm.trans reg))
        exact ⟨h.trans aboveData,d.trans aboveData⟩
  refine ⟨heap,fence,effect.owned,held.accPlace ▸ effect.rawOwned,fresh,?_,
    held.future.trans (ready.future.trans effect.future),?_,allocations,regions,bytes,reads⟩
  · rw [NativeDomainOwners14.State.read_words]
    have decoded' : NativeSet14.read out.state.bytes (p.pay clip funds).state.slot.region (view out.result) =
        some (NativeAlphabetGrowth14.emitted clip p.xs p.ys) := decoded
    simp only [NativeNormalize14.read,effect.registered,Option.bind_some,decoded',Option.map_some]
    have v := NativeAlphabetGrowthEntry14.returned entered success
    rw [NativeDomain14.values,NativeDomain14.fetch,← effect.outputView] at v
    have grown : NativeSet14.read g.bytes g.slot.region (view out.result) =
        some (NativeAlphabetGrowth14.emitted clip p.xs p.ys) := by
      rw [effect.outputView]
      exact NativeGrow14.fold_exact ready.empty folded
    change (NativeSet14.read g.bytes g.slot.region (view out.result)).map _ = _ at v
    simpa [grown] using v
  · intro changed
    obtain ⟨a,loc,_⟩ := effect.owned
    obtain ⟨found,eq⟩ := NativeLoan14.locate_sound loc
    have ai : a.id = out.result.id := congrArg Place.id eq
    have ae : a.epoch = out.result.epoch := congrArg Place.epoch eq
    refine ⟨?_,?_⟩
    · rw [← identity,← ai]
      exact NativeRegistry14.id_lt_nextId effect.registry found
    · intro other otherFound _
      rw [← address,found] at otherFound
      cases otherFound
      exact ae.symm ▸ changed

theorem returns {s raw kept mode domainIndex index clip args words p funds}
    (initial : Valid s.bytes s.owners (raw :: kept)) (rawFresh : raw ∉ kept)
    (heldRan : NativeAlphabetHeld14.prepare s raw mode domainIndex clip = some args)
    (held : NativeAlphabetHeld14.Ready s raw kept mode domainIndex clip args)
    (entered : Entered args kept clip mode index words p)
    (growthRan : NativeAlphabetGrowth14.prepare clip args.state args.frame kept index
      (NativeGrowSuffix14.plan (data index) (bound clip mode words) 0) = some p)
    (above : NativeDotDomain14.mark mode domainIndex ≤ header index)
    (success : (p.pay clip funds).stop = none) :
    ∃ out, NativeAlphabetReturn14.run clip args p funds = some out ∧
      Effect clip args p funds out ∧ Preserved s raw kept clip mode index words p out := by
  obtain ⟨out,ran,effect⟩ := NativeAlphabetReturn14.returns heldRan held entered growthRan success
  exact ⟨out,ran,effect,preserves initial rawFresh held (NativeAlphabetLoans14.acc_region heldRan)
    entered growthRan above success effect⟩

theorem returns_pinned (im : NativeAlphabetReturn14.Image bytes manifest)
    {s raw kept mode domainIndex index clip args words p funds}
    (initial : Valid s.bytes s.owners (raw :: kept)) (rawFresh : raw ∉ kept)
    (heldRan : NativeAlphabetHeld14.prepare s raw mode domainIndex clip = some args)
    (held : NativeAlphabetHeld14.Ready s raw kept mode domainIndex clip args)
    (entered : Entered args kept clip mode index words p)
    (growthRan : NativeAlphabetGrowth14.prepare clip args.state args.frame kept index
      (NativeGrowSuffix14.plan (data index) (bound clip mode words) 0) = some p)
    (above : NativeDotDomain14.mark mode domainIndex ≤ header index)
    (success : (p.pay clip funds).stop = none) :
    ∃ out, NativeAlphabetReturn14.run clip args p funds = some out ∧
      Effect clip args p funds out ∧ Preserved s raw kept clip mode index words p out ∧
      (im.entry.calls.raw.capture.image.splitOn "\n")[NativeAlphabetGrowthEntry14.parserLine clip-1]? =
        some (NativeAlphabetGrowthEntry14.parserRow clip) ∧
      (im.entry.calls.raw.capture.image.splitOn "\n")[(NativeDomainOwners14.alphabetSite clip).line-1]? =
        some (NativeDomainOwners14.alphabetSite clip).render ∧
      ∀ row, ∀ (_mem : row ∈ NativeAlphabetReturn14.rows clip),
        (im.entry.calls.raw.capture.image.splitOn "\n")[row.1-1]? = some row.2 := by
  obtain ⟨out,ran,effect,post⟩ := returns initial rawFresh heldRan held entered growthRan above success
  obtain ⟨parser,call,_,_⟩ := NativeAlphabetGrowthEntry14.pinned_returned im.entry entered success
  exact ⟨out,ran,effect,post,parser,call,im.lines clip⟩

end RegexRel.SourceMatch.Trust.NativeAlphabetReturnHeap14
