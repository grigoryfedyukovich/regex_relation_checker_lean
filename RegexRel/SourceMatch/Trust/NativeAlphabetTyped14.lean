module

public import RegexRel.SourceMatch.Trust.NativeAlphabetJournal14
public import RegexRel.SourceMatch.Trust.NativeAlphabetReturn14
public import RegexRel.SourceMatch.Trust.NativeClassStep14
public import RegexRel.SourceMatch.Trust.NativeAlphabetCost14

/-! Relate both physically held capacities and decoded operand words to
the typed class publication state. The cumulative growth budget is
reported separately from the simultaneous live-byte push journal. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeAlphabetTyped14

open NativeAlphabetGrowth14 (Prepared)
open NativeAlphabetGrowthEntry14 (Entered bound)
open NativeAlphabetJournal14 (run typed observation nativeValues typedValues rawCapacity domainCapacity)
open NativeDomainOwners14 (State)
open NativeNormalize14 (registered)
open NativeLoan14 (Place Pointer)
open NativeSuffix14 (header data)
open MirNormalization14 (WordInterval project)
open MirPaid14 (Meter)
open ClassPublicationTimeline (domainSlots)
open MirPaidClassLoopAgreement14 (pushes)

private theorem domain_capacity {s out : State} {layout mode keep d}
    (ran : NativeDomainOwners14.make s layout mode keep = some (out,d)) :
    ∃ r, registered out.owners d = some r ∧ r.capacity = layout.domain.capacity := by
  unfold NativeDomainOwners14.make at ran
  obtain ⟨⟨src,one⟩,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨dst,two⟩,reserved,ran⟩ := Option.bind_eq_some_iff.mp ran
  dsimp only at ran
  split at ran
  · obtain ⟨⟨bytes,m⟩,built,done⟩ := Option.bind_eq_some_iff.mp ran
    cases done
    have reg := (NativeDomainOwners14.reserve_spec reserved).2.2.1
    unfold NativeConstants14.run at built
    obtain ⟨_,_,built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_,_,built⟩ := Option.bind_eq_some_iff.mp built
    split at built
    · obtain ⟨_,_,normalized⟩ := Option.bind_eq_some_iff.mp built
      obtain ⟨_,_,_,_,_,_,_,_,_,_,separate,_,_,_,_,_,_,freed⟩ :=
        NativeNormalize14.run_spec normalized
      have same := (NativeLoan14.free_spec freed).2.2.2 d.address
        (NativeNormalize14.separate_headers separate)
      exact ⟨layout.domain.region one,(NativeHeapGuard14.registered_frame same).trans reg,rfl⟩
    · contradiction
  · contradiction

private theorem held_domain {s : State} {raw mode index clip args}
    (ran : NativeAlphabetHeld14.prepare s raw mode index clip = some args) :
    ∃ r, registered args.state.owners args.domain = some r ∧ r.capacity = domainSlots mode := by
  unfold NativeAlphabetHeld14.prepare at ran
  obtain ⟨⟨_,_⟩,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨made,d⟩,built,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨after,f,ptr⟩,borrowed,done⟩ := Option.bind_eq_some_iff.mp ran
  cases done
  obtain ⟨r,reg,capacity⟩ := domain_capacity built
  unfold NativeDomainOwners14.borrowLocalFrom at borrowed
  obtain ⟨_,_,borrowed⟩ := Option.bind_eq_some_iff.mp borrowed
  obtain ⟨⟨_,_⟩,loan,borrowed⟩ := Option.bind_eq_some_iff.mp borrowed
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp borrowed
  cases eq
  refine ⟨r,((NativeDomainOwners14.borrow_owner loan).2 d).trans reg,?_⟩
  exact capacity.trans (NativeAlphabetCost14.capacity_eq mode)

private theorem slot_region {m : NativeNormalize14.Memory} {ptr : Pointer} {a : NativeDomain14.Slot}
    (live : NativeFrameGuard14.LiveShared m ptr)
    (got : NativeTransfer14.receiver m ptr = some a) :
    registered m ptr.place = some a.region := by
  obtain ⟨alloc,located,found,id,_,_⟩ := live.locate
  unfold NativeTransfer14.receiver at got
  rw [ite_eq_left live.1] at got
  obtain ⟨r,read,eq⟩ := Option.bind_eq_some_iff.mp got
  cases eq
  simpa [registered,NativeLoan14.locate,found,id,NativeLoan14.read,located] using read

private theorem physical_state {s : State} {p : Place} {old : MirPaidClassUnion14.State}
    (physical : NativeClassCost14.physical s.bytes s.owners p = some old) :
    ∃ r, registered s.owners p = some r ∧
      NativeNormalize14.read s.bytes s.owners p = some old.words ∧ r.capacity = old.capacity := by
  unfold NativeClassCost14.physical at physical
  obtain ⟨r,reg,physical⟩ := Option.bind_eq_some_iff.mp physical
  obtain ⟨items,read,physical⟩ := Option.bind_eq_some_iff.mp physical
  cases physical
  exact ⟨r,reg,read,rfl⟩

structure Representation (clip : Bool) (mode : Alphabet) (old : MirPaidClassUnion14.State)
    (p : Prepared) : Prop where
  raw : rawCapacity clip p = old.capacity
  domain : domainCapacity clip p = domainSlots mode
  left : p.xs = if clip then old.words else MirAlphabet14.scalarIntervals mode
  right : p.ys = if clip then MirAlphabet14.scalarIntervals mode else old.words

theorem representation {s : State} {raw : Place} {kept clip mode domainIndex index args old p}
    (physical : NativeClassCost14.physical s.bytes s.owners raw = some old)
    (heldRan : NativeAlphabetHeld14.prepare s raw mode domainIndex clip = some args)
    (held : NativeAlphabetHeld14.Ready s raw kept mode domainIndex clip args)
    (entered : Entered args kept clip mode index old.words p)
    (growthRan : NativeAlphabetGrowth14.prepare clip args.state args.frame kept index
      (NativeGrowSuffix14.plan (data index) (bound clip mode old.words) 0) = some p)
    (above : NativeDotDomain14.mark mode domainIndex ≤ header index) :
    Representation clip mode old p := by
  obtain ⟨rawR,rawReg,_,rawCap⟩ := physical_state physical
  obtain ⟨domainR,domainReg,domainCap⟩ := held_domain heldRan
  have rawBefore := (NativeAlphabetLoans14.acc_region heldRan).trans rawReg
  have ready := entered.admitted.ready
  have leftReg := slot_region ready.leftLive ready.leftResolved
  have rightReg := slot_region ready.rightLive ready.rightResolved
  obtain ⟨_,_,elsewhere⟩ := NativeAlphabetReturn14.reservation growthRan
  have resultAddr : p.result.address = header index := by
    have h := ready.location
    rw [ready.outputView] at h
    exact h
  have registeredBefore (q : Place) (member : q ∈ raw :: args.domain :: kept)
      (r : NativeSet14.Region) (reg : registered args.state.owners q = some r) :
      registered p.memory q = some r := by
    have below := ((held.fence.bounds q member r reg).1).trans above
    have diff : q.address ≠ p.result.address := by rw [resultAddr]; omega
    exact (NativeHeapGuard14.registered_frame (elsewhere _ diff)).trans reg
  have accReg := registeredBefore raw (by simp) rawR rawBefore
  have domReg := registeredBefore args.domain (by simp) domainR domainReg
  have eqLeft := entered.left
  have eqRight := entered.right
  refine ⟨?_,?_,?_,?_⟩
  · cases clip
    · have reg : registered p.memory raw = some p.b.region := by
        simpa [eqRight,NativeAlphabetHeld14.Arguments.right,held.accPlace] using rightReg
      have same := Option.some.inj (reg.symm.trans accReg)
      simpa [rawCapacity,same] using rawCap
    · have reg : registered p.memory raw = some p.a.region := by
        simpa [eqLeft,NativeAlphabetHeld14.Arguments.left,held.accPlace] using leftReg
      have same := Option.some.inj (reg.symm.trans accReg)
      simpa [rawCapacity,same] using rawCap
  · cases clip
    · have reg : registered p.memory args.domain = some p.a.region := by
        simpa [eqLeft,NativeAlphabetHeld14.Arguments.left,held.domainPlace] using leftReg
      have same := Option.some.inj (reg.symm.trans domReg)
      simpa [domainCapacity,same] using domainCap
    · have reg : registered p.memory args.domain = some p.b.region := by
        simpa [eqRight,NativeAlphabetHeld14.Arguments.right,held.domainPlace] using rightReg
      have same := Option.some.inj (reg.symm.trans domReg)
      simpa [domainCapacity,same] using domainCap
  · apply NativeClassCost14.words_eq
    cases clip <;> simpa [MirAlphabet14.scalar_projection] using entered.leftWords
  · apply NativeClassCost14.words_eq
    cases clip <;> simpa [MirAlphabet14.scalar_projection] using entered.rightWords

def phase (meter : Meter) (cursor owner : Nat) (clip : Bool) (mode : Alphabet)
    (old : MirPaidClassUnion14.State) : MirPaid14.Exec MirNormalization14.Vector :=
  let domain := MirAlphabet14.scalarIntervals mode
  let out := MirBorrow14.fresh owner ([] : List WordInterval)
  if clip then
    MirPaidClassPublish14.intersection meter cursor old.capacity (domainSlots mode)
      old.words domain (old.words.length+domain.length+1) 0 0 out
  else
    MirPaidClassPublish14.subtraction meter cursor old.capacity (domainSlots mode)
      old.words (domain.length+1) (MirBorrow14.fresh (owner+1) domain) out

theorem phase_eq (meter : Meter) (cursor : Nat) {clip mode old p}
    (physical : Representation clip mode old p) :
    typed meter cursor old.capacity (domainSlots mode) clip p =
      phase meter cursor p.result.id clip mode old := by
  have l := physical.left
  have r := physical.right
  cases clip <;> simp [typed,phase] at l r ⊢ <;> rw [l,r]

theorem agrees (meter : Meter) (cursor : Nat) {args kept clip mode index old p}
    (entered : Entered args kept clip mode index old.words p)
    (physical : Representation clip mode old p) :
    observation nativeValues (run meter cursor clip p).journal.erase =
      observation typedValues (typed meter cursor old.capacity (domainSlots mode) clip p).erase := by
  rw [← physical.raw,← physical.domain]
  exact NativeAlphabetJournal14.typed_agrees meter cursor entered.admitted

theorem agrees_machine (meter : Meter) (cursor : Nat)
    {cap f kept state old clip mode domainIndex index args p}
    (valid : NativeClassStep14.Valid cap f kept state old)
    (heldRan : NativeAlphabetHeld14.prepare state.heap state.owner mode domainIndex clip = some args)
    (held : NativeAlphabetHeld14.Ready state.heap state.owner kept mode domainIndex clip args)
    (entered : Entered args kept clip mode index old.words p)
    (growthRan : NativeAlphabetGrowth14.prepare clip args.state args.frame kept index
      (NativeGrowSuffix14.plan (data index) (bound clip mode old.words) 0) = some p)
    (above : NativeDotDomain14.mark mode domainIndex ≤ header index) :
    Representation clip mode old p ∧
    observation nativeValues (run meter cursor clip p).journal.erase =
      observation typedValues (typed meter cursor old.capacity (domainSlots mode) clip p).erase := by
  have physical := representation valid.read heldRan held entered growthRan above
  exact ⟨physical,agrees meter cursor entered physical⟩

theorem agrees_phase (meter : Meter) (cursor : Nat) {args kept clip mode index old p}
    (entered : Entered args kept clip mode index old.words p)
    (physical : Representation clip mode old p) :
    observation nativeValues (run meter cursor clip p).journal.erase =
      observation typedValues (phase meter cursor p.result.id clip mode old).erase := by
  rw [← phase_eq meter cursor physical]
  exact agrees meter cursor entered physical

theorem funded {args kept clip mode index raw p funds}
    (entered : Entered args kept clip mode index raw p)
    (enough : ((NativeGrowSuffix14.plan (data index) (bound clip mode raw) 0).map
      NativePaidGrowth14.allocationBytes).sum ≤ funds) :
    (p.pay clip funds).stop = none := by
  apply NativeAlphabetGrowth14.funded entered.admitted
  rwa [entered.admitted.bank]

def funds (clip : Bool) (mode : Alphabet) (raw : List WordInterval) : Nat :=
  32 * (bound clip mode raw + 1)

private theorem bank_cost (addr top upper cap : Nat) (ordered : addr ≤ top)
    (ends : ∀ a ∈ NativeGrowSuffix14.plan addr upper cap, a.data + 8*a.capacity ≤ top) :
    ((NativeGrowSuffix14.plan addr upper cap).map NativePaidGrowth14.allocationBytes).sum ≤
      top - addr := by
  by_cases needed : cap < upper
  · let first : NativeGrow14.Allocation := ⟨addr,NativeGrow14.growthCapacity cap⟩
    let next := addr + 8 * first.capacity
    have eq : NativeGrowSuffix14.plan addr upper cap =
        first :: NativeGrowSuffix14.plan next upper first.capacity := by
      unfold NativeGrowSuffix14.plan
      rw [NativeGrowthPlan14.reservations,ite_eq_left needed]
    have limit : next ≤ top := ends first (by rw [eq]; exact List.mem_cons_self)
    have later := bank_cost next top upper first.capacity limit
      (fun b mem => ends b (by rw [eq]; exact List.mem_cons_of_mem _ mem))
    rw [eq,List.map_cons,List.sum_cons]
    change 8*first.capacity + (List.map NativePaidGrowth14.allocationBytes
      (NativeGrowSuffix14.plan next upper first.capacity)).sum ≤ top - addr
    have location : next = addr + 8*first.capacity := rfl
    omega
  · simp [NativeGrowSuffix14.plan,NativeGrowthPlan14.reservations,needed]
termination_by upper - cap
decreasing_by
  have grows := NativeGrow14.growthCapacity_room cap
  change upper - NativeGrow14.growthCapacity cap < upper - cap
  omega

theorem numeric_funded {args kept clip mode index raw p amount}
    (entered : Entered args kept clip mode index raw p) (enough : funds clip mode raw ≤ amount) :
    (p.pay clip amount).stop = none := by
  apply funded entered
  let addr := data index
  let limit := NativeGrowSuffix14.mark addr (bound clip mode raw)
  have ordered : addr ≤ limit := by unfold limit NativeGrowSuffix14.mark; omega
  have cost := bank_cost addr limit (bound clip mode raw) 0 ordered
    (fun _ member => NativeGrowSuffix14.plan_bounds member)
  exact cost.trans (by simpa [addr,limit,NativeGrowSuffix14.mark,funds] using enough)

theorem address_bounds {args kept clip mode index raw p}
    (entered : Entered args kept clip mode index raw p)
    (budget : NativeGrowSuffix14.Budget (data index) (bound clip mode raw)) :
    p.result.address = header index ∧
    NativeGrowSuffix14.Bounds (data index) p.a ∧ NativeGrowSuffix14.Bounds (data index) p.b ∧
    ∀ a ∈ p.growth.plan, data index ≤ a.data ∧ a.data+8*a.capacity < 2^63 := by
  have ready := entered.admitted.ready
  have result := ready.location
  rw [ready.outputView] at result
  refine ⟨result,ready.inputBounds p.a (by simp),ready.inputBounds p.b (by simp),?_⟩
  intro a member
  rw [entered.admitted.bank] at member
  exact ⟨NativeGrowSuffix14.plan_floor member,
    (NativeGrowSuffix14.plan_bounds member).trans_lt budget⟩

theorem live_and_cumulative {args kept clip mode index raw p amount}
    (meter : Meter) (cursor : Nat) (entered : Entered args kept clip mode index raw p)
    (amountFits : funds clip mode raw ≤ amount)
    (livePaid : ∃ value, (run meter cursor clip p).journal.output = .ok value) :
    (p.pay clip amount).stop = none ∧ (run meter cursor clip p).state = (p.pay clip amount).state := by
  have complete := numeric_funded entered amountFits
  exact ⟨complete,NativeAlphabetJournal14.same_paid meter cursor amount entered.admitted
    complete livePaid⟩

theorem journal_complete {before kept index clip p bankUpper}
    (meter : Meter) (cursor : Nat) (admitted : NativeAlphabetGrowth14.Admitted before kept index clip p bankUpper)
    (livePaid : ∃ value, (run meter cursor clip p).journal.output = .ok value) :
    let out := run meter cursor clip p
    out.journal = ⟨pushes cursor (rawCapacity clip p) (domainCapacity clip p) 0
      (NativeAlphabetGrowth14.emitted clip p.xs p.ys).length,.ok (some out.state)⟩ ∧
    NativeGrow14.fold [p.a,p.b] p.growth (NativeAlphabetGrowth14.emitted clip p.xs p.ys) = some out.state ∧
    NativeGrowingCalls14.body (NativeAlphabetGrowth14.operation clip) p.a p.b p.growth =
      some out.state := by
  obtain ⟨full,native,trace⟩ := NativeAlphabetJournal14.exact meter cursor admitted
  obtain ⟨value,ok⟩ := livePaid
  have ended := trace.ending
  rw [ok] at ended
  obtain ⟨valueEq,stateEq,count⟩ := ended
  have ran := trace.journal
  simp only [List.length_nil] at ran
  have notDenied : (pushes cursor (rawCapacity clip p) (domainCapacity clip p) 0
      (NativeAlphabetGrowth14.emitted clip p.xs p.ys).length).find? meter.fails = none := by
    cases found : (pushes cursor (rawCapacity clip p) (domainCapacity clip p) 0
        (NativeAlphabetGrowth14.emitted clip p.xs p.ys).length).find? meter.fails with
    | none => rfl
    | some cut =>
      have event := Journal.stopped meter.fails meter.parents _ cut found
        (fun _ => MirPaid14.pure full)
      rw [event] at ran
      have same := congrArg Journal.Receipt.output ran
      rw [ok] at same
      contradiction
  rw [Journal.admitted meter.fails meter.parents _ notDenied] at ran
  refine ⟨?_,stateEq.symm ▸ native,?_⟩
  · simpa [MirPaid14.pure,Journal.Receipt.pure,Journal.Receipt.prepend,stateEq] using ran
  · have r := admitted.ready
    cases clip
    · exact (NativeSubtract14.subtract_agrees_fold r.leftRead r.rightRead r.empty r.apart).trans
        (stateEq.symm ▸ native)
    · exact (NativeIntersect14.intersect_agrees_fold r.leftRead r.rightRead r.empty r.apart).trans
        (stateEq.symm ▸ native)

end RegexRel.SourceMatch.Trust.NativeAlphabetTyped14
