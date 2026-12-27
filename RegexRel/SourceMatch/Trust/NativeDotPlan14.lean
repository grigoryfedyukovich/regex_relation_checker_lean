module

public import RegexRel.SourceMatch.Trust.NativeDotGrowth14
public import RegexRel.SourceMatch.Trust.NativeGrowSuffix14
public import RegexRel.SourceMatch.Trust.NativeGrowingCalls14

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeDotPlan14

open NativeDomainOwners14 (State)
open NativeDotGrowth14 (Prepared Ready)
open NativeNormalize14 (registered view footprint)
open NativeLoan14 (Place Pointer)
open NativeDomain14 (Slot fetch)
open NativeSuffix14 (Fence header data)
open NativeGrowSuffix14 (Bounds Budget plan mark)
open NativePaidGrowth14 (allocationBytes)

def upper (mode : Alphabet) : Nat :=
  2 * (RustCharsetPrimitives.alphabetIntervals mode).length

def funds (mode : Alphabet) : Nat := 32 * (upper mode + 1)

theorem emitted_bound {before kept mode p} (ready : Ready before kept mode p) :
    p.emitted.length ≤ upper mode := by
  have left := congrArg List.length ready.leftValue
  have right := congrArg List.length ready.rightValue
  simp only [List.length_map, RustCharsetPrimitives.singleton, List.length_cons, List.length_nil,
    Nat.zero_add] at left right
  have bound := NativeGrowingCalls14.subtract_upper p.leftWords p.rightWords
  rw [← NativeSubtract14.subtractWords_length] at bound
  unfold Prepared.emitted upper NativeGrowingCalls14.upper at *
  rw [right, left] at bound
  change _ ≤ (RustCharsetPrimitives.alphabetIntervals mode).length * 2 at bound
  omega

private theorem reserve_empty {s : State} {places : List Place} {limit index bankUpper : Nat}
    (valid : NativeHeapGuard14.Valid s.bytes s.owners places) (fence : Fence s.bytes s.owners places limit)
    (above : limit ≤ header index) (positive : 0 < index) (budget : Budget (data index) bankUpper) :
    ∃ (p : Place) (out : State),
      NativeHeapGuard14.checkedAllocatePublish s.bytes s.owners places (header index) 4 0 [] =
        some (p, out.bytes, out.owners) ∧ p = ⟨header index, s.owners.nextId, 0⟩ ∧
      registered out.owners p = some (NativeHeapGuard14.fresh s.owners 4 0) ∧
      Fence out.bytes out.owners (p :: places) (data index) := by
  let p : Place := ⟨header index, s.owners.nextId, 0⟩
  let r := NativeHeapGuard14.fresh s.owners 4 0
  let out : State := ⟨NativeSet14.install s.bytes r (view p) [],
    {NativeLoan14.store s.owners (header index)
      (some ⟨s.owners.nextId, 0, 0, some r, []⟩) with nextId := s.owners.nextId + 1}⟩
  have fits : NativeHeapGuard14.Fits s.owners places (header index) 4 0 := by
    intro q member t reg
    obtain ⟨h, d⟩ := fence.bounds q member t reg
    exact ⟨Or.inr (Or.inr (Or.inr (h.trans above))), Or.inr (Or.inr (Or.inr (d.trans above))),
      Or.inl rfl, Or.inl rfl⟩
  have vacant : VecPayload14.vacant s.bytes (header index) 3 = true := by
    rw [VecPayload14.vacant_iff]
    intro off _
    exact fence.bytes _ (by omega)
  have width : data index ≤ 2^64 := by unfold Budget mark at budget; omega
  have ready : NativeSet14.Ready s.bytes r (view p) 0 := by
    refine ⟨?_, ?_, ?_, width, ?_, vacant, by rfl⟩
    · simp [r, p, view, NativeHeapGuard14.fresh, NativeSet14.current]
    · change 0 < header index
      unfold header
      omega
    · change header index % 8 = 0
      unfold header
      omega
    · change (VecHeader14.Header.mk 0 4 0).legal
      decide
  have allocated : NativeLoan14.allocate s.owners (header index) r = some (p, out.owners) :=
    NativeHeapGuard14.allocate_exact (fence.memory _ above)
  have ran : NativeHeapGuard14.checkedAllocatePublish s.bytes s.owners places (header index) 4 0 [] =
      some (p, out.bytes, out.owners) := by
    simp [NativeHeapGuard14.checkedAllocatePublish, NativeHeapGuard14.allocatePublish,
      NativeHeapGuard14.fitsCheck_iff.mpr fits, show NativeHeapGuard14.fresh s.owners 4 0 = r from rfl,
      allocated, NativeSet14.publish_exact (xs := []) ready, out]
  have reg := NativeHeapGuard14.allocate_registered allocated
  obtain ⟨_, _, _, kept, frame⟩ := NativeHeapGuard14.checked_extend valid ran
  have forward : limit ≤ data index := by unfold data; omega
  refine ⟨p, out, ran, rfl, reg, ⟨?_, ?_, ?_⟩⟩
  · intro q h
    have hne : q ≠ header index := by unfold data at h; omega
    rw [(NativeLoan14.allocate_spec allocated).2.2.2.2 q hne]
    exact fence.memory q (forward.trans h)
  · intro q h
    rw [frame q]
    · exact fence.bytes q (forward.trans h)
    · simp only [p, footprint, NativeHeapGuard14.fresh, data] at h ⊢
      omega
  · intro q member t found
    rcases List.mem_cons.mp member with same | old
    · subst q
      have eq := Option.some.inj (reg.symm.trans found)
      subst t
      have h : 4 ≤ data index := by unfold data; omega
      exact ⟨Nat.le_refl _, h⟩
    · obtain ⟨h, d⟩ := fence.bounds q old t ((kept q old).1.symm.trans found)
      exact ⟨h.trans forward, d.trans forward⟩

private theorem resolved_slot {m : NativeNormalize14.Memory} {l : Pointer} {a : Slot}
    (live : NativeFrameGuard14.LiveShared m l) (resolved : NativeTransfer14.receiver m l = some a) :
    registered m l.place = some a.region ∧ a.place = view l.place := by
  obtain ⟨_, got, found, id, _, _⟩ := live.locate
  unfold NativeTransfer14.receiver at resolved
  rw [ite_eq_left live.1] at resolved
  obtain ⟨r, read, eq⟩ := Option.bind_eq_some_iff.mp resolved
  cases eq
  simp [NativeLoan14.read, got] at read
  simp [registered, NativeLoan14.locate, found, id, read]

structure Admitted (before : State) (kept : List Place) (mode : Alphabet)
    (index : Nat) (p : Prepared) : Prop where
  ready : Ready before kept mode p
  location : p.result.address = header index
  capacity : p.growth.slot.region.capacity = 0
  bank : p.growth.plan = plan (data index) (upper mode) 0
  fence : Fence p.growth.bytes p.memory (p.result :: p.leftLoan.place :: p.rightLoan.place :: kept)
    (data index)
  fits : NativeGrow14.PlanReady p.operands p.growth 0 p.emitted.length
  regions : ∀ (q : Place) (_member : q ∈ kept), registered p.memory q = registered before.owners q
  allocated : NativeHeapGuard14.checkedAllocatePublish before.bytes before.owners
    (p.leftLoan.place :: p.rightLoan.place :: kept) (header index) 4 0 [] =
    some (p.result, p.growth.bytes, p.memory)

theorem enter {s before : State} {layout single mode args l r} {kept : List Place} {limit index : Nat}
    (initial : NativeRegistry14.Valid s.owners)
    (entered : NativeDotState14.arguments s layout single mode = some (before, args, l, r))
    (valid : NativeHeapGuard14.Valid before.bytes before.owners (l.place :: r.place :: kept))
    (fence : Fence before.bytes before.owners (l.place :: r.place :: kept) limit)
    (above : limit ≤ header index) (positive : 0 < index) (budget : Budget (data index) (upper mode)) :
    ∃ p : Prepared, NativeDotGrowth14.enter s layout single mode kept (header index)
      (plan (data index) (upper mode) 0) = some p ∧ Admitted before kept mode index p ∧
      p.leftLoan = l ∧ p.rightLoan = r := by
  obtain ⟨result, out, allocated, resultEq, reg, newFence⟩ := reserve_empty valid fence above positive budget
  obtain ⟨p, ran, ready, leq, req, result', memory', bytes', bank, _, _, _⟩ :=
    NativeDotGrowth14.prepare_exact initial entered (plan := plan (data index) (upper mode) 0) valid allocated
  have fenced : Fence p.growth.bytes p.memory
      (p.result :: p.leftLoan.place :: p.rightLoan.place :: kept) (data index) := by
    simpa only [leq, req, result', memory', bytes'] using newFence
  have region : p.growth.slot.region = NativeHeapGuard14.fresh before.owners 4 0 := by
    apply Option.some.inj
    rw [← ready.outputRegion, result', memory', reg]
  have cap : p.growth.slot.region.capacity = 0 := by rw [region]; rfl
  have output : Bounds (data index) p.growth.slot := by
    have h := fenced.bounds p.result (by simp) _ ready.outputRegion
    exact ⟨by rw [ready.outputLocation]; exact h.1, h.2⟩
  obtain ⟨leftReg, leftView⟩ := resolved_slot ready.leftActive ready.leftResolved
  obtain ⟨rightReg, rightView⟩ := resolved_slot ready.rightActive ready.rightResolved
  have inputs (a : Slot) (member : a ∈ p.operands) : Bounds (data index) a := by
    simp only [Prepared.operands, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact ⟨by rw [leftView]; exact (fenced.bounds _ (by simp) _ leftReg).1,
        (fenced.bounds _ (by simp) _ leftReg).2⟩
    · exact ⟨by rw [rightView]; exact (fenced.bounds _ (by simp) _ rightReg).1,
        (fenced.bounds _ (by simp) _ rightReg).2⟩
  have apart : NativeGrow14.allApart p.operands p.growth.slot = true := by
    rw [NativeGrow14.allApart_iff]
    intro a member
    simp only [Prepared.operands, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact ready.separated.2.1
    · exact ready.separated.2.2
  have aligned : data index % 8 = 0 := by unfold data header; omega
  have pos : 0 < data index := by unfold data; omega
  have planReady := NativeGrowSuffix14.ready fenced (Nat.le_refl _) pos aligned inputs output apart budget
    (Nat.zero_le _) (by simpa using emitted_bound ready)
  have growth : (⟨p.growth.bytes, p.growth.slot,
      plan (data index) (upper mode) p.growth.slot.region.capacity⟩ : NativeGrow14.State) = p.growth := by
    rw [cap, ← bank]
  have keptRegions := (NativeHeapGuard14.checked_extend valid allocated).2.2.2.1
  refine ⟨p, ran, ⟨ready, by rw [result', resultEq], cap, bank, fenced, growth ▸ planReady, ?_, ?_⟩, leq, req⟩
  · intro q member
    rw [memory']
    exact (keptRegions q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member))).1
  · simpa only [leq, req, result', bytes', memory'] using allocated

private theorem bank_charge (addr bound upper capacity : Nat) (ordered : addr ≤ bound)
    (ends : ∀ (a : NativeGrow14.Allocation) (_member : a ∈ plan addr upper capacity),
      a.data + 8 * a.capacity ≤ bound) :
    (plan addr upper capacity |>.map allocationBytes).sum ≤ bound - addr := by
  by_cases needed : capacity < upper
  · let a : NativeGrow14.Allocation := ⟨addr, NativeGrow14.growthCapacity capacity⟩
    let next := addr + 8 * a.capacity
    have eq : plan addr upper capacity = a :: plan next upper a.capacity := by
      unfold plan
      rw [NativeGrowthPlan14.reservations, ite_eq_left needed]
    have nextBound : next ≤ bound := ends a (by rw [eq]; exact List.mem_cons_self)
    have tail := bank_charge next bound upper a.capacity nextBound
      (fun b member => ends b (by rw [eq]; exact List.mem_cons_of_mem _ member))
    rw [eq, List.map_cons, List.sum_cons]
    change 8 * a.capacity + (List.map allocationBytes (plan next upper a.capacity)).sum ≤ bound - addr
    have addrEq : next = addr + 8 * a.capacity := rfl
    omega
  · simp [plan, NativeGrowthPlan14.reservations, needed]
termination_by upper - capacity
decreasing_by
  have grows := NativeGrow14.growthCapacity_room capacity
  change upper - NativeGrow14.growthCapacity capacity < upper - capacity
  omega

private theorem pay_complete {operands : List Slot} {start out : NativeGrow14.State}
    {items : List MirNormalization14.WordInterval} {amount : Nat}
    (native : NativeGrow14.fold operands start items = some out)
    (enough : (start.plan.map allocationBytes).sum ≤ amount) :
    (NativePaidGrowth14.fold operands start amount items).stop = none := by
  induction items generalizing start amount with
  | nil => rfl
  | cons item items ih =>
    obtain ⟨next, one, tail⟩ := Option.bind_eq_some_iff.mp native
    obtain ⟨used, bank, price⟩ := NativePaidGrowth14.charge_plan one
    rw [bank, List.map_append, List.sum_append, ← price] at enough
    have fits : NativePaidGrowth14.charge start next ≤ amount := by omega
    have step := NativePaidGrowth14.step_ok_iff.mpr ⟨one, fits, rfl⟩
    have completed := ih (amount := amount - NativePaidGrowth14.charge start next) tail (by omega)
    simp [NativePaidGrowth14.fold, step, completed]

private theorem not_invalid {operands : List Slot} {start out : NativeGrow14.State}
    {items : List MirNormalization14.WordInterval} (amount : Nat)
    (native : NativeGrow14.fold operands start items = some out) :
    (NativePaidGrowth14.fold operands start amount items).stop ≠ some .invalid := by
  induction items generalizing start amount with
  | nil => simp [NativePaidGrowth14.fold]
  | cons item items ih =>
    obtain ⟨next, one, tail⟩ := Option.bind_eq_some_iff.mp native
    cases step : NativePaidGrowth14.step operands start amount item with
    | error reason =>
      cases reason with
      | invalid =>
        have no := NativePaidGrowth14.step_invalid_iff.mp step
        simp [one] at no
      | denied cost => simp [NativePaidGrowth14.fold, step]
    | ok result =>
      obtain ⟨actual, left⟩ := result
      obtain ⟨ran, _, _⟩ := NativePaidGrowth14.step_ok_iff.mp step
      have same := Option.some.inj (one.symm.trans ran)
      subst actual
      simpa [NativePaidGrowth14.fold, step] using ih left tail

private theorem native {before kept mode index p} (admitted : Admitted before kept mode index p) :
    ∃ out : NativeGrow14.State, NativeGrow14.fold p.operands p.growth p.emitted = some out :=
  NativeGrow14.fold_attempt admitted.ready.empty admitted.fits

/-- The cumulative byte charge is covered by the bank size bound. -/
theorem complete {before kept mode index p amount} (admitted : Admitted before kept mode index p)
    (enough : funds mode ≤ amount) : (p.pay amount).stop = none := by
  obtain ⟨out, ran⟩ := native admitted
  apply pay_complete ran
  rw [admitted.bank]
  have bound := bank_charge (data index) (mark (data index) (upper mode)) (upper mode) 0
    (by unfold mark; omega) (fun _ member => NativeGrowSuffix14.plan_bounds member)
  unfold mark at bound
  simpa [funds] using bound.trans (show data index + 32 * (upper mode + 1) - data index ≤ amount by
    unfold funds at enough
    omega)

theorem run_complete {s before : State} {layout single mode args l r} {kept : List Place}
    {limit index amount : Nat}
    (initial : NativeRegistry14.Valid s.owners)
    (entered : NativeDotState14.arguments s layout single mode = some (before, args, l, r))
    (valid : NativeHeapGuard14.Valid before.bytes before.owners (l.place :: r.place :: kept))
    (fence : Fence before.bytes before.owners (l.place :: r.place :: kept) limit)
    (above : limit ≤ header index) (positive : 0 < index) (budget : Budget (data index) (upper mode))
    (enough : funds mode ≤ amount) :
    ∃ p : Prepared, NativeDotGrowth14.run s layout single mode kept (header index)
      (plan (data index) (upper mode) 0) amount = some (p, p.pay amount) ∧
      Admitted before kept mode index p ∧ (p.pay amount).stop = none ∧
      p.leftLoan = l ∧ p.rightLoan = r := by
  obtain ⟨p, ran, admitted, lhs, rhs⟩ := enter initial entered valid fence above positive budget
  exact ⟨p, by simp [NativeDotGrowth14.run, ran], admitted, complete admitted enough, lhs, rhs⟩

private theorem shared_resolved {m : NativeNormalize14.Memory} {l : Pointer} {a : Slot} {bytes xs}
    (live : NativeFrameGuard14.LiveShared m l) (resolved : NativeTransfer14.receiver m l = some a)
    (read : fetch bytes a = some xs) : NativeSharedState14.readShared bytes m l = some xs := by
  obtain ⟨reg, loc⟩ := resolved_slot live resolved
  rw [NativeSharedState14.readShared_eq live]
  simpa [NativeNormalize14.read, reg, ← loc, fetch] using read

/-- Even with insufficient funds the state contains the exact accepted
prefix, and both caller loans still decode on that state. -/
theorem accepted_prefix {before kept mode index p} (admitted : Admitted before kept mode index p) (amount : Nat) :
    (p.pay amount).stop ≠ some .invalid ∧
      fetch (p.pay amount).state.bytes (p.pay amount).state.slot =
        some (p.emitted.take (p.pay amount).accepted) ∧
      NativeSharedState14.readShared (p.pay amount).state.bytes p.memory p.leftLoan = some p.leftWords ∧
      NativeSharedState14.readShared (p.pay amount).state.bytes p.memory p.rightLoan = some p.rightWords := by
  obtain ⟨out, all⟩ := native admitted
  have paid := (NativePaidGrowth14.fold_spec p.operands p.growth amount p.emitted).1
  have contents := (paid.valid admitted.ready.empty admitted.fits.1).1
  have left := NativeGrow14.fold_preserved paid.native (by simp [Prepared.operands]) admitted.ready.leftRead
  have right := NativeGrow14.fold_preserved paid.native (by simp [Prepared.operands]) admitted.ready.rightRead
  exact ⟨not_invalid amount all, contents,
    shared_resolved admitted.ready.leftActive admitted.ready.leftResolved left,
    shared_resolved admitted.ready.rightActive admitted.ready.rightResolved right⟩

/-- An unrelated registered vector below the result header is readable
through the caller registry after every accepted prefix. -/
theorem kept_read {before kept mode index p} (admitted : Admitted before kept mode index p)
    (amount : Nat) (q : Place) (member : q ∈ kept) {r : NativeSet14.Region} {xs}
    (reg : registered before.owners q = some r)
    (below : q.address + 24 ≤ header index ∧ r.data + 8 * r.capacity ≤ header index)
    (read : NativeSet14.read before.bytes r (view q) = some xs) :
    NativeNormalize14.read (p.pay amount).state.bytes p.memory q = some xs := by
  have paid := (NativePaidGrowth14.fold_spec p.operands p.growth amount p.emitted).1
  have agree (x : Nat) (inside : footprint q r x) : (p.pay amount).state.bytes x = before.bytes x := by
    have bound : x < header index := by unfold footprint at inside; omega
    have head : NativeGrow14.Outside p.growth.slot.place.header 24 x := by
      rw [admitted.ready.outputLocation, NativeGrow14.Outside]
      exact Or.inl (by change x < p.result.address; rw [admitted.location]; exact bound)
    have payload : NativeGrow14.Outside p.growth.slot.region.data (8 * p.growth.slot.region.capacity) x := by
      unfold NativeGrow14.Outside
      rw [admitted.capacity]
      omega
    have bank (a : NativeGrow14.Allocation) (mem : a ∈ p.growth.plan) :
        NativeGrow14.Outside a.data (8 * a.capacity) x := by
      rw [admitted.bank] at mem
      have lo := NativeGrowSuffix14.plan_floor mem
      unfold data at lo
      exact Or.inl (by omega)
    have untouched : ¬ footprint p.result p.growth.slot.region x := by
      unfold footprint
      rw [admitted.location, admitted.capacity]
      omega
    exact (NativeGrow14.fold_frame paid.native x head payload bank).trans
      (admitted.ready.callerBytes x untouched)
  have newReg := (admitted.regions q member).trans reg
  rw [NativeNormalize14.read, newReg, Option.bind_some]
  exact NativeHeapGuard14.read_frame read agree

end RegexRel.SourceMatch.Trust.NativeDotPlan14
