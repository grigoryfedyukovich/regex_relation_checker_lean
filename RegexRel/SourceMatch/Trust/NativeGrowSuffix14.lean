module

public import RegexRel.SourceMatch.Trust.NativeGrowthPlan14
public import RegexRel.SourceMatch.Trust.NativeSuffix14

/-! A growth plan on an existing heap. Its initial slot and operands can
have any legal layout below the suffix. The bank contains only the
geometrically disjoint payload reservations for genuine growth steps. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeGrowSuffix14

open MirIntervalBytes14 (Heap)
open NativeNormalize14 (Memory registered view footprint)
open NativeLoan14 (Place)
open NativeSuffix14 (Fence)
open NativeDomain14 (Slot apart)
open NativeBinary14 (disjoint)
open NativeGrow14 (Allocation PlanReady growthCapacity moved allApart)

def plan (addr upper capacity : Nat) : List Allocation :=
  NativeGrowthPlan14.reservations upper addr capacity

def mark (addr upper : Nat) : Nat := addr + 32 * (upper + 1)

def Budget (addr upper : Nat) : Prop := mark addr upper < 2^63

def Bounds (limit : Nat) (p : Slot) : Prop :=
  p.place.header + 24 ≤ limit ∧ p.region.data + 8 * p.region.capacity ≤ limit

theorem slot_bounds {bytes : Heap} {m : Memory} {places : List Place} {limit : Nat}
    (fence : Fence bytes m places limit) (p : Place) (member : p ∈ places)
    (r : NativeSet14.Region) (reg : registered m p = some r) :
    Bounds limit ⟨r, view p⟩ :=
  fence.bounds p member r reg

theorem plan_floor {addr upper capacity : Nat} {a : Allocation}
    (member : a ∈ plan addr upper capacity) : addr ≤ a.data :=
  (NativeGrowthPlan14.reservations_order upper addr capacity).1 a member

private theorem next_small {capacity upper : Nat} (needed : capacity < upper) :
    growthCapacity capacity ≤ 2 * (upper + 1) := by
  unfold growthCapacity
  exact max_le (by omega) (by omega)

private theorem next_credit {base addr capacity : Nat} (credit : addr ≤ base + 16 * capacity) :
    addr + 8 * growthCapacity capacity ≤ base + 16 * growthCapacity capacity := by
  have twice : 2 * capacity ≤ growthCapacity capacity := Nat.le_max_right _ _
  omega

private theorem bank_bound (base upper addr capacity : Nat)
    (credit : addr ≤ base + 16 * capacity) (a : Allocation) (member : a ∈ plan addr upper capacity) :
    a.data + 8 * a.capacity ≤ mark base upper := by
  unfold plan at member
  rw [NativeGrowthPlan14.reservations] at member
  split at member
  · rename_i needed
    rcases List.mem_cons.mp member with same | tail
    · subst a
      have limit := next_credit credit
      have small := next_small needed
      unfold mark
      change addr + 8 * growthCapacity capacity ≤ base + 32 * (upper + 1)
      omega
    · exact bank_bound base upper (addr + 8 * growthCapacity capacity) (growthCapacity capacity)
        (next_credit credit) a tail
  · simp at member
termination_by upper - capacity
decreasing_by
  have larger := NativeGrow14.growthCapacity_room capacity
  omega

theorem plan_bounds {addr upper capacity : Nat} {a : Allocation}
    (member : a ∈ plan addr upper capacity) : a.data + 8 * a.capacity ≤ mark addr upper :=
  bank_bound addr upper addr capacity (by omega) a member

private theorem moved_apart {operands : List Slot} {d : Slot} {a : Allocation} {limit : Nat}
    (inputBounds : ∀ (p : Slot) (_member : p ∈ operands), Bounds limit p)
    (apartNow : allApart operands d = true) (floor : limit ≤ a.data) :
    allApart operands (moved d a) = true := by
  rw [NativeGrow14.allApart_iff] at apartNow ⊢
  intro p member
  obtain ⟨headerEnd, dataEnd⟩ := inputBounds p member
  obtain ⟨owner, hh, _, dh, _⟩ := apartNow p member
  exact ⟨owner, hh, Or.inr (Or.inr (Or.inl (headerEnd.trans floor))), dh,
    Or.inr (Or.inr (Or.inl (dataEnd.trans floor)))⟩

private theorem scheduled {operands : List Slot} {d : Slot} {limit base addr upper len count : Nat}
    (inputBounds : ∀ (p : Slot) (_member : p ∈ operands), Bounds limit p)
    (apartNow : allApart operands d = true)
    (headEnd : d.place.header + 24 ≤ addr)
    (dataEnd : d.region.data + 8 * d.region.capacity ≤ addr)
    (floor : limit ≤ addr) (positive : 0 < addr) (aligned : addr % 8 = 0)
    (credit : addr ≤ base + 16 * d.region.capacity) (budget : Budget base upper)
    (lenFits : len ≤ d.region.capacity) (enough : len + count ≤ upper) :
    (NativeGrow14.schedule operands d (plan addr upper d.region.capacity) len count).isSome = true := by
  induction count generalizing d addr len with
  | zero => rfl
  | succ remaining ih =>
    by_cases spare : len < d.region.capacity
    · have step : NativeGrow14.planStep operands d (plan addr upper d.region.capacity) len =
          some (d, plan addr upper d.region.capacity) := by
        simp [NativeGrow14.planStep, apartNow, spare]
      simpa only [NativeGrow14.schedule, step, Bind.bind, Option.bind_some] using
        ih apartNow headEnd dataEnd floor positive aligned credit (by omega : len + 1 ≤ d.region.capacity)
          (by omega : len + 1 + remaining ≤ upper)
    · have filled : len = d.region.capacity := by omega
      have needed : d.region.capacity < upper := by omega
      let next := growthCapacity d.region.capacity
      let a : Allocation := ⟨addr, next⟩
      let after := addr + 8 * next
      have credit' : after ≤ base + 16 * next := next_credit credit
      have larger : d.region.capacity < next := NativeGrow14.growthCapacity_room _
      have small : next ≤ 2 * (upper + 1) := next_small needed
      have width : after < 2^63 := by
        unfold Budget mark at budget
        omega
      have legal : (NativeSet14.descriptor (moved d a).region (d.region.capacity + 1)).legal := by
        change d.region.capacity + 1 ≤ next ∧ 0 < addr ∧ addr % 4 = 0 ∧
          8 * next < 2^63 ∧ addr < 2^64 ∧ after ≤ 2^64
        have above : addr ≤ after := Nat.le_add_right _ _
        have size : 8 * next ≤ after := Nat.le_add_left _ _
        exact ⟨by omega, positive, by omega, by omega, by omega, by omega⟩
      have grow : NativeGrow14.Growth d a :=
        ⟨rfl, legal, Or.inr (Or.inr (Or.inl headEnd)), Or.inr (Or.inr (Or.inl dataEnd))⟩
      have apartNext : allApart operands (moved d a) = true := moved_apart inputBounds apartNow floor
      have planned : plan addr upper d.region.capacity = a :: plan after upper next := by
        unfold plan
        rw [NativeGrowthPlan14.reservations, ite_eq_left needed]
      have step : NativeGrow14.planStep operands d (plan addr upper d.region.capacity) len =
          some (moved d a, plan after upper next) := by
        simp [NativeGrow14.planStep, apartNow, filled, planned, grow, apartNext]
      have advance : addr ≤ after := Nat.le_add_right _ _
      have nextLen : len + 1 ≤ (moved d a).region.capacity := by
        change len + 1 ≤ next
        omega
      have nextCapacity : (moved d a).region.capacity = next := rfl
      simpa only [NativeGrow14.schedule, step, Bind.bind, Option.bind_some, nextCapacity] using
        ih apartNext (headEnd.trans advance) (by rfl : a.data + 8 * a.capacity ≤ after)
          (floor.trans advance) (positive.trans_le advance)
          (by change (addr + 8 * next) % 8 = 0; omega)
          credit' nextLen (by omega : len + 1 + remaining ≤ upper)

/-- The actual caller's bytes are used by the growing-vector plan.
The fence separates the complete bank from all tracked reservations. -/
theorem ready {bytes : Heap} {m : Memory} {places : List Place} {operands : List Slot}
    {d : Slot} {limit addr upper len count : Nat}
    (fence : Fence bytes m places limit) (above : limit ≤ addr) (positive : 0 < addr)
    (aligned : addr % 8 = 0)
    (inputBounds : ∀ (p : Slot) (_member : p ∈ operands), Bounds limit p)
    (outputBounds : Bounds limit d) (apart : allApart operands d = true)
    (budget : Budget addr upper) (lenFits : len ≤ d.region.capacity) (enough : len + count ≤ upper) :
    PlanReady operands ⟨bytes, d, plan addr upper d.region.capacity⟩ len count := by
  have headEnd := outputBounds.1.trans above
  have dataEnd := outputBounds.2.trans above
  refine ⟨⟨?_, (NativeGrowthPlan14.reservations_order upper addr d.region.capacity).2⟩,
    scheduled inputBounds apart headEnd dataEnd above positive aligned (by omega) budget lenFits enough⟩
  intro a member
  have bottom := plan_floor member
  refine ⟨?_, Or.inr (Or.inr (Or.inl (headEnd.trans bottom))),
    Or.inr (Or.inr (Or.inl (dataEnd.trans bottom)))⟩
  rw [VecPayload14.vacant_iff]
  intro j _
  exact fence.bytes _ (by omega)

/-- Even uninitialized spare capacity of a tracked owner lies outside every
growth response. -/
theorem plan_disjoint {bytes : Heap} {m : Memory} {places : List Place} {limit addr upper capacity : Nat}
    (fence : Fence bytes m places limit) (above : limit ≤ addr)
    {a : Allocation} (bank : a ∈ plan addr upper capacity)
    (p : Place) (member : p ∈ places) (r : NativeSet14.Region) (reg : registered m p = some r) :
    disjoint p.address 24 a.data (8 * a.capacity) ∧
      disjoint r.data (8 * r.capacity) a.data (8 * a.capacity) := by
  obtain ⟨headEnd, dataEnd⟩ := fence.bounds p member r reg
  have floor := above.trans (plan_floor bank)
  exact ⟨Or.inr (Or.inr (Or.inl (headEnd.trans floor))),
    Or.inr (Or.inr (Or.inl (dataEnd.trans floor)))⟩

/-- The slot after a successful fold ends within the same bound as its
initial reservation and the supplied responses. -/
theorem fold_bounds {operands : List Slot} {s out : NativeGrow14.State}
    {items : List MirNormalization14.WordInterval} {limit : Nat}
    (ran : NativeGrow14.fold operands s items = some out) (initial : Bounds limit s.slot)
    (bank : ∀ (a : Allocation) (_member : a ∈ s.plan), a.data + 8 * a.capacity ≤ limit) :
    Bounds limit out.slot := by
  induction items generalizing s with
  | nil =>
    cases ran
    exact initial
  | cons item items ih =>
    obtain ⟨mid, pushed, folded⟩ := Option.bind_eq_some_iff.mp ran
    apply ih folded _ (fun a member => bank a (NativeGrow14.push_plan_subset pushed a member))
    have headEnd : mid.slot.place.header + 24 ≤ limit := by
      rw [(NativeGrow14.push_identity pushed).1]
      exact initial.1
    obtain ⟨xs, read⟩ := NativeGrow14.push_loaded pushed
    refine ⟨headEnd, ?_⟩
    cases NativeGrow14.push_cases read pushed with
    | spare _ _ => exact initial.2
    | grow a rest _ _ response _ _ _ =>
      exact bank a (by rw [response]; exact List.mem_cons_self)

/-- The fold leaves the suffix at the end of the bank vacant. -/
theorem fold_suffix {bytes : Heap} {m : Memory} {places : List Place} {operands : List Slot}
    {d : Slot} {out : NativeGrow14.State} {items : List MirNormalization14.WordInterval}
    {limit addr upper : Nat}
    (fence : Fence bytes m places limit) (above : limit ≤ addr) (initial : Bounds limit d)
    (ran : NativeGrow14.fold operands ⟨bytes, d, plan addr upper d.region.capacity⟩ items = some out)
    (q : Nat) (free : mark addr upper ≤ q) : out.bytes q = none := by
  have forward : limit ≤ mark addr upper := by unfold mark; omega
  exact (NativeGrow14.fold_frame ran q
    (Or.inr (initial.1.trans (forward.trans free)))
    (Or.inr (initial.2.trans (forward.trans free)))
    (fun a member => Or.inr ((plan_bounds member).trans free))).trans
    (fence.bytes q (forward.trans free))

end RegexRel.SourceMatch.Trust.NativeGrowSuffix14
