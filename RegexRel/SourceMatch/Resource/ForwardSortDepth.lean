module

public import RegexRel.SourceMatch.Resource.ForwardSortImage

/-! Count active recursive calls with the remaining slice length and fuel.
A continuation in the same quicksort activation changes both state variables
without adding a frame. The last activation can use the sorting network or
heapsort even when it cannot partition again. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.ForwardSortDepth

open ForwardSortFrames

def quickExtra (words : Nat) : Nat := min (quickFuel words) (words - 32)

def pivotExtra (words : Nat) : Nat := words.log2 / 3 - 1

theorem quick_mono {n m : Nat} (h : n ≤ m) : quickExtra n ≤ quickExtra m :=
  min_le_min (Nat.mul_le_mul_left _ (log_mono h)) (Nat.sub_le_sub_right h _)

theorem pivot_mono {n m : Nat} (h : n ≤ m) : pivotExtra n ≤ pivotExtra m :=
  Nat.sub_le_sub_right (Nat.div_le_div_right (log_mono h)) _

theorem pivot_shallow {words : Nat} (short : words < 64) : pivotExtra words = 0 := by
  by_cases zero : words = 0
  · simp [zero, pivotExtra]
  · have small := (Nat.log2_lt zero).2 (show words < 2^6 by exact short)
    unfold pivotExtra
    omega

/-- The true arm of the pivot-half check gives a nonempty right half.
Normal split completion supplies the two output lengths. -/
theorem left_shrinks {length left right pivot : Nat}
    (first : right = length - left) (second : pivot ≤ right) (nonempty : 0 < pivot) :
    left < length := by omega

theorem right_llvm {words mid : Nat} (width : words < 2^61) (valid : mid ≤ words) :
    (BitVec.ofNat 64 words - BitVec.ofNat 64 mid).toNat = words - mid := by
  have lengthBits : (BitVec.ofNat 64 words).toNat = words :=
    Nat.mod_eq_of_lt (by omega)
  have midBits : (BitVec.ofNat 64 mid).toNat = mid :=
    Nat.mod_eq_of_lt (by omega)
  have ordered : BitVec.ofNat 64 mid ≤ BitVec.ofNat 64 words := by
    rw [BitVec.le_def, midBits, lengthBits]
    exact valid
  rw [BitVec.toNat_sub_of_le ordered, lengthBits, midBits]

theorem pivot_llvm {words : Nat} (width : words < 2^61) :
    let sample := BitVec.ofNat 64 words / 8
    sample.toNat = words / 8 ∧ (sample * 8).toNat = 8 * (words / 8) := by
  let sample := BitVec.ofNat 64 words / 8
  have count : sample.toNat = words / 8 := by
    rw [show sample.toNat = (BitVec.ofNat 64 words).toNat / 8 from BitVec.toNat_udiv]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨count, ?_⟩
  change (sample * 8).toNat = _
  rw [BitVec.toNat_mul, count]
  change ((words / 8) * 8) % 2^64 = _
  rw [Nat.mod_eq_of_lt (by omega), Nat.mul_comm]

/-- Budget and length are measured at entry to a loop iteration. The
ordinary branch splits apart the pivot. The equal-prefix branch discards
the selected pivot and its preceding elements before looping. -/
inductive QuickCut : Nat → Nat → Nat → Prop where
  | here (words fuel : Nat) : QuickCut words fuel 1
  | next {words fuel reduced left copies : Nat}
      (wide : 32 < words) (shorter : reduced < words) (remaining : left < fuel)
      (cut : QuickCut reduced left copies) : QuickCut words fuel copies
  | call {words fuel reduced left copies : Nat}
      (wide : 32 < words) (shorter : reduced < words) (remaining : left < fuel)
      (cut : QuickCut reduced left copies) : QuickCut words fuel (1 + copies)

theorem QuickCut.split {words mid fuel copies : Nat} (width : words < 2^61)
    (wide : 32 < words) (valid : mid ≤ words)
    (nonempty : 0 < (BitVec.ofNat 64 words - BitVec.ofNat 64 mid).toNat)
    (canPartition : 0 < fuel) (cut : QuickCut mid (fuel - 1) copies) :
    QuickCut words fuel (1 + copies) := by
  rw [right_llvm width valid] at nonempty
  exact .call wide (by omega) (by omega) cut

theorem QuickCut.within {words fuel copies : Nat} (cut : QuickCut words fuel copies) :
    copies ≤ 1 + min fuel (words - 32) := by
  induction cut with
  | here => omega
  | next wide shorter remaining cut ih => omega
  | call wide shorter remaining cut ih => omega

theorem pivot_within {atChoice sample copies : Nat}
    (called : 64 ≤ sample) (shorter : sample ≤ atChoice)
    (cut : PivotNest (sample / 8) copies) :
    copies ≤ 1 + pivotExtra atChoice := by
  have drop := (divide_log (n := sample) (by omega)).trans (log_mono shorter)
  have count := cut.within
  unfold pivotExtra
  omega

/-- Every repeat uses the state at the beginning of this sort. A pivot
cut additionally records the length at its actual choice site. -/
inductive Active (img : Image) (words : Nat) (name : String) : Nat → Prop where
  | once : Active img words name 1
  | quick {copies : Nat} (which : name = img.quick)
      (cut : QuickCut words (quickFuel words) copies) : Active img words name copies
  | pivot {sample copies : Nat} (which : name = img.pivot) (called : 64 ≤ sample)
      (shorter : sample ≤ words) (cut : PivotNest (sample / 8) copies) :
      Active img words name copies

def repeatLimit (img : Image) (words : Nat) (name : String) : Nat :=
  1 + (if name == img.quick then quickExtra words else 0) +
    (if name == img.pivot then pivotExtra words else 0)

theorem Active.within {img : Image} {words : Nat} {name : String} {copies : Nat}
    (cut : Active img words name copies) : copies ≤ repeatLimit img words name := by
  cases cut with
  | once => unfold repeatLimit; omega
  | quick which cut =>
    unfold repeatLimit
    simp only [which, beq_self_eq_true, ↓reduceIte]
    exact cut.within.trans (Nat.le_add_right ..)
  | pivot which called shorter cut =>
    unfold repeatLimit
    simp only [which, beq_self_eq_true, ↓reduceIte]
    have bound := pivot_within called shorter cut
    omega

def price (c : Cost) (words : Nat) : Nat :=
  c.base + c.quick * quickExtra words + c.pivot * pivotExtra words

theorem price_mono (c : Cost) {n m : Nat} (h : n ≤ m) : price c n ≤ price c m :=
  Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ (quick_mono h)))
    (Nat.mul_le_mul_left _ (pivot_mono h))

theorem price_le (c : Cost) (words : Nat) : price c words ≤ c.eval words :=
  Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ (min_le_left ..)))
    (Nat.mul_le_mul_left _ (Nat.sub_le ..))

private theorem price_plus (a b : Cost) (words : Nat) :
    price (a.plus b) words = price a words + price b words := by
  simp only [Cost.plus, price, Nat.add_mul]
  omega

private theorem price_join (a b : Cost) (words : Nat) :
    price a words ≤ price (a.join b) words ∧ price b words ≤ price (a.join b) words := by
  refine ⟨?_, ?_⟩ <;> unfold price Cost.join
  · exact Nat.add_le_add (Nat.add_le_add (Nat.le_max_left ..)
      (Nat.mul_le_mul_right _ (Nat.le_max_left ..))) (Nat.mul_le_mul_right _ (Nat.le_max_left ..))
  · exact Nat.add_le_add (Nat.add_le_add (Nat.le_max_right ..)
      (Nat.mul_le_mul_right _ (Nat.le_max_right ..))) (Nat.mul_le_mul_right _ (Nat.le_max_right ..))

private theorem price_fold {x : Cost} {xs : List Cost} (h : x ∈ xs) (words : Nat) :
    price x words ≤ price (xs.foldr Cost.join noCost) words := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | tail
    · exact (price_join x _ words).1
    · exact (ih tail).trans (price_join y _ words).2

private theorem mapped {fn : α → Option β} {xs : List α} {ys : List β}
    (parsed : xs.mapM fn = some ys) {x : α} (present : x ∈ xs) :
    ∃ y ∈ ys, fn x = some y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons first rest ih =>
    simp only [List.mapM_cons] at parsed
    obtain ⟨y, head, check⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨tail, later, result⟩ := Option.bind_eq_some_iff.mp check
    cases Option.some.inj result
    rcases List.mem_cons.mp present with rfl | member
    · exact ⟨y, List.mem_cons_self, head⟩
    · obtain ⟨out, inside, h⟩ := ih later member
      exact ⟨out, List.mem_cons_of_mem _ inside, h⟩

private theorem local_paid {img : Image} {word copies : Nat} {name : String} {f : Frame}
    (cut : Active img word name copies) :
    copies * f.bytes ≤ price (img.localCost name f) word := by
  apply (Nat.mul_le_mul_right f.bytes cut.within).trans
  unfold repeatLimit Image.localCost price
  split <;> split <;> simp_all [Nat.mul_add, Nat.mul_comm]

/-- The simultaneous normal direct-call cut, using the operational
recursion counts. Other functions are covered by the same decoded edges. -/
inductive Stack (img : Image) (words : Nat) : String → Nat → Prop where
  | here {name f copies} (known : img.functions name = some f)
      (cut : Active img words name copies) : Stack img words name (copies * f.bytes)
  | call {name f copies child used} (known : img.functions name = some f)
      (cut : Active img words name copies) (edge : child ∈ Image.withoutSelf name f)
      (nested : Stack img words child used) : Stack img words name (copies * f.bytes + used)

theorem cost_sound {img : Image} {fuel : Nat} {name : String} {c : Cost}
    (parsed : img.cost fuel name = some c) {words used : Nat} (cut : Stack img words name used) :
    used ≤ price c words := by
  induction fuel generalizing name c used with
  | zero => simp [Image.cost] at parsed
  | succ fuel ih =>
    obtain ⟨frame, known, next⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨costs, decodedChildren, eq⟩ := Option.bind_eq_some_iff.mp next
    cases Option.some.inj eq
    cases cut with
    | here found active =>
      cases Option.some.inj (known.symm.trans found)
      exact (local_paid active).trans (by rw [price_plus]; exact Nat.le_add_right ..)
    | call found active edge nested =>
      cases Option.some.inj (known.symm.trans found)
      obtain ⟨child, present, charged⟩ := mapped decodedChildren edge
      rw [price_plus]
      exact Nat.add_le_add (local_paid active) ((ih charged nested).trans (price_fold present words))

open ForwardSortImage (Plan)

def sortBytes (plan : Plan) (words : Nat) : Nat :=
  plan.entryBytes + if words < 2 then 0 else
    if words ≤ 20 then price plan.insertion words else price plan.large words

def ceilingBytes (plan : Plan) (ceiling : Nat) : Nat :=
  plan.entryBytes + if ceiling < 2 then 0 else
    if ceiling ≤ 20 then price plan.insertion ceiling
    else max (price plan.insertion 20) (price plan.large ceiling)

theorem ceiling {plan : Plan} {n bound : Nat} (h : n ≤ bound) :
    sortBytes plan n ≤ ceilingBytes plan bound := by
  unfold sortBytes ceilingBytes
  apply Nat.add_le_add_left
  split
  · exact Nat.zero_le _
  next nonempty =>
    rw [ite_eq_right (by omega : ¬ bound < 2)]
    split
    next small =>
      split
      · exact price_mono _ h
      · exact (price_mono _ small).trans (Nat.le_max_left ..)
    next large =>
      rw [ite_eq_right (by omega : ¬ bound ≤ 20)]
      exact (price_mono _ h).trans (Nat.le_max_right ..)

theorem ceiling_le (plan : Plan) (n : Nat) : ceilingBytes plan n ≤ plan.ceilingBytes n := by
  unfold ceilingBytes Plan.ceilingBytes
  split
  · rfl
  · split
    · exact Nat.add_le_add_left (price_le ..) _
    · exact Nat.add_le_add_left (max_le_max (price_le ..) (price_le ..)) _

inductive SliceCut (img : Image) (words : Nat) : Nat → Prop where
  | here {frame} (known : img.functions img.entry = some frame) : SliceCut img words frame.bytes
  | insertion {frame used} (known : img.functions img.entry = some frame) (lo : 2 ≤ words)
      (hi : words ≤ 20) (cut : Stack img words img.insertion used) :
      SliceCut img words (frame.bytes + used)
  | large {frame used} (known : img.functions img.entry = some frame) (wide : 20 < words)
      (cut : Stack img words img.large used) : SliceCut img words (frame.bytes + used)

theorem sort_bound {img : Image} {p : Plan} (paid : ForwardSortImage.getPlan img = some p)
    {words used : Nat} (cut : SliceCut img words used) : used ≤ sortBytes p words := by
  obtain ⟨entry, known, next⟩ := Option.bind_eq_some_iff.mp paid
  obtain ⟨small, parsedSmall, next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨large, parsedLarge, next⟩ := Option.bind_eq_some_iff.mp next
  cases Option.some.inj next
  cases cut with
  | here found =>
    cases Option.some.inj (known.symm.trans found)
    exact Nat.le_add_right ..
  | insertion found lo hi nested =>
    cases Option.some.inj (known.symm.trans found)
    simpa only [sortBytes, ite_eq_right (Nat.not_lt.mpr lo), ite_eq_left hi] using
      Nat.add_le_add_left (cost_sound parsedSmall nested) entry.bytes
  | large found wide nested =>
    cases Option.some.inj (known.symm.trans found)
    simpa only [sortBytes, ite_eq_right (by omega : ¬ words < 2), ite_eq_right (Nat.not_le.mpr wide)] using
      Nat.add_le_add_left (cost_sound parsedLarge nested) entry.bytes

end RegexRel.SourceMatch.Resource.ForwardSortDepth
