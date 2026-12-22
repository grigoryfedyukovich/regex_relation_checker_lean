module

public import RegexRel.SourceMatch.Resource.DerivativeOperands

/-! Prices individual constructor cuts and suspended calls. The survey
uses the ideal input scan, which covers the actual worker's shorter
scan. Cache hits can skip costs in this survey. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.DerivativePathBudget

open RustResidualAlgebra (Reg)
open RustResidualMatch (brzozowski)
open RustPublicParsedMatch (sourceWord)
open MatchRelE2 (attempted idealKeys)
open Deep (words payload)
open DerivativeOperands (Call Path Sites Rates controlBytes localBytes localCeiling callSchedule
  call_schedule_iff call_member call_charge concatWindows concatBatches)
open ResidualLayout (inputBytes)
open ResidualIterator.DerivativeAlt (flatCuts batch Allowed)
open ResidualWorkspace (altWindows FrameBelow)

def peak (xs : List α) (price : α → Nat) : Nat :=
  (xs.map price).foldr max 0

theorem peak_member {xs : List α} {x : α} {price : α → Nat} (h : x ∈ xs) :
    price x ≤ peak xs price := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | tail
    · exact le_max_left _ _
    · exact (ih tail).trans (le_max_right _ _)

theorem peak_bound {xs : List α} {price : α → Nat} {limit : Nat}
    (each : ∀ x ∈ xs, price x ≤ limit) : peak xs price ≤ limit := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons y ys ih =>
    exact max_le (each y List.mem_cons_self) (ih fun x h => each x (List.mem_cons_of_mem _ h))

def altCuts (parts : List Reg) : List ResidualIterator.DerivativeAlt.Cut :=
  (flatCuts 0 0 (parts.map batch)).map (fun (a,b) => .flatten a b) ++
    [.dedup,.collect,.sort,.result]

theorem alt_cuts_iff {parts : List Reg} {cut : ResidualIterator.DerivativeAlt.Cut} :
    cut ∈ altCuts parts ↔ Allowed parts cut := by
  cases cut with
  | flatten a b => simp [altCuts,Allowed,List.mem_map,Prod.exists]
  | dedup | collect | sort | result => simp [altCuts,Allowed]

def cuts (c : Scalar) (key : Reg) : List DerivativeOperands.Cut :=
  (concatWindows c key).flatMap (fun parts =>
    .concatEntry parts :: (flatCuts 0 0 (concatBatches parts)).map
      (fun (a,b) => .concatFlatten parts a b)) ++
  (altWindows c key).flatMap (fun parts =>
    .altEntry parts :: (altCuts parts).map (.altWork parts))

theorem cut_iff {c : Scalar} {key : Reg} {cut : DerivativeOperands.Cut} :
    cut ∈ cuts c key ↔ Sites c key cut := by
  cases cut <;> simp [cuts,Sites,List.mem_flatMap,List.mem_map,Prod.exists,alt_cuts_iff]

def frameHeap (c : Scalar) (key : Reg) : Nat := peak (cuts c key) localBytes

def adapter (r : Rates) (mapped : Bool) : Nat :=
  if mapped then r.mapperFrames else 0

def callHeap (c : Scalar) : Nat → Reg → Nat
  | 0, _ => 0
  | fuel+1, key =>
    max (frameHeap c key) (peak (callSchedule key) fun (child,slots,_) =>
      inputBytes slots + callHeap c fuel child)

def callStack (r : Rates) : Nat → Reg → Nat
  | 0, _ => 0
  | fuel+1, key =>
    r.resolverFrame + peak (callSchedule key) (fun (child,_,mapped) =>
      adapter r mapped + callStack r fuel child)

theorem path_charge (r : Rates) (c : Scalar) {root current : Reg} {slots depth adapters fuel : Nat}
    (path : Path root current slots depth adapters) (room : words root ≤ fuel) :
    inputBytes slots + callHeap c (fuel+1-depth) current ≤ callHeap c fuel root ∧
    controlBytes r (depth-1) adapters + callStack r (fuel+1-depth) current ≤ callStack r fuel root := by
  induction path with
  | first =>
    simp [inputBytes,controlBytes]
  | @next parent child slots depth adapters cap mapped prior call ih =>
    have dims := DerivativeOperands.path_charge prior
    have pos := ResidentScratch.positive parent
    have count : depth ≤ fuel := by omega
    have father : fuel+1-depth = (fuel+1-(depth+1))+1 := by omega
    have member : (child,cap,mapped) ∈ callSchedule parent := call_schedule_iff.mpr call
    have heap : inputBytes cap + callHeap c (fuel+1-(depth+1)) child ≤
        callHeap c (fuel+1-depth) parent := by
      rw [father,callHeap]
      exact (peak_member (price := fun (child,slots,_) =>
        inputBytes slots + callHeap c (fuel+1-(depth+1)) child) member).trans (le_max_right _ _)
    have stack : r.resolverFrame + (adapter r mapped + callStack r (fuel+1-(depth+1)) child) ≤
        callStack r (fuel+1-depth) parent := by
      rw [father,callStack]
      apply Nat.add_le_add_left
      exact peak_member (price := fun (child,_,mapped) =>
        adapter r mapped + callStack r (fuel+1-(depth+1)) child) member
    obtain ⟨heapBound,stackBound⟩ := ih
    have positive : 1 ≤ depth := by omega
    refine ⟨?_,?_⟩
    · simp only [inputBytes,Nat.mul_add] at heap heapBound ⊢
      omega
    · cases mapped <;> simp only [adapter,controlBytes,Bool.false_eq_true,ite_false,ite_true,
          Nat.add_zero,Nat.mul_add,Nat.mul_one] at stack stackBound ⊢
      all_goals
        have d : depth+1-1 = (depth-1)+1 := by omega
        rw [d,Nat.mul_add,Nat.mul_one]
        omega

theorem path_covered (r : Rates) (c : Scalar) {root current : Reg} {slots depth adapters : Nat}
    (path : Path root current slots depth adapters) :
    inputBytes slots ≤ callHeap c (words root) root ∧
    (∀ cut, Sites c current cut → inputBytes slots + localBytes cut ≤ callHeap c (words root) root) ∧
    controlBytes r depth adapters ≤ callStack r (words root) root := by
  obtain ⟨heap,stack⟩ := path_charge r c path (Nat.le_refl _)
  have dims := DerivativeOperands.path_charge path
  have pos := ResidentScratch.positive current
  have fuel : words root+1-depth = (words root-depth)+1 := by omega
  rw [fuel,callHeap] at heap
  rw [fuel,callStack] at stack
  refine ⟨by omega,?_,?_⟩
  · intro cut site
    have cost : localBytes cut ≤ frameHeap c current := peak_member (cut_iff.mpr site)
    exact (Nat.add_le_add_left (cost.trans (le_max_left _ _)) _).trans heap
  · have d : depth = (depth-1)+1 := by omega
    unfold controlBytes at stack ⊢
    conv_lhs => rw [d,Nat.mul_add,Nat.mul_one]
    omega

theorem callHeap_bound (c : Scalar) {budget fuel : Nat} {key : Reg} (normal : key.Normal)
    (fits : words key ≤ budget) :
    callHeap c fuel key ≤ inputBytes (2*words key) +
      localCeiling (5*budget*budget) := by
  induction fuel generalizing key with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    rw [callHeap]
    refine max_le ?_ (peak_bound ?_)
    · apply (peak_bound fun cut member => DerivativeOperands.local_paid
        (fun parts h => ((ResidentScratch.derivation_width c key normal).2 parts h).trans
          (Nat.mul_le_mul (Nat.mul_le_mul_left 5 fits) fits)) (cut_iff.mp member)).trans
      exact Nat.le_add_left _ _
    · intro action member
      obtain ⟨child,slots,mapped⟩ := action
      have call := call_schedule_iff.mp member
      obtain ⟨smaller,paid⟩ := call_charge call
      have valid := (MatchRelD2MirDerivative.normal_call_smaller normal (call_member call)).1
      have childPaid := ih valid (smaller.le.trans fits)
      simp only [inputBytes] at childPaid ⊢
      have rem : slots + 2 * words child ≤ 2 * words key := by omega
      have product := Nat.mul_le_mul_left MatchRelD1MirResidualLayouts.regStride rem
      simp only [Nat.mul_add] at product
      omega


theorem callStack_bound (r : Rates) (fuel : Nat) (key : Reg) :
    callStack r fuel key ≤ r.resolverFrame * words key +
      r.mapperFrames * (words key - 1) := by
  induction fuel generalizing key with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    rw [callStack]
    have pos := ResidentScratch.positive key
    have debit : words key = (words key - 1)+1 := by omega
    conv_rhs => rw [debit,Nat.mul_add,Nat.mul_one]
    simp only [Nat.add_sub_cancel]
    rw [Nat.add_right_comm _ r.resolverFrame, Nat.add_comm _ r.resolverFrame]
    apply Nat.add_le_add_left
    apply peak_bound
    intro action member
    obtain ⟨child,slots,mapped⟩ := action
    have smaller := (call_charge (call_schedule_iff.mp member)).1
    have alive := ResidentScratch.positive child
    have rounds := Nat.mul_le_mul_left r.resolverFrame (show words child ≤ words key - 1 by omega)
    have adapters := Nat.mul_le_mul_left r.mapperFrames
      (show (words child - 1) + 1 ≤ words key - 1 by omega)
    rw [Nat.mul_add,Nat.mul_one] at adapters
    have childRoom := ih child
    cases mapped <;> simp only [adapter,ite_false,ite_true,Bool.false_eq_true] <;> omega

def dedup [DecidableEq α] (xs : List α) := @List.eraseDups α ⟨fun x y => decide (x = y)⟩ xs

private theorem mem_dedup [DecidableEq α] {xs : List α} {x : α} :
    x ∈ dedup xs ↔ x ∈ xs := by
  exact List.mem_eraseDups

def heapBytes (start : Reg) (input : String) : Nat :=
  let word := sourceWord input
  let keys := dedup (idealKeys brzozowski start word)
  peak (dedup (attempted brzozowski start word)) fun c =>
    peak keys fun key => callHeap c (words key) key

def stackBytes (r : Rates) (start : Reg) (input : String) : Nat :=
  let word := sourceWord input
  if (attempted brzozowski start word).isEmpty then 0
  else peak (dedup (idealKeys brzozowski start word)) (fun key => callStack r (words key) key) +
    r.constructorFrames + r.iteratorFrames

theorem input_covered (r : Rates) {start key current : Reg} {input : String} {c : Scalar}
    {slots depth adapters : Nat} (reached : key ∈ idealKeys brzozowski start (sourceWord input))
    (used : c ∈ attempted brzozowski start (sourceWord input))
    (path : Path key current slots depth adapters) :
    inputBytes slots ≤ heapBytes start input ∧
    (∀ cut, Sites c current cut → inputBytes slots + localBytes cut ≤ heapBytes start input) ∧
    controlBytes r depth adapters + r.constructorFrames + r.iteratorFrames ≤ stackBytes r start input := by
  have keyPresent := mem_dedup.mpr reached
  have scalarPresent := mem_dedup.mpr used
  have inner := peak_member (price := fun key => callHeap c (words key) key) keyPresent
  have outer := peak_member
    (price := fun c => peak (dedup (idealKeys brzozowski start (sourceWord input)))
      fun key => callHeap c (words key) key) scalarPresent
  obtain ⟨allocated,localCost,stack⟩ := path_covered r c path
  have heap := inner.trans outer
  refine ⟨allocated.trans heap,fun cut site => (localCost cut site).trans heap,?_⟩
  have nonempty : (attempted brzozowski start (sourceWord input)).isEmpty = false := by
    cases eq : attempted brzozowski start (sourceWord input) with
    | nil => simp [eq] at used
    | cons => rfl
  simp only [stackBytes,nonempty,Bool.false_eq_true,ite_false]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (stack.trans (peak_member (price := fun k => callStack r (words k) k) keyPresent)) _) _

private theorem prefixes_normal {start key : Reg} {word : List Scalar} (normal : start.Normal)
    (mem : key ∈ RustResidualMatch.prefixes brzozowski start word) : key.Normal := by
  induction word generalizing start with
  | nil =>
    simp only [RustResidualMatch.prefixes,List.mem_singleton] at mem
    exact mem ▸ normal
  | cons c cs ih =>
    simp only [RustResidualMatch.prefixes,List.mem_cons] at mem
    rcases mem with rfl | next
    · exact normal
    · exact ih (RustResidualFrontier.derive_normal (fun xs => Reg.label xs c) start normal) next

theorem ideal_normal {start key : Reg} {word : List Scalar} (normal : start.Normal)
    (mem : key ∈ idealKeys brzozowski start word) : key.Normal :=
  prefixes_normal normal mem

theorem heap_le_prior (start : Reg) (input : String) (cap : Nat) (normal : start.Normal) :
    heapBytes start input ≤ DerivativeOperands.heapBytes (ResidentScratch.derivative start input cap).key
      (ResidualWorkspace.derivativeWidth (ResidentScratch.derivative start input cap)) := by
  apply peak_bound
  intro c _
  apply peak_bound
  intro key mem
  have reached := mem_dedup.mp mem
  have small := ideal_key_bound brzozowski words start (sourceWord input) reached
  exact (callHeap_bound c (ideal_normal normal reached) small).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 small)) _)

theorem stack_le_prior (r : Rates) (start : Reg) (input : String) (cap : Nat) :
    stackBytes r start input ≤ DerivativeOperands.stackBytes r
      (ResidentScratch.derivative start input cap).key := by
  simp only [stackBytes]
  split
  · exact Nat.zero_le _
  · apply Nat.add_le_add_right
    apply Nat.add_le_add_right
    apply peak_bound
    intro key mem
    have small := ideal_key_bound brzozowski words start (sourceWord input) (mem_dedup.mp mem)
    exact (callStack_bound r _ _).trans (Nat.add_le_add (Nat.mul_le_mul_left _ small)
      (Nat.mul_le_mul_left _ ((Nat.sub_le ..).trans small)))

end RegexRel.SourceMatch.Resource.DerivativePathBudget
