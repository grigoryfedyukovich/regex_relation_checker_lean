module

public import RegexRel.SourceMatch.Trust.NativeDotPlan14

/-! Exact growth charge for the false arm of dot. The suffix address
bound is deliberately conservative. In either alphabet the actual bank
has one allocation of four intervals, and the first push consumes it. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeDotPrice14
open NativeDotGrowth14 (Prepared)
open NativeDotPlan14 (Admitted upper)
open NativePaidGrowth14 (charge allocationBytes step fold)
open NativeSuffix14 (data)
open NativeDomain14 (Slot)
open MirNormalization14 (WordInterval)

variable {before : NativeDomainOwners14.State} {kept : List NativeLoan14.Place}
  {mode : Alphabet} {index : Nat} {p : Prepared}

theorem bank (h : Admitted before kept mode index p) :
    p.growth.plan = [⟨data index,4⟩] := by
  rw [h.bank,NativeGrowSuffix14.plan]
  have bounds : 0 < upper mode ∧ upper mode ≤ 4 := by cases mode <;> decide
  rw [NativeGrowthPlan14.reservations,ite_eq_left bounds.1]
  change _ :: NativeGrowthPlan14.reservations (upper mode) _ 4 = _
  rw [NativeGrowthPlan14.reservations,ite_eq_right (Nat.not_lt.mpr bounds.2)]
  rfl

theorem nonempty (h : Admitted before kept mode index p) : p.emitted ≠ [] := by
  intro nil
  have values := NativeSubtract14.subtractWords_project p.leftWords p.rightWords
  rw [h.ready.leftValue,h.ready.rightValue] at values
  rw [Prepared.emitted] at nil
  rw [nil,List.map_nil] at values
  revert values
  cases mode <;> decide

theorem free_tail {ops : List Slot} {s t : NativeGrow14.State} {xs : List WordInterval}
    (native : NativeGrow14.fold ops s xs = some t) (empty : s.plan = []) (funds : Nat) :
    fold ops s funds xs = ⟨t,funds,xs.length,none⟩ := by
  induction xs generalizing s with
  | nil =>
    change some s = some t at native
    cases native
    rfl
  | cons x xs ih =>
    obtain ⟨next,pushed,tail⟩ := Option.bind_eq_some_iff.mp native
    obtain ⟨used,plan,cost⟩ := NativePaidGrowth14.charge_plan pushed
    rw [empty,eq_comm,List.append_eq_nil_iff] at plan
    have paid : step ops s funds x = .ok (next,funds) := by
      apply NativePaidGrowth14.step_ok_iff.mpr
      simp [pushed,cost,plan.1]
    simp [fold,paid,ih tail plan.2]

theorem first (h : Admitted before kept mode index p) :
    ∃ x xs mid out, p.emitted = x::xs ∧
      NativeGrow14.push p.operands p.growth x = some mid ∧ charge p.growth mid = 32 ∧
      mid.plan = [] ∧ NativeGrow14.fold p.operands mid xs = some out := by
  obtain ⟨out,native⟩ := NativeGrow14.fold_attempt h.ready.empty h.fits
  cases w : p.emitted with
  | nil => exact (nonempty h w).elim
  | cons x xs =>
    rw [w] at native
    obtain ⟨mid,pushed,tail⟩ := Option.bind_eq_some_iff.mp native
    have cost : charge p.growth mid = 32 :=
      NativePaidGrowth14.charge_grow h.ready.empty h.capacity.symm (bank h) pushed
    obtain ⟨used,plan,price⟩ := NativePaidGrowth14.charge_plan pushed
    rw [bank h] at plan
    refine ⟨x,xs,mid,out,rfl,pushed,cost,?_,tail⟩
    cases used with
    | nil => simp [cost] at price
    | cons a rest =>
      have eq := (List.cons.inj plan).2.symm
      exact (List.append_eq_nil_iff.mp eq).2

theorem short (h : Admitted before kept mode index p) {amount : Nat} (low : amount < 32) :
    p.pay amount = ⟨p.growth,amount,0,some (.denied 32)⟩ := by
  obtain ⟨x,xs,mid,_,eq,pushed,cost,_⟩ := first h
  have refused := NativePaidGrowth14.step_denied_iff.mpr ⟨mid,pushed,cost,low⟩
  simp [Prepared.pay,eq,fold,refused]

theorem paid (h : Admitted before kept mode index p) {amount : Nat} (enough : 32 ≤ amount) :
    ∃ out, NativeGrow14.fold p.operands p.growth p.emitted = some out ∧
      p.pay amount = ⟨out,amount-32,p.emitted.length,none⟩ := by
  obtain ⟨x,xs,mid,out,eq,pushed,cost,noMore,tail⟩ := first h
  have accepted : step p.operands p.growth amount x = .ok (mid,amount-32) := by
    apply NativePaidGrowth14.step_ok_iff.mpr
    simp [pushed,cost,enough]
  exact ⟨out,by rw [eq]; exact Option.bind_eq_some_iff.mpr ⟨mid,pushed,tail⟩,
    by simp [Prepared.pay,eq,fold,accepted,free_tail tail noMore]⟩

theorem threshold (h : Admitted before kept mode index p) (amount : Nat) :
    (p.pay amount).stop = none ↔ 32 ≤ amount := by
  by_cases enough : 32 ≤ amount
  · obtain ⟨_,_,eq⟩ := paid h enough
    simp [eq,enough]
  · simp [short h (Nat.lt_of_not_ge enough),enough]

end RegexRel.SourceMatch.Trust.NativeDotPrice14
