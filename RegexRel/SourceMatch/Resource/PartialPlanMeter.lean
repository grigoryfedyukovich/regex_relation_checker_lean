module

public import RegexRel.SourceMatch.Resource.PartialWork
public import RegexRel.SourceMatch.Resource.BuiltinPayload

/-! A grouped plan uses the same topological compiler while charging before
each fresh record. Stored memo plans can therefore contribute allocations
again even when no term computation is needed. -/

public section
namespace RegexRel.SourceMatch.Resource.PartialPlanMeter

open RustAntimirovSearch (Plan Cursor Build BuildGroup finish stable_refl stable_trans
  compile compileMany)
open PartialWork (Meter HasCost charge)

mutual
  def build (attempt : Nat) (p : Plan) (before : Cursor) : Meter (Build before) :=
    match p with
    | .empty => do
      charge attempt .planRecord
      return finish before .empty
    | .leaf r => do
      charge attempt .planRecord
      return finish before (.leaf r.val r.property)
    | .union a b => do
      let left ← build attempt a before
      let right ← build attempt b left.after
      charge attempt .planRecord
      let out := finish right.after (.union (Fin.castLE right.grew left.root) right.root)
      return out.transfer (stable_trans left.frozen right.frozen left.grew) (left.grew.trans right.grew)
    | .many ps => do
      let group ← buildMany attempt ps before
      charge attempt .planRecord
      let out := finish group.after (.many group.roots)
      return out.transfer group.frozen group.grew
    | .thenAll p tail => do
      let child ← build attempt p before
      charge attempt .planRecord
      let out := finish child.after (.thenAll child.root tail.val tail.property)
      return out.transfer child.frozen child.grew
  termination_by sizeOf p
  decreasing_by
    all_goals simp_wf
    all_goals omega

  private def buildMany (attempt : Nat) (ps : List Plan) (before : Cursor) : Meter (BuildGroup before) :=
    match ps with
    | [] => pure ⟨before,[],le_rfl,stable_refl _⟩
    | p :: rest => do
      let head ← build attempt p before
      let tail ← buildMany attempt rest head.after
      return ⟨tail.after,Fin.castLE tail.grew head.root :: tail.roots,head.grew.trans tail.grew,
        stable_trans head.frozen tail.frozen head.grew⟩
  termination_by sizeOf ps
  decreasing_by
    all_goals simp_wf
    omega
end

private theorem record_cost (attempt : Nat) (value : α) :
    HasCost (do charge attempt .planRecord; pure value) value 1 :=
  (HasCost.charge attempt .planRecord).bind (right := fun _ => pure value) (HasCost.pure value)

theorem build_cost (attempt : Nat) (plan : Plan) (before : Cursor) :
    HasCost (build attempt plan before) (compile plan before) (planRecords plan) := by
  revert before
  induction plan using Plan.rec
    (motive_2 := fun ps => ∀ before, HasCost (buildMany attempt ps before)
      (compileMany ps before) (planListRecords ps)) with
  | empty =>
    intro before
    rw [build,compile,planRecords]
    exact record_cost attempt _
  | leaf reg =>
    intro before
    rw [build,compile,planRecords]
    exact record_cost attempt _
  | union a b left right =>
    intro before
    rw [build,compile,planRecords, Nat.add_assoc]
    apply HasCost.bind (left before)
    apply HasCost.bind (right _)
    exact record_cost attempt _
  | many ps children =>
    intro before
    rw [build,compile,planRecords]
    apply HasCost.bind (children before)
    exact record_cost attempt _
  | thenAll p tail child =>
    intro before
    rw [build,compile,planRecords]
    apply HasCost.bind (child before)
    exact record_cost attempt _
  | nil =>
    rw [buildMany,compileMany,planListRecords]
    exact HasCost.pure _
  | cons p ps head tail =>
    rename_i before
    rw [buildMany,compileMany,planListRecords, ← Nat.add_zero (planListRecords ps)]
    exact (head before).bind ((tail _).bind (HasCost.pure _))

end RegexRel.SourceMatch.Resource.PartialPlanMeter
