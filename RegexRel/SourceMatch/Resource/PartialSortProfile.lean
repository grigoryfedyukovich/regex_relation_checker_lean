module

public import RegexRel.SourceMatch.Resource.PartialMissBudget

/-! The maximum comparator depth over all ordered survivor pairs is the
maximum structural height of an individual survivor. An equal pair
reaches its deepest Reg frame. This removes the quadratic pair scan
from the input preflight without changing its sort quote. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.PartialSortProfile

open RustResidualAlgebra (Reg)
open ResidualBudget (regFrames zipFrames)
open MatchRelD3MirOrder (capturedOrder captured_order_exact)
open DerivativePathBudget (peak peak_member peak_bound)

mutual
  def height : Reg → Nat
    | .concat children | .alt children => 1 + childrenHeight children
    | .star child => 1 + height child
    | _ => 1
  termination_by key => sizeOf key

  def childrenHeight : List Reg → Nat
    | [] => 0
    | key :: tail => max (height key) (childrenHeight tail)
  termination_by keys => sizeOf keys
end

mutual
  theorem frames_le_height (left right : Reg) : regFrames left right ≤ height left := by
    cases left <;> cases right <;> simp only [regFrames,height]
    all_goals try omega
    case concat.concat left right =>
      split
      · exact Nat.add_le_add_left (zip_le_height left right) 1
      · omega
    case alt.alt left right =>
      split
      · exact Nat.add_le_add_left (zip_le_height left right) 1
      · omega
    case star.star left right =>
      exact Nat.add_le_add_left (frames_le_height left right) 1
  termination_by sizeOf left

  theorem zip_le_height (left right : List Reg) : zipFrames left right ≤ childrenHeight left := by
    cases left with
    | nil => cases right <;> simp [zipFrames,childrenHeight]
    | cons a as =>
      cases right with
      | nil => simp [zipFrames]
      | cons b bs =>
        rw [zipFrames,childrenHeight]
        split
        · exact max_le_max (frames_le_height a b) (zip_le_height as bs)
        · exact (frames_le_height a b).trans (le_max_left _ _)
  termination_by sizeOf left
end

mutual
  theorem self_frames (key : Reg) : regFrames key key = height key := by
    cases key <;> simp only [regFrames,height,ite_true]
    case concat keys => rw [self_zip]
    case alt keys => rw [self_zip]
    case star child => rw [self_frames]
  termination_by sizeOf key

  theorem self_zip (keys : List Reg) : zipFrames keys keys = childrenHeight keys := by
    cases keys with
    | nil => simp [zipFrames,childrenHeight]
    | cons key tail =>
      have equal := (captured_order_exact key key).2.mpr rfl
      simp only [zipFrames,childrenHeight,equal,ite_true,self_frames key,self_zip tail]
  termination_by sizeOf keys
end

theorem depth_eq (owners : List Reg) : PartialMissBudget.depth owners = peak owners height := by
  apply Nat.le_antisymm
  · apply peak_bound
    intro a member
    apply peak_bound
    intro b _
    exact (frames_le_height a b).trans (peak_member member)
  · apply peak_bound
    intro a member
    rw [← self_frames]
    exact (peak_member (price := regFrames a) member).trans
      (peak_member (price := fun b => peak owners (regFrames b)) member)

theorem peak_perm {left right : List α} (perm : left.Perm right) (price : α → Nat) :
    peak left price = peak right price :=
  Nat.le_antisymm
    (peak_bound (fun _ mem => peak_member (perm.mem_iff.mp mem)))
    (peak_bound (fun _ mem => peak_member (perm.mem_iff.mpr mem)))

end RegexRel.SourceMatch.Resource.PartialSortProfile
