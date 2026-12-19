module

public import RegexRel.MatchRelD2MirDerivativeRecursiveMemo

@[expose] public section
namespace RegexRel.MatchRelD1MirCallKeyBudget

open RustResidualAlgebra (Reg)
open RustResidualFrontier (nullable)
open MatchRelD2MirDerivative (callKeys)
open RustDerivativeCarrier (Clean pack mkConcat_clean)

noncomputable def measure (keys : List Reg) : Nat := (keys.map sizeOf).sum

theorem measure_cons (head : Reg) (rest : List Reg) :
    measure (head :: rest) = sizeOf head + measure rest := rfl

theorem measure_le_list_size (keys : List Reg) : measure keys ≤ sizeOf keys := by
  induction keys with
  | nil => decide
  | cons head rest ih =>
    rw [measure_cons]
    simp
    omega

theorem normalized_suffix_le_list_size (rest : List Reg) (clean : Clean rest) :
    sizeOf (Reg.mkConcat rest) ≤ 1 + sizeOf rest := by
  rw [mkConcat_clean rest clean]
  cases rest with
  | nil => decide
  | cons head tail =>
    cases tail with
    | nil => simp [pack]; omega
    | cons next tail => simp [pack]

/-- The recursive frame's child measures fit additively inside the
parent, including the normalized suffix created by a nullable head. -/
theorem additive_call_measure (key : Reg) (normal : key.Normal) :
    1 + measure (callKeys key) ≤ sizeOf key := by
  cases key with
  | null | eps => decide
  | atom ranges => simp [callKeys,measure]
  | star body => simp [callKeys,measure]
  | alt parts =>
    have size := measure_le_list_size parts
    simpa only [callKeys,Reg.alt.sizeOf_spec,Nat.add_le_add_iff_left] using size
  | concat parts =>
    cases parts with
    | nil => simp [callKeys,measure]
    | cons head rest =>
      by_cases callsSuffix : nullable head = true
      · have clean : Clean rest := by
          cases normal with
          | concat _ good item => exact fun sub present =>
              ⟨good sub (List.mem_cons_of_mem _ present),item sub (List.mem_cons_of_mem _ present)⟩
        have suffix := normalized_suffix_le_list_size rest clean
        simp only [callKeys,callsSuffix,ite_true,measure,List.map_cons,List.map_nil,List.sum_cons,
          List.sum_nil,Reg.concat.sizeOf_spec,List.cons.sizeOf_spec]
        omega
      · simp only [callKeys,ite_eq_right callsSuffix,measure,List.map_cons,List.map_nil,List.sum_cons,
          List.sum_nil,Reg.concat.sizeOf_spec,List.cons.sizeOf_spec]
        omega

end RegexRel.MatchRelD1MirCallKeyBudget
