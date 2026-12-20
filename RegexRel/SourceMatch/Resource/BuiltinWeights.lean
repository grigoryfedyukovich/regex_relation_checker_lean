module

public import RegexRel.RustResidualAlgebra

/-! Executable structural weights. The endpoints are charged by their
numeric values to match the existing recursive call certificate. These
counts upper-bound memo insertions through the existing recursive call
proof. A large Unicode endpoint has no bearing on the size of a word. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource

open RustResidualAlgebra (Reg)

def rangeWeight : List Interval → Nat
  | [] => 1
  | r :: rs => 2 + r.lo + r.hi + rangeWeight rs

theorem rangeWeight_exact (rs : List Interval) : rangeWeight rs = sizeOf rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases r
    simp [rangeWeight, ih] <;>
      omega

mutual
  def regWeight : Reg → Nat
    | .null | .eps => 1
    | .atom rs => 1 + rangeWeight rs
    | .star r => 1 + regWeight r
    | .concat rs | .alt rs => 1 + regListWeight rs
  termination_by r => sizeOf r
  decreasing_by all_goals simp_wf

  def regListWeight : List Reg → Nat
    | [] => 1
    | r :: rs => 1 + regWeight r + regListWeight rs
  termination_by rs => sizeOf rs
  decreasing_by all_goals simp_wf <;> omega
end

theorem regWeight_exact (r : Reg) : regWeight r = sizeOf r := by
  induction r using Reg.rec (motive_2 := fun rs => regListWeight rs = sizeOf rs) with
  | null | eps => simp [regWeight]
  | atom rs => simp [regWeight, rangeWeight_exact]
  | star r ih => simp [regWeight, ih]
  | concat rs ih | alt rs ih => simp [regWeight, ih]
  | nil => simp [regListWeight]
  | cons r rs ih tail => simp [regListWeight, ih, tail]

def formWeight : List Reg → Nat
  | [] => 0
  | r :: rs => regWeight r + formWeight rs

theorem formWeight_exact (rs : List Reg) : formWeight rs = (rs.map sizeOf).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [formWeight, regWeight_exact, ih]

end RegexRel.SourceMatch.Resource
