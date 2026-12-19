module

public import RegexRel.MatchRelD2MirDerivativeRecursion

@[expose] public section
namespace RegexRel.MatchRelD2MirDerivative

open RustResidualAlgebra (Reg)
open RustResidualMatch (brzozowski)
open MatchRelD2Steps (Memo MemoKey compute)
open MatchRelD2MemoWalk (PrivateMemo brzozowskiMemo)
open MatchRelD2MirDerivativeCaptured (captured)

/-- Executable interpretation of the constructor size used in the
    termination proof. The auto-generated nested size instance is not
    executable in importing Lean modules. -/
def rangeListSize : List Interval → Nat
  | [] => 1
  | range :: rest => 1 + (1 + range.lo + range.hi) + rangeListSize rest

theorem rangeListSize_exact (ranges : List Interval) : rangeListSize ranges = sizeOf ranges := by
  induction ranges with
  | nil => rfl
  | cons range rest ih => cases range; simp [rangeListSize, ih]

mutual
  def residualSize : Reg → Nat
    | .null | .eps => 1
    | .atom ranges => 1 + rangeListSize ranges
    | .concat parts | .alt parts => 1 + residualListSize parts
    | .star body => 1 + residualSize body
  termination_by key => sizeOf key
  decreasing_by all_goals simp_wf

  def residualListSize : List Reg → Nat
    | [] => 1
    | head :: rest => 1 + residualSize head + residualListSize rest
  termination_by keys => sizeOf keys
  decreasing_by
    all_goals simp_wf
    omega
end

theorem residualSize_exact (key : Reg) : residualSize key = sizeOf key := by
  induction key using Reg.rec
      (motive_2 := fun keys => residualListSize keys = sizeOf keys) with
  | null | eps => simp [residualSize]
  | atom ranges => simp [residualSize, rangeListSize_exact]
  | concat parts ih | alt parts ih => simp [residualSize, ih]
  | star body ih => simp [residualSize, ih]
  | nil => simp [residualListSize]
  | cons head rest ihHead ihRest => simp [residualListSize, ihHead, ihRest]

structure KeyResolver (hash : MemoKey → UInt64) (key : Reg) where
  resolve : Memo → Scalar → Reg × Memo
  exact : ∀ memo scalar, RustResidualCache.Valid hash compute memo →
    (resolve memo scalar).1 = brzozowski.step key scalar ∧
      RustResidualCache.Valid hash compute (resolve memo scalar).2

def belowCalls (hash : MemoKey → UInt64) (key : Reg)
    (recur : ∀ child : Reg, sizeOf child < sizeOf key → KeyResolver hash child) :
    PrivateMemo brzozowski Memo where
  Valid := RustResidualCache.Valid hash compute
  resolve := fun memo child scalar =>
    if smaller : residualSize child < residualSize key then
      (recur child (by simpa only [residualSize_exact] using smaller)).resolve memo scalar
    else (brzozowskiMemo hash).resolve memo child scalar
  exact := by
    intro memo child scalar valid
    split
    next smaller => exact (recur child (by simpa only [residualSize_exact] using smaller)).exact memo scalar valid
    next _ => exact (brzozowskiMemo hash).exact memo child scalar valid

/-- Recursive calls follow the captured frame all the way through a
    normalized residual. The proof of structural decrease is erased from
    execution. The guards totalize the all-keys memo interface. -/
def resolver (hash : MemoKey → UInt64) (key : Reg) : KeyResolver hash key :=
  if checked : normalCheck key = true then
    let inner := belowCalls hash key (fun child _ => resolver hash child)
    { resolve := fun memo scalar => captured.run hash inner memo key scalar
      exact := by
        intro memo scalar valid
        have actual := captured_derivative_exact hash inner (fun _ => Iff.rfl)
          memo key scalar ((normalCheck_iff key).mp checked) valid
        exact ⟨actual.1, actual.2.2⟩ }
  else
    { resolve := fun memo scalar => (brzozowskiMemo hash).resolve memo key scalar
      exact := fun memo scalar valid => (brzozowskiMemo hash).exact memo key scalar valid }
termination_by sizeOf key

def recursiveMemo (hash : MemoKey → UInt64) : PrivateMemo brzozowski Memo where
  Valid := RustResidualCache.Valid hash compute
  resolve := fun memo key scalar => (resolver hash key).resolve memo scalar
  exact := fun memo key scalar valid => (resolver hash key).exact memo scalar valid

/-- A normalized call executes the extracted frame with this same recursive
    resolver at every child call. Smaller and normalized keys include the
    nullable head's normalized suffix. Thus neither totalization branch
    is reached anywhere below a normalized entry. -/
theorem recursive_frame_normal (hash : MemoKey → UInt64) (memo : Memo) (key : Reg)
    (scalar : Scalar) (normal : key.Normal) :
    (recursiveMemo hash).resolve memo key scalar =
      captured.run hash (recursiveMemo hash) memo key scalar := by
  change (resolver hash key).resolve memo scalar = _
  rw [resolver, dite_eq_left ((normalCheck_iff key).mpr normal)]
  apply run_on_keys
  intro child member table
  have small := (normal_call_smaller normal member).2
  have runtimeSmall : residualSize child < residualSize key := by
    simpa only [residualSize_exact] using small
  simp only [belowCalls, dite_eq_left runtimeSmall, recursiveMemo]

/-- A child selected by the frame has the same unfolding equation as the
    root, with a strictly smaller measure. -/
theorem recursive_child_normal (hash : MemoKey → UInt64) (memo : Memo) (key child : Reg)
    (scalar : Scalar) (normal : key.Normal) (called : child ∈ callKeys key) :
    sizeOf child < sizeOf key ∧
      (recursiveMemo hash).resolve memo child scalar =
        captured.run hash (recursiveMemo hash) memo child scalar := by
  obtain ⟨valid, smaller⟩ := normal_call_smaller normal called
  exact ⟨smaller, recursive_frame_normal hash memo child scalar valid⟩

end RegexRel.MatchRelD2MirDerivative
