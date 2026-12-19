module

public import RegexRel.MatchRelD2MirDerivativeRefinement

@[expose] public section
namespace RegexRel.MatchRelD2MirDerivative

open RustResidualAlgebra (Reg)
open MatchRelD2Steps (Memo MemoKey)
open MatchRelD2MemoWalk (PrivateMemo brzozowskiMemo)
open MatchRelD2MirDerivativeCaptured (captured)

def concatItemCheck : Reg → Bool
  | .null | .eps | .concat _ => false
  | _ => true

def altItemCheck : Reg → Bool
  | .null | .alt _ => false
  | _ => true

def starItemCheck : Reg → Bool
  | .null | .eps | .star _ => false
  | _ => true

@[simp] theorem concatItemCheck_iff (key : Reg) : concatItemCheck key = true ↔ key.ConcatItem := by
  cases key <;> simp [concatItemCheck, Reg.ConcatItem]

@[simp] theorem altItemCheck_iff (key : Reg) : altItemCheck key = true ↔ key.AltItem := by
  cases key <;> simp [altItemCheck, Reg.AltItem]

@[simp] theorem starItemCheck_iff (key : Reg) : starItemCheck key = true ↔ key.StarItem := by
  cases key <;> simp [starItemCheck, Reg.StarItem]

mutual
  def normalCheck : Reg → Bool
    | .null | .eps => true
    | .atom ranges => !ranges.isEmpty
    | .concat parts =>
      decide (2 ≤ parts.length) && normalChildren parts && parts.all concatItemCheck
    | .alt parts =>
      decide (2 ≤ parts.length) && decide parts.Nodup &&
        decide (parts.Pairwise (fun left right => left.ordered right = true)) &&
        normalChildren parts && parts.all altItemCheck
    | .star body => normalCheck body && starItemCheck body
  termination_by key => sizeOf key
  decreasing_by all_goals simp_wf

  def normalChildren : List Reg → Bool
    | [] => true
    | head :: rest => normalCheck head && normalChildren rest
  termination_by keys => sizeOf keys
  decreasing_by
    all_goals simp_wf
    omega
end

theorem normalCheck_iff (key : Reg) : normalCheck key = true ↔ key.Normal := by
  induction key using Reg.rec
      (motive_2 := fun keys => normalChildren keys = true ↔ ∀ key ∈ keys, key.Normal) with
  | null => exact ⟨fun _ => .null, fun _ => by simp [normalCheck]⟩
  | eps => exact ⟨fun _ => .eps, fun _ => by simp [normalCheck]⟩
  | atom ranges =>
    simp only [normalCheck, Bool.not_eq_true', List.isEmpty_eq_false_iff]
    exact ⟨Reg.Normal.atom, fun good => by cases good with | atom live => exact live⟩
  | concat parts ih =>
    simp only [normalCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, ih,
      concatItemCheck_iff, and_assoc]
    exact ⟨fun ⟨size, children, allowed⟩ => .concat size children allowed,
      fun good => by cases good with | concat size children allowed => exact ⟨size, children, allowed⟩⟩
  | alt parts ih =>
    simp only [normalCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, ih,
      altItemCheck_iff, and_assoc]
    exact ⟨fun ⟨size, unique, sorted, children, allowed⟩ => .alt size unique sorted children allowed,
      fun good => by cases good with | alt size unique sorted children allowed =>
        exact ⟨size, unique, sorted, children, allowed⟩⟩
  | star body ih =>
    simp only [normalCheck, Bool.and_eq_true, ih, starItemCheck_iff]
    exact ⟨fun ⟨normal, allowed⟩ => .star normal allowed,
      fun good => by cases good with | star normal allowed => exact ⟨normal, allowed⟩⟩
  | nil => simp [normalChildren]
  | cons head rest ihHead ihRest =>
    simp only [normalChildren, Bool.and_eq_true, ihHead, ihRest, List.forall_mem_cons]

/-- This adapter's guard exposes the source domain of normalized residuals
    to the worker's all-keys memo interface. The fallback is the original
    model resolver for inputs outside the extracted frame's proof domain. -/
def capturedMemo (hash : MemoKey → UInt64) : PrivateMemo RustResidualMatch.brzozowski Memo where
  Valid := (brzozowskiMemo hash).Valid
  resolve := fun memo key scalar =>
    if normalCheck key then captured.run hash (brzozowskiMemo hash) memo key scalar
    else (brzozowskiMemo hash).resolve memo key scalar
  exact := by
    intro memo key scalar valid
    by_cases check : normalCheck key = true
    · have good := captured_model_callback_exact hash memo key scalar ((normalCheck_iff key).mp check) valid
      simpa only [check, ite_true] using And.intro good.1 good.2.2
    · simpa only [ite_eq_right check] using (brzozowskiMemo hash).exact memo key scalar valid

theorem capturedMemo_normal (hash : MemoKey → UInt64) (memo : Memo) (key : Reg)
    (scalar : Scalar) (normal : key.Normal) :
    (capturedMemo hash).resolve memo key scalar =
      captured.run hash (brzozowskiMemo hash) memo key scalar := by
  simp [capturedMemo, (normalCheck_iff key).mpr normal]

end RegexRel.MatchRelD2MirDerivative
