module

public import RegexRel.MatchRelD3MirPartialRecursion

@[expose] public section
namespace RegexRel.MatchRelD3MirPartial

open RustResidualAlgebra (Reg)
open RustAntimirovSearch (Plan NormalReg NormalForm)
open MatchRelD2MirDerivative (callKeys normal_call_smaller residualSize residualSize_exact)
open MatchRelD3MemoWalk (FormMemo TermKey)
open MatchRelD3MirPartialCaptured (captured)

structure KeyResolver (hash : TermKey → UInt64) (key : NormalReg) where
  call : FormMemo → Scalar → Plan × FormMemo
  exact : ∀ memo scalar, Valid hash memo →
    (call memo scalar).1.terms = meaning (key, scalar) ∧ Valid hash (call memo scalar).2

def belowCalls (hash : TermKey → UInt64) (key : NormalReg)
    (recur : ∀ child : NormalReg, sizeOf child.val < sizeOf key.val → KeyResolver hash child) :
    RecursiveCalls FormMemo where
  Valid := Valid hash
  call := fun memo child scalar =>
    if smaller : residualSize child.val < residualSize key.val then
      (recur child (by simpa only [residualSize_exact] using smaller)).call memo scalar
    else (modelCalls hash).call memo child scalar
  exact := by
    intro memo child scalar valid
    split
    next smaller => exact (recur child (by simpa only [residualSize_exact] using smaller)).exact memo scalar valid
    next _ => exact (modelCalls hash).exact memo child scalar valid

def resolver (hash : TermKey → UInt64) (key : NormalReg) : KeyResolver hash key :=
  let childCalls := belowCalls hash key (fun child _ => resolver hash child)
  { call := fun memo scalar => captured.run hash childCalls memo key scalar
    exact := fun memo scalar valid => captured_partial_exact hash childCalls (fun _ => Iff.rfl) memo key scalar valid }
termination_by sizeOf key.val

def recursiveCalls (hash : TermKey → UInt64) : RecursiveCalls FormMemo where
  Valid := Valid hash
  call := fun memo key scalar => (resolver hash key).call memo scalar
  exact := fun memo key scalar valid => (resolver hash key).exact memo scalar valid

/-- On each typed term, the complete recursive result and cache equal the
    captured frame using the same recursive callback. Every selected
    recursive argument has a strictly smaller normalized key size. -/
theorem recursive_frame_exact (hash : TermKey → UInt64) (memo : FormMemo)
    (key : NormalReg) (scalar : Scalar) :
    (recursiveCalls hash).call memo key scalar =
      captured.run hash (recursiveCalls hash) memo key scalar := by
  change (resolver hash key).call memo scalar = _
  rw [resolver]
  apply run_on_keys
  intro child member table
  have small := (normal_call_smaller key.property member).2
  have runtimeSmall : residualSize child.val < residualSize key.val := by
    simpa only [residualSize_exact] using small
  simp only [belowCalls, dite_eq_left runtimeSmall, recursiveCalls]

theorem recursive_hit_unchanged (hash : TermKey → UInt64) (memo : FormMemo)
    (key : NormalReg) (scalar : Scalar) (plan : Plan)
    (hit : RustResidualCache.lookup hash (key, scalar) memo = some plan) :
    (recursiveCalls hash).call memo key scalar = (plan, memo) := by
  rw [recursive_frame_exact]
  simp [Control.run, captured, hit]

theorem recursive_miss_stores_exact_plan (hash : TermKey → UInt64) (memo : FormMemo)
    (key : NormalReg) (scalar : Scalar) (miss : RustResidualCache.lookup hash (key, scalar) memo = none) :
    let evaluated := captured.computeMiss (recursiveCalls hash) memo key scalar
    (recursiveCalls hash).call memo key scalar =
      (evaluated.1, ⟨hash (key, scalar), (key, scalar), evaluated.1⟩ :: evaluated.2) := by
  rw [recursive_frame_exact]
  simp [Control.run, miss]

/-- The form worker calls the recursively interpreted partial routine for
    every term and retains the memo that comes back from those calls. -/
def recursiveRawMemo (hash : TermKey → UInt64) :
    MatchRelD2MemoWalk.PrivateMemo RustResidualMatch.antimirov FormMemo where
  Valid := Valid hash
  resolve := rawForm MatchRelD3MirFormCaptured.captured (recursiveCalls hash)
  exact := raw_form_exact (recursiveCalls hash)

theorem recursive_form_exact (hash : TermKey → UInt64) (memo : FormMemo) (form : NormalForm)
    (scalar : Scalar) (good : Valid hash memo) :
    let out := (recursiveRawMemo hash).resolve memo form scalar
    out.1 = RustResidualMatch.antimirov.step form scalar ∧ Valid hash out.2 :=
  (recursiveRawMemo hash).exact memo form scalar good

end RegexRel.MatchRelD3MirPartial
