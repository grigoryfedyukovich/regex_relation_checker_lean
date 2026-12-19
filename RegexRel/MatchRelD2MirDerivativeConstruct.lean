module

public import RegexRel.MatchRelD2MirDerivativeRecursiveMemo
public import RegexRel.MatchRelD1MirConstructRefine

@[expose] public section
namespace RegexRel.MatchRelD2MirDerivative

open RustResidualAlgebra (Reg)
open RustResidualFrontier (nullable)
open RustResidualMatch (brzozowski)
open MatchRelD2Steps (Memo MemoKey compute)
open MatchRelD2MemoWalk (PrivateMemo brzozowskiMemo)
open MatchRelD2MirDerivativeCaptured (captured)
open MatchRelD1MirConstruct (concatImage capturedConstruct captured_concat_exact modeledAlt modeled_alt_exact)

def suffixConstruct : List Reg → Reg
  | [] => .eps
  | r :: rs => concatImage capturedConstruct (r :: rs)

theorem suffix_construct_exact (parts : List Reg) : suffixConstruct parts = Reg.mkConcat parts := by
  cases parts with
  | nil => rfl
  | cons r rs => exact captured_concat_exact _

/-- Run the decoded constructors at each constructor call in a
Brzozowski miss, including the nullable-head suffix branch. -/
def computeWithConstructs {Table : Type} (control : Control)
    (calls : PrivateMemo brzozowski Table) (memo : Table) (key : Reg) (scalar : Scalar) : Reg × Table :=
  match key with
  | .concat (head :: rest) =>
    let tail := suffixConstruct rest
    let first := calls.resolve memo head scalar
    let branch := concatImage capturedConstruct [first.1,tail]
    if nullable head then
      let other := calls.resolve first.2 tail scalar
      (modeledAlt [branch,other.1],other.2)
    else (branch,first.2)
  | .alt branches =>
    let values := collect calls scalar branches memo
    (modeledAlt values.1,values.2)
  | .star inner =>
    let first := calls.resolve memo inner scalar
    (concatImage capturedConstruct [first.1,key],first.2)
  | _ => control.computeMiss calls memo key scalar

theorem miss_with_constructs_exact {Table : Type} (control : Control)
    (calls : PrivateMemo brzozowski Table) (memo : Table) (key : Reg) (scalar : Scalar) :
    computeWithConstructs control calls memo key scalar = control.computeMiss calls memo key scalar := by
  cases key with
  | null | eps | atom => rfl
  | concat parts =>
    cases parts <;> simp only [computeWithConstructs,Control.computeMiss,suffix_construct_exact,
      captured_concat_exact,modeled_alt_exact]
  | alt parts => simp only [computeWithConstructs,Control.computeMiss,modeled_alt_exact]
  | star inner => simp only [computeWithConstructs,Control.computeMiss,captured_concat_exact]

def runWithConstructs (control : Control) (hash : MemoKey → UInt64)
    (calls : PrivateMemo brzozowski Memo) (memo : Memo) (key : Reg) (scalar : Scalar) : Reg × Memo :=
  let lookupKey : MemoKey := (key,scalar)
  let evaluated := fun _ : Unit =>
    let result := computeWithConstructs control calls memo key scalar
    (result.1,⟨hash lookupKey,lookupKey,result.1⟩ :: result.2)
  match RustResidualCache.lookup hash lookupKey memo with
  | some value => if control.useLookupHit then (value,memo) else evaluated ()
  | none => evaluated ()

theorem run_with_constructs_exact (control : Control) (hash : MemoKey → UInt64)
    (calls : PrivateMemo brzozowski Memo) (memo : Memo) (key : Reg) (scalar : Scalar) :
    runWithConstructs control hash calls memo key scalar = control.run hash calls memo key scalar := by
  unfold runWithConstructs Control.run
  rw [miss_with_constructs_exact]
  rfl

def resolverWithConstructs (hash : MemoKey → UInt64) (key : Reg) : KeyResolver hash key :=
  if checked : normalCheck key = true then
    let inner := belowCalls hash key (fun child _ => resolverWithConstructs hash child)
    { resolve := fun memo scalar => runWithConstructs captured hash inner memo key scalar
      exact := fun memo scalar valid => by
        rw [run_with_constructs_exact]
        have actual := captured_derivative_exact hash inner (fun _ => Iff.rfl)
          memo key scalar ((normalCheck_iff key).mp checked) valid
        exact ⟨actual.1,actual.2.2⟩ }
  else
    { resolve := fun memo scalar => (brzozowskiMemo hash).resolve memo key scalar
      exact := fun memo scalar valid => (brzozowskiMemo hash).exact memo key scalar valid }
termination_by sizeOf key

/-- Every recursive constructor execution refines the existing recursive
memo computation, preserving the full output key and table. -/
theorem recursive_with_constructs_exact (hash : MemoKey → UInt64) (key : Reg)
    (memo : Memo) (scalar : Scalar) :
    (resolverWithConstructs hash key).resolve memo scalar = (resolver hash key).resolve memo scalar := by
  rw [resolverWithConstructs,resolver]
  by_cases checked : normalCheck key = true
  · simp only [dite_eq_left checked]
    rw [run_with_constructs_exact]
    apply run_on_keys
    intro child member table
    have smaller := (normal_call_smaller ((normalCheck_iff key).mp checked) member).2
    have runtimeSmall : residualSize child < residualSize key := by
      simpa only [residualSize_exact] using smaller
    simp only [belowCalls,dite_eq_left runtimeSmall]
    exact recursive_with_constructs_exact hash child table scalar
  · simp only [dite_eq_right checked]
termination_by sizeOf key
decreasing_by exact smaller

def recursiveMemoWithConstructs (hash : MemoKey → UInt64) : PrivateMemo brzozowski Memo where
  Valid := RustResidualCache.Valid hash compute
  resolve := fun memo key scalar => (resolverWithConstructs hash key).resolve memo scalar
  exact := fun memo key scalar valid => (resolverWithConstructs hash key).exact memo scalar valid

theorem recursive_resolution_with_constructs_exact (hash : MemoKey → UInt64) :
    (recursiveMemoWithConstructs hash).resolve = (recursiveMemo hash).resolve := by
  funext memo key scalar
  exact recursive_with_constructs_exact hash key memo scalar

theorem recursive_memo_with_constructs_eq (hash : MemoKey → UInt64) :
    recursiveMemoWithConstructs hash = recursiveMemo hash := by
  have same : (recursiveMemoWithConstructs hash).resolve = (recursiveMemo hash).resolve :=
    recursive_resolution_with_constructs_exact hash
  generalize h : recursiveMemoWithConstructs hash = updated
  have valid : updated.Valid = (recursiveMemo hash).Valid := by rw [← h]; rfl
  have calls : updated.resolve = (recursiveMemo hash).resolve := by rw [← h]; exact same
  clear h same
  generalize recursiveMemo hash = original at *
  cases updated
  cases original
  cases valid
  cases calls
  rfl

end RegexRel.MatchRelD2MirDerivative
