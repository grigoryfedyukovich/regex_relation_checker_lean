module

public import RegexRel.MatchRelD3MirPartialRecursiveMemo
public import RegexRel.MatchRelD1MirConstructRefine

@[expose] public section
namespace RegexRel.MatchRelD3MirPartial

open RustResidualAlgebra (Reg)
open RustResidualFrontier (nullable)
open RustAntimirovSearch (Plan NormalReg norm_concat_children)
open MatchRelD2MirDerivative (normal_call_smaller residualSize_exact)
open MatchRelD3MemoWalk (FormMemo TermKey)
open MatchRelD1MirConstruct (concatImage capturedConstruct captured_concat_exact)
open MatchRelD3MirPartialCaptured (captured)

def concatSuffix : List Reg → Reg
  | [] => .eps
  | r :: rs => concatImage capturedConstruct (r :: rs)

theorem concat_suffix_exact (parts : List Reg) : concatSuffix parts = Reg.mkConcat parts := by
  cases parts with
  | nil => rfl
  | cons r rs => exact captured_concat_exact _

def normalizedSuffix (parts : List Reg) (normal : ∀ key ∈ parts, key.Normal) : NormalReg :=
  ⟨concatSuffix parts,by rw [concat_suffix_exact]; exact Reg.mkConcat_normal parts normal⟩

/-- In the nonempty concatenation branch, execute the captured suffix
constructor before selecting the same normalized recursive key. -/
def computeMissWithConcat {Memo : Type} (control : Control) (calls : RecursiveCalls Memo)
    (memo : Memo) (key : NormalReg) (scalar : Scalar) : Plan × Memo :=
  match h : key.val with
  | .concat (head :: rest) =>
    let children := norm_concat_children (head :: rest) (h ▸ key.property)
    let tail := normalizedSuffix rest (fun r present => children r (List.mem_cons_of_mem _ present))
    let first := calls.call memo ⟨head,children head List.mem_cons_self⟩ scalar
    let branch := Plan.thenAll first.1 tail
    if nullable head then
      let next := calls.call first.2 tail scalar
      (.union branch next.1,next.2)
    else (branch,first.2)
  | _ => control.computeMiss calls memo key scalar

theorem miss_with_concat_exact {Memo : Type} (control : Control) (calls : RecursiveCalls Memo)
    (memo : Memo) (key : NormalReg) (scalar : Scalar) :
    computeMissWithConcat control calls memo key scalar = control.computeMiss calls memo key scalar := by
  obtain ⟨r,normal⟩ := key
  cases r with
  | null | eps | atom | alt | star => rfl
  | concat parts =>
    cases parts with
    | nil => rfl
    | cons head rest =>
      let children := norm_concat_children (head :: rest) normal
      let good : ∀ q ∈ rest, q.Normal := fun r present => children r (List.mem_cons_of_mem _ present)
      have suffix : normalizedSuffix rest good =
          ⟨Reg.mkConcat rest,Reg.mkConcat_normal rest good⟩ :=
        Subtype.ext (concat_suffix_exact rest)
      simp only [computeMissWithConcat,Control.computeMiss]
      change _ = (let first := calls.call memo ⟨head,children head List.mem_cons_self⟩ scalar
                  let branch := Plan.thenAll first.1 ⟨Reg.mkConcat rest,Reg.mkConcat_normal rest good⟩
                  if nullable head then
                    let next := calls.call first.2 ⟨Reg.mkConcat rest,Reg.mkConcat_normal rest good⟩ scalar
                    (.union branch next.1,next.2)
                  else (branch,first.2))
      rw [← suffix]

def runWithConcat (control : Control) (hash : TermKey → UInt64)
    (calls : RecursiveCalls FormMemo) (memo : FormMemo) (key : NormalReg) (scalar : Scalar) : Plan × FormMemo :=
  let memoKey : TermKey := (key,scalar)
  let evaluated := fun _ : Unit =>
    let result := computeMissWithConcat control calls memo key scalar
    (result.1,⟨hash memoKey,memoKey,result.1⟩ :: result.2)
  match RustResidualCache.lookup hash memoKey memo with
  | some plan => if control.cacheHit then (plan,memo) else evaluated ()
  | none => evaluated ()

theorem run_with_concat_exact (control : Control) (hash : TermKey → UInt64)
    (calls : RecursiveCalls FormMemo) (memo : FormMemo) (key : NormalReg) (scalar : Scalar) :
    runWithConcat control hash calls memo key scalar = control.run hash calls memo key scalar := by
  unfold runWithConcat Control.run
  rw [miss_with_concat_exact]
  rfl

def resolverWithConcat (hash : TermKey → UInt64) (key : NormalReg) : KeyResolver hash key :=
  let childCalls := belowCalls hash key (fun child _ => resolverWithConcat hash child)
  { call := fun memo scalar => runWithConcat captured hash childCalls memo key scalar
    exact := fun memo scalar valid => by
      rw [run_with_concat_exact]
      exact captured_partial_exact hash childCalls (fun _ => Iff.rfl) memo key scalar valid }
termination_by sizeOf key.val

/-- The decoded concatenation constructor is used at every recursion
depth. Both the resulting plan and the updated memo are preserved. -/
theorem recursive_with_concat_exact (hash : TermKey → UInt64) (key : NormalReg)
    (memo : FormMemo) (scalar : Scalar) :
    (resolverWithConcat hash key).call memo scalar = (resolver hash key).call memo scalar := by
  rw [resolverWithConcat,resolver]
  dsimp only
  rw [run_with_concat_exact]
  apply run_on_keys
  intro child member table
  have smaller := (normal_call_smaller key.property member).2
  have runtimeSmall : MatchRelD2MirDerivative.residualSize child.val <
      MatchRelD2MirDerivative.residualSize key.val := by simpa only [residualSize_exact] using smaller
  simp only [belowCalls,dite_eq_left runtimeSmall]
  exact recursive_with_concat_exact hash child table scalar
termination_by sizeOf key.val
decreasing_by exact smaller

def recursiveCallsWithConcat (hash : TermKey → UInt64) : RecursiveCalls FormMemo where
  Valid := Valid hash
  call := fun memo key scalar => (resolverWithConcat hash key).call memo scalar
  exact := fun memo key scalar valid => (resolverWithConcat hash key).exact memo scalar valid

theorem recursive_call_with_concat_exact (hash : TermKey → UInt64) (key : NormalReg)
    (memo : FormMemo) (scalar : Scalar) :
    (recursiveCallsWithConcat hash).call memo key scalar = (recursiveCalls hash).call memo key scalar :=
  recursive_with_concat_exact hash key memo scalar

theorem recursive_calls_with_concat_eq (hash : TermKey → UInt64) :
    recursiveCallsWithConcat hash = recursiveCalls hash := by
  have same : (recursiveCallsWithConcat hash).call = (recursiveCalls hash).call :=
    funext fun memo => funext fun key => funext fun scalar =>
      recursive_call_with_concat_exact hash key memo scalar
  generalize h : recursiveCallsWithConcat hash = updated
  have valid : updated.Valid = (recursiveCalls hash).Valid := by rw [← h]; rfl
  have calls : updated.call = (recursiveCalls hash).call := by rw [← h]; exact same
  clear h same
  generalize recursiveCalls hash = original at *
  cases updated
  cases original
  cases valid
  cases calls
  rfl

end RegexRel.MatchRelD3MirPartial
