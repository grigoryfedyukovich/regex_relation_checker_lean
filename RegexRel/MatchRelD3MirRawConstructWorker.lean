module

public import RegexRel.MatchRelD3MirRawConstructMemo
public import RegexRel.MatchRelD3MirDagConstruct
public import RegexRel.MatchRelD3MirAntimirovRefine
public import RegexRel.MatchRelD1MirInitRefine

@[expose] public section
namespace RegexRel.MatchRelD3MirRawConstruct

open RustResidualAlgebra (Reg)
open RustAntimirovSearch (Plan NormalReg NormalForm norm_concat_children norm_star_body initialForm)
open MatchRelD2MirDerivative (callKeys normal_call_smaller residualSize_exact)
open MatchRelD3MirPartial (Control RecursiveCalls collect collect_on_keys normalizedSuffix concat_suffix_exact
  Valid raw_form_exact belowCalls)
open MatchRelD3MemoWalk (TermKey FormMemo entryPlan entry_plan_normal)
open MatchRelD2MemoWalk (PrivateMemo)
open RustResidualMatch (antimirov seed run)
open MatchRelD2MirRegLeaves (captured_nullable_exact)
open MatchRelD3MirDag (flattenWithThen flatten_with_then_exact)
open MatchRelD1MirInit (antiInitial antimirov_worker_initial_exact)
open RustPublicParsedMatch (sourceWord)
open MatchSource (Samples clock limits residualPolls)

theorem raw_miss_on_keys {Memo : Type} (control : Control) (left right : RecursiveCalls Memo)
    (memo : Memo) (key : NormalReg) (scalar : Scalar)
    (same : ∀ child : NormalReg, child.val ∈ callKeys key.val → ∀ table,
      left.call table child scalar = right.call table child scalar) :
    computeRaw control left memo key scalar = computeRaw control right memo key scalar := by
  obtain ⟨r,normal⟩ := key
  cases r with
  | null | eps | atom => rfl
  | alt parts =>
    simp only [computeRaw]
    rw [collect_on_keys left right scalar parts _ memo same]
  | star inner =>
    simp only [computeRaw]
    rw [same ⟨inner,norm_star_body inner normal⟩ (by simp [callKeys])]
  | concat parts =>
    cases parts with
    | nil => rfl
    | cons head rest =>
      let children := norm_concat_children (head :: rest) normal
      let tail := normalizedSuffix rest (fun r present => children r (List.mem_cons_of_mem _ present))
      have tailVal : tail.val = Reg.mkConcat rest := concat_suffix_exact rest
      simp only [computeRaw,captured_nullable_exact]
      rw [same ⟨head,children head List.mem_cons_self⟩ (by simp [callKeys])]
      by_cases live : RustResidualFrontier.nullable head = true
      · simp only [live,ite_true]
        rw [same tail (by simp [callKeys,live,tailVal])]
      · have dead : RustResidualFrontier.nullable head = false := Bool.eq_false_iff.mpr live
        simp only [dead,Bool.false_eq_true,ite_false]

theorem raw_run_on_keys (hash : TermKey → UInt64) (left right : RecursiveCalls FormMemo)
    (memo : FormMemo) (key : NormalReg) (scalar : Scalar)
    (same : ∀ child : NormalReg, child.val ∈ callKeys key.val → ∀ table,
      left.call table child scalar = right.call table child scalar) :
    runRaw hash left memo key scalar = runRaw hash right memo key scalar := by
  unfold runRaw
  rw [raw_miss_on_keys _ _ _ _ _ _ same]

/-- The recursive callback in every reachable branch is itself the
decoded constructor interpreter. No fallback is reached on those calls. -/
theorem raw_recursive_frame_exact (hash : TermKey → UInt64)
    (memo : FormMemo) (key : NormalReg) (scalar : Scalar) :
    (rawRecursiveCalls hash).call memo key scalar = runRaw hash (rawRecursiveCalls hash) memo key scalar := by
  change (rawResolver hash key).call memo scalar = _
  rw [rawResolver]
  apply raw_run_on_keys
  intro child member table
  have smaller := (normal_call_smaller key.property member).2
  have runtimeSmall : MatchRelD2MirDerivative.residualSize child.val <
      MatchRelD2MirDerivative.residualSize key.val := by simpa only [residualSize_exact] using smaller
  simp only [belowCalls,dite_eq_left runtimeSmall,rawRecursiveCalls]

theorem flatten_construct_terms (plan : Plan) :
    flattenWithThen plan = RustPartialDag.render plan.terms := by
  rw [flatten_with_then_exact,← RustAntimirovSearch.runPlan_terms]
  simp only [entryPlan,MatchRelD3.entry_memo_exact]
  rfl

def rawFormWithAllConstructs {Memo : Type} (control : MatchRelD3MirForm.Control)
    (calls : RecursiveCalls Memo) (memo : Memo) (form : NormalForm) (scalar : Scalar) :
    NormalForm × Memo :=
  let raw := collect calls (control.derivativeScalar.read scalar) form.val form.property memo
  let grouped := many capturedRaw raw.1
  (⟨flattenWithThen grouped,by
    rw [flatten_with_then_exact]
    exact entry_plan_normal grouped⟩,raw.2)

theorem raw_form_all_constructs_exact {Memo : Type} (control : MatchRelD3MirForm.Control)
    (calls : RecursiveCalls Memo) (memo : Memo) (form : NormalForm) (scalar : Scalar) :
    rawFormWithAllConstructs control calls memo form scalar =
      MatchRelD3MirPartial.rawForm control calls memo form scalar := by
  apply Prod.ext
  · apply Subtype.ext
    change flattenWithThen (many capturedRaw _) = entryPlan (.many _)
    rw [flatten_construct_terms,captured_many_terms,← flatten_construct_terms,flatten_with_then_exact]
  · rfl

def checkedMemo (hash : TermKey → UInt64) : PrivateMemo antimirov FormMemo where
  Valid := Valid hash
  resolve := rawFormWithAllConstructs MatchRelD3MirFormCaptured.captured (rawRecursiveCalls hash)
  exact := fun memo form scalar valid => by
    rw [raw_form_all_constructs_exact]
    exact raw_form_exact (rawRecursiveCalls hash) memo form scalar valid

def rawWorker (hash : TermKey → UInt64) (r : Reg) (normal : r.Normal) (input : String)
    (cfg : MatchRelD3MirAntimirov.Config) (samples : Samples) :
    Except MatchRelD3MirAntimirov.Fault MatchReport.RawResult :=
  (MatchRelD3MirAntimirov.walkImage antimirov (checkedMemo hash)
      MatchRelD3MirAntimirov.captured cfg samples (sourceWord input) (antiInitial r normal) [] 0).map
    fun out => MatchRelD3MirAntimirov.packRaw MatchRelD3MirAntimirov.captured input
      (clock samples out.polls) out.report

/-- Use the captured initial store, all five RawForm constructors, recursive
partial frames, the captured traversal and sort, and the timed driver.
Raw plan simplification can change allocation, while the returned raw
record is structurally identical to the exact residual worker model. -/
theorem raw_worker_exact (hash : TermKey → UInt64) (r : Reg) (normal : r.Normal)
    (input : String) (cfg : MatchRelD3MirAntimirov.Config) (samples : Samples)
    (width : (sourceWord input).length ≤ cfg.wordMax) :
    let model := run antimirov (limits cfg.cap cfg.deadline samples) (initialForm r normal) (sourceWord input)
    rawWorker hash r normal input cfg samples =
      .ok (MatchOrient.residualRaw input (clock samples (residualPolls model)) model) := by
  let start := initialForm r normal
  have valid : (checkedMemo hash).Valid [] := by intro entry found; cases found
  have room : (seed start).generated + (sourceWord input).length ≤ cfg.wordMax := by
    simpa only [seed,Nat.zero_add] using width
  obtain ⟨memo,ran,_⟩ := MatchRelD3MirAntimirov.captured_walk_exact antimirov
    (checkedMemo hash) cfg samples (sourceWord input) (seed start) [] start
      (RustResidualMatch.start_good antimirov start) rfl valid room
  unfold rawWorker
  rw [antimirov_worker_initial_exact]
  change (MatchRelD3MirAntimirov.walkImage antimirov (checkedMemo hash) MatchRelD3MirAntimirov.captured
      cfg samples (sourceWord input) (seed start) [] (seed start).generated).map _ = _
  rw [ran]
  exact congrArg Except.ok (MatchRelD3MirAntimirov.captured_raw_exact _ _ _)

end RegexRel.MatchRelD3MirRawConstruct
