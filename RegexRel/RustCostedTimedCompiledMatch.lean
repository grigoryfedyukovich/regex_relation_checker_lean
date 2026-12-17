module

public import RegexRel.RustCostedCompileAndMatch
public import RegexRel.RustNfaMatch

@[expose] public section

namespace RegexRel.RustCostedTimedCompiledMatch

open RustAstAdapter (Expr)
open RustNfaArena (Resources interpret)
open RustNfaCompile (SourceAdmissible BuildEnvelope fromExpr from_expr_contract stateCost edgeCost)
open RustSearchExpand (ObservationSupply)
open RustNfaMatch (Report run witness match_input_contract scalar_length_bound)
open RustNfaLabelBudget (Covers)
open RustCostedCompileAndMatch (compileCost compileBudget compile_cost_contract
  compileAndMatchCost admitted_compile_and_match_work)
open RustCostedCompiledMatching (matchingBudget)

/-- The clock is queried through the same capped matcher report used by
the native-shaped route. The compile charge is retained independently. -/
def runCompiled (resources : Resources) (source : Expr) (cap deadline : Nat)
    (clock : ObservationSupply) (word : List Scalar) : Option Report := do
  let graph ← (compileCost resources source).result
  run graph resources.stateSlots cap deadline clock word

theorem run_compiled_match_exact (resources : Resources) (source : Expr) (cap deadline : Nat)
    (clock : ObservationSupply) (word : List Scalar) :
    runCompiled resources source cap deadline clock word =
      (fromExpr resources source).bind (fun graph => run graph resources.stateSlots cap deadline clock word) := by
  simp [runCompiled,(compile_cost_contract resources source).1]

theorem admitted_timed_match_report_sound (resources : Resources) (source : Expr)
    (admitted : SourceAdmissible resources.wordMax source) (envelope : BuildEnvelope resources [] source)
    (cap deadline : Nat) (clock : ObservationSupply) (word : List Scalar) (report : Report)
    (returned : runCompiled resources source cap deadline clock word = some report) :
    report.position.seen.card ≤ word.length+1 ∧
    (0 < cap → report.position.seen.card ≤ cap) ∧
    report.polls ≤ word.length ∧ report.transitions ≤ word.length ∧
    ∀ answer, report.stop = .decided answer → (answer = true ↔ word ∈ source.denote) ∧
      witness word report = if answer then some word else none := by
  obtain ⟨graph,built,wf,_,_,meaning⟩ := from_expr_contract resources source admitted envelope
  rw [run_compiled_match_exact,built,Option.bind_some] at returned
  obtain ⟨_,seen,within,polls,moves,exactMatch⟩ := match_input_contract wf wf.stateSlots returned
  refine ⟨seen,within,polls,moves,fun answer stopped => ?_⟩
  obtain ⟨interpreted,exactWord⟩ := exactMatch answer stopped
  exact ⟨interpreted.trans (((interpret graph wf).accepts_iff_mathlib word).symm.trans (meaning word)),
    exactWord⟩

/-- When the actual per-scalar clock observations are timely and the state
cap covers every prefix, the polled verdict equals the separately metered
builder and matcher verdict. This also gives the two operation counts
without interpreting a poll's wall-clock duration as work. -/
theorem timely_compiled_match_agrees_with_costed_match (resources : Resources) (source : Expr)
    (admitted : SourceAdmissible resources.wordMax source) (envelope : BuildEnvelope resources [] source)
    (width : Nat) (labels : Covers width source) (cap deadline : Nat)
    (clock : ObservationSupply) (word : List Scalar)
    (enough : word.length+1 ≤ cap) (timely : ∀ index < word.length, clock index < deadline) :
    ∃ report answer, runCompiled resources source cap deadline clock word = some report ∧
      report.stop = .decided answer ∧ (compileAndMatchCost resources source word).result = some answer ∧
      (compileAndMatchCost resources source word).work ≤ compileBudget resources source +
        matchingBudget (stateCost resources.wordMax source) (edgeCost resources.wordMax source) width word.length ∧
      report.polls = word.length ∧ report.transitions = word.length := by
  obtain ⟨graph,built,wf,_,_,_⟩ := from_expr_contract resources source admitted envelope
  obtain ⟨report,answer,ran,decision⟩ := scalar_length_bound wf wf.stateSlots enough timely
  have accepted : runCompiled resources source cap deadline clock word = some report := by
    simpa only [run_compiled_match_exact,built,Option.bind_some] using ran
  have semantic := (admitted_timed_match_report_sound resources source admitted envelope
    cap deadline clock word report accepted).2.2.2.2 answer decision
  obtain ⟨metered,costed,exactLanguage,work⟩ := admitted_compile_and_match_work resources source
    admitted envelope width labels word
  have equal : metered = answer := by
    cases metered <;> cases answer <;> simp_all
  obtain ⟨start,init,_,_⟩ := RustNfaStep.start_semantic wf resources.stateSlots wf.stateSlots
  have stepped : RustNfaMatch.loop graph resources.stateSlots cap deadline clock word
      (RustNfaMatch.initial start) = some report := by
    simpa [run,init] using ran
  have trace := (RustNfaMatch.loop_trace _ _ _ _ _ _ _ _).mp stepped
  have exactCounts := (RustNfaMatch.trace_resource_contract trace).2.2.2.2
  rw [decision] at exactCounts
  refine ⟨report,answer,accepted,decision,by simpa [equal] using costed,work,?_,?_⟩
  · simp_all [RustNfaMatch.initial]
  · simp_all [RustNfaMatch.initial]

end RegexRel.RustCostedTimedCompiledMatch
