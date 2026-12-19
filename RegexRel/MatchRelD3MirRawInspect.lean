module

public import RegexRel.MatchRelD3MirRawConstructWorker

@[expose] public section
namespace RegexRel.MatchRelD3MirRawConstruct

open RustResidualMatch (Model antimirov seed run)
open RustResidualAlgebra (Reg)
open RustAntimirovSearch (NormalForm initialForm)
open MatchRelD1MirInit (capturedInit captured_linear_final_tests
  antiInitial antimirov_worker_initial_exact)
open MatchRelD3MemoWalk (TermKey FormMemo)
open MatchRelD2MemoWalk (PrivateMemo)
open MatchSource (Samples clock residualPolls limits)
open RustPublicParsedMatch (sourceWord)

theorem model_observers_ext {K : Type} {a b : Model K}
    (step : a.step = b.step) (accept : a.accept = b.accept) (dead : a.dead = b.dead)
    (meaning : a.language = b.language) : a = b := by
  cases a
  cases b
  cases step
  cases accept
  cases dead
  cases meaning
  rfl

/-- The captured final test calls LinearForm::nullable; the after-step
early exit calls LinearForm::is_empty on the installed form. -/
def inspectedModel : Model NormalForm where
  step := antimirov.step
  accept := fun form => MatchRelD1MirInit.linearNullable capturedInit form.val
  dead := fun form => MatchRelD1MirInit.linearDead form.val
  language := antimirov.language
  accepts := fun form => by
    rw [(captured_linear_final_tests form).1]
    exact antimirov.accepts form
  rejects := fun form => by
    rw [(captured_linear_final_tests form).2]
    exact antimirov.rejects form
  consumes := antimirov.consumes

theorem inspected_model_eq : inspectedModel = antimirov :=
  model_observers_ext rfl (funext fun form => (captured_linear_final_tests form).1)
    (funext fun form => (captured_linear_final_tests form).2) rfl

def inspectedMemo (hash : TermKey → UInt64) : PrivateMemo inspectedModel FormMemo where
  Valid := (checkedMemo hash).Valid
  resolve := (checkedMemo hash).resolve
  exact := (checkedMemo hash).exact

def rawWorkerWithInspectors (hash : TermKey → UInt64) (r : Reg) (normal : r.Normal) (input : String)
    (cfg : MatchRelD3MirAntimirov.Config) (samples : Samples) :
    Except MatchRelD3MirAntimirov.Fault MatchReport.RawResult :=
  (MatchRelD3MirAntimirov.walkImage inspectedModel (inspectedMemo hash)
      MatchRelD3MirAntimirov.captured cfg samples (sourceWord input) (antiInitial r normal) [] 0).map
    fun out => MatchRelD3MirAntimirov.packRaw MatchRelD3MirAntimirov.captured input
      (clock samples out.polls) out.report

theorem raw_worker_with_inspectors_exact (hash : TermKey → UInt64) (r : Reg) (normal : r.Normal)
    (input : String) (cfg : MatchRelD3MirAntimirov.Config) (samples : Samples)
    (width : (sourceWord input).length ≤ cfg.wordMax) :
    let model := run antimirov (limits cfg.cap cfg.deadline samples) (initialForm r normal) (sourceWord input)
    rawWorkerWithInspectors hash r normal input cfg samples =
      .ok (MatchOrient.residualRaw input (clock samples (residualPolls model)) model) := by
  let start := initialForm r normal
  have valid : (inspectedMemo hash).Valid [] := by intro entry found; cases found
  have room : (seed start).generated + (sourceWord input).length ≤ cfg.wordMax := by
    simpa only [seed,Nat.zero_add] using width
  have good : RustResidualMatch.Good inspectedModel (seed start) :=
    RustResidualMatch.start_good inspectedModel start
  obtain ⟨memo,ran,_⟩ := MatchRelD3MirAntimirov.captured_walk_exact inspectedModel
    (inspectedMemo hash) cfg samples (sourceWord input) (seed start) [] start good rfl valid room
  unfold rawWorkerWithInspectors
  rw [antimirov_worker_initial_exact]
  change (MatchRelD3MirAntimirov.walkImage inspectedModel (inspectedMemo hash)
      MatchRelD3MirAntimirov.captured cfg samples (sourceWord input) (seed start) [] (seed start).generated).map _ = _
  rw [ran]
  change Except.ok (MatchRelD3MirAntimirov.packRaw MatchRelD3MirAntimirov.captured input _ _) = _
  rw [MatchRelD3MirAntimirov.captured_raw_exact,inspected_model_eq]
  rfl

/-- The projected facade remains identical once the decoded tree
constructors and decoded form inspectors are selected. -/
theorem raw_worker_matches_captured_facade (hash : TermKey → UInt64) (expr : RustAstAdapter.Expr)
    (graph : RustNfaArena.Nfa) (input : String) (cfg : MatchRelD3MirAntimirov.Config)
    (samples : Samples) (width : (sourceWord input).length ≤ cfg.wordMax) :
    rawWorkerWithInspectors hash (Reg.fromExpr expr) (Reg.fromExpr_normal expr) input cfg samples =
      MatchRelD3MirAntimirov.matchInput MatchRelD3MirAntimirov.captured hash () expr graph input cfg samples :=
  (raw_worker_with_inspectors_exact hash (Reg.fromExpr expr) (Reg.fromExpr_normal expr)
    input cfg samples width).trans
    (MatchRelD3MirAntimirov.captured_match_input_exact hash expr graph input cfg samples width).symm

end RegexRel.MatchRelD3MirRawConstruct
