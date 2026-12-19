module

public import RegexRel.MatchRelG3CliEndpointRelease

@[expose] public section
namespace RegexRel.MatchRelG3CliInnerAliases

open RegexConfig (Backend InnerBackend Selection)
open RustAstAdapter (Expr CheckedSet)
open RustNfaArena (Nfa)
open MatchRelG3Dispatch (WorkerCalls capturedFactory capturedMethods captured_match_fields runConfigured)
open MatchRelG3Measured (Hashes)
open MatchRelG3Analyze (contract captured_analyzer_refines)
open MatchRelG3Analyzed (invocation)
open MatchRelG3Integrated (analyze base process)
open MatchConfig (Job Checked)
open MatchOrient (Run mode)
open MatchSource (Samples)

def canonical (selection : Selection) : Selection := { selection with inner := .automata }

/-- The native factory ignores the option on all eight outer native arms.
The abstraction arm can construct distinct objects, so the equality is
deliberately restricted here to native factory operands. -/
theorem nonabstraction_factory (backend : Backend) (other : InnerBackend)
    (native : backend ≠ .abstraction) :
    capturedFactory.backend backend other = capturedFactory.backend backend .automata := by
  cases backend <;> first | rfl | exact False.elim (native rfl)

theorem method_inner (backend : Backend) (a b : InnerBackend) :
    capturedMethods.select (MatchOrient.select backend a) =
      capturedMethods.select (MatchOrient.select backend b) := by
  cases backend <;> rfl

/-- On the abstraction arm the object changes but its unary implementation
does not inspect the inner engine. This congruence follows the decoded
wrapper even on modeled failure paths or missing transpose results. -/
theorem configured_inner (w : WorkerCalls C) (cloneLabel : CheckedSet → CheckedSet)
    (sel : Selection) (other : InnerBackend) (pattern subject : String) (expr : Expr)
    (graph : Nfa) (config : C) :
    runConfigured w cloneLabel { sel with inner := other } pattern subject expr graph config =
      runConfigured w cloneLabel sel pattern subject expr graph config := by
  simp only [runConfigured, captured_match_fields, Option.bind_eq_bind, Option.bind_some,
    MatchRelG3Orientation.Image.run, MatchRelG3Orientation.forwardCalls,
    MatchRelG3Dispatch.MethodTable.dispatch, method_inner sel.backend other sel.inner]

theorem report_inner (h : Hashes) (j : Job) (u : Run) (samples : Samples)
    (sel : Selection) (other : InnerBackend) (g : Nfa) (subject : String) (raw : MatchReport.RawResult)
    (cfg : MatchCLI.Request) (parse build : Nat) :
    (base h j.rs u samples).report g subject raw cfg parse build { sel with inner := other } =
      (base h j.rs u samples).report g subject raw cfg parse build sel := by
  simp only [base, MatchRelG3Measured.assembled, MatchRelG3Assemble.services,
    MatchRelA4BaseReport.captured_report_with_base_refines]

/-- Full reply equality includes successful verdicts and witnesses,
unsupported diagnostics, syntax/internal errors, and unavailable outcomes. -/
theorem analyze_inner (h : Hashes) (j : Job) (cfg : Checked) (u : Run)
    (samples : Samples) (sel : Selection) (other : InnerBackend) :
    analyze h j cfg { sel with inner := other } u samples = analyze h j cfg sel u samples := by
  let service := base h j.rs u samples
  let calls := MatchRelG3Lift.lift service MatchRelB2MirClassRefine.classAlt u.t
  have dispatch : ∀ tree graph subject request,
      service.dispatch { sel with inner := other } tree graph subject request =
        service.dispatch sel tree graph subject request := by
    intro tree graph subject request
    change MatchRelG3Measured.choose _ { sel with inner := other } tree graph subject request =
      MatchRelG3Measured.choose _ sel tree graph subject request
    unfold MatchRelG3Measured.choose
    rw [configured_inner]
  have report : ∀ g subject raw q parse build,
      service.report g subject raw q parse build { sel with inner := other } =
        service.report g subject raw q parse build sel := report_inner h j u samples sel other
  change MatchRelG3Lift.observe u.t.renderingMs
    (MatchRelG3Analyze.run MatchRelG3Analyze.captured calls (invocation j cfg { sel with inner := other })) =
    MatchRelG3Lift.observe u.t.renderingMs
    (MatchRelG3Analyze.run MatchRelG3Analyze.captured calls (invocation j cfg sel))
  rw [captured_analyzer_refines, captured_analyzer_refines]
  simp only [contract, invocation, calls, MatchRelG3Lift.lift, dispatch, report]

theorem metadata_inner (sel : Selection) (other : InnerBackend) (request : MatchCLI.Request) :
    MatchRelG3Measured.metadata { sel with inner := other } request =
      MatchRelG3Measured.metadata sel request := rfl

/-- Byte-exact equality of both channels and the CI exit code, for either
formatter, arbitrary decoded jobs and all measured executions. -/
theorem process_inner (h : Hashes) (ext : RegexConfig.Error → String) (j : Job)
    (u : Run) (samples : Samples) (sel : Selection) (other : InnerBackend)
    (json : Bool) (old : Nat) (argv : List String) :
    process h ext j { sel with inner := other } u samples json old argv =
      process h ext j sel u samples json old argv := by
  have same : (fun cfg => analyze h j cfg { sel with inner := other } u samples) =
      (fun cfg => analyze h j cfg sel u samples) :=
    funext fun cfg => analyze_inner h j cfg u samples sel other
  unfold process MatchRelG3CliControl.executableMatchReply
  rw [same]

theorem canonical_process (h : Hashes) (ext : RegexConfig.Error → String) (j : Job)
    (u : Run) (samples : Samples) (sel : Selection) (json : Bool) (old : Nat) (argv : List String) :
    process h ext j sel u samples json old argv = process h ext j (canonical sel) u samples json old argv :=
  (process_inner h ext j u samples sel .automata json old argv).symm

end RegexRel.MatchRelG3CliInnerAliases
