module

public import RegexRel.SourceMatch.OrientBuiltin
public import RegexRel.SourceMatch.OrientPin

/-!
The outer selection controls both the method and the advertised report
metadata. Alias transport applies before and after the pin gate and on
every exceptional branch. No acceptance, space or time premise is needed.
-/

@[expose] public section

namespace RegexRel.SourceMatch.Orient

open MatchRelA4BaseReport (invocationRuntime pinned_assumptions_exact)
open MatchRelA4Unsupported (requestSettings runUnsupported pinnedUnsupported FrontendError)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3Analyze (captured_analyzer_refines contract)
open RustNfaArena (Resources)
open MatchCLI (Request)
open RegexConfig (Selection InnerBackend)
open Builtin (services)

theorem runtime_invocation (sel : Selection) (q : Request) :
    runtime sel q =
      invocationRuntime (requestSettings q) sel.backend (MatchOrient.mode sel.orientation) := by
  rw [runtime_eq]
  simp only [MatchRelG3Measured.metadata, pinned_assumptions_exact]
  rfl

/-- No wrapper method has run when the parser reports Unsupported. Its
metadata getters still read the captured object and the empty cell. -/
theorem unsupported_metadata (sel : Selection) (q : Request) (s label : String)
    (e : FrontendError) (ms : Nat) :
    (MatchRelG3Dispatch.capturedFactory.matchCall sel q.pattern s).bind
      (fun obj => runUnsupported pinnedUnsupported
        (getters obj.backend obj.orientation none q) label e (requestSettings q) ms) =
      runUnsupported pinnedUnsupported
        (invocationRuntime (requestSettings q) sel.backend (MatchOrient.mode sel.orientation))
        label e (requestSettings q) ms := by
  rw [MatchRelG3Dispatch.captured_match_fields, Option.bind_some, ← runtime_invocation]
  rfl

theorem run_inner (rs : Resources) (t : Public.Time) (cfg : NativeConfig)
    (sel : Selection) (other : InnerBackend) (pattern s : String) :
    Builtin.run rs t cfg {sel with inner := other} pattern s = Builtin.run rs t cfg sel pattern s := by
  simp only [Builtin.run, captured_analyzer_refines, contract, services, dispatch_inner,
    MatchRelA4BaseReport.captured_report_with_base_refines]

theorem analyze_inner (files : BuiltinPin.Files) (rs : Resources) (t : Public.Time)
    (cfg : NativeConfig) (sel : Selection) (other : InnerBackend) (pattern s : String) :
    Builtin.analyze files rs t cfg {sel with inner := other} pattern s =
      Builtin.analyze files rs t cfg sel pattern s := by
  cases pin : BuiltinPin.load files with
  | none => rw [Builtin.refuses pin, Builtin.refuses pin]
  | some _ => rw [Builtin.program pin, Builtin.program pin, run_inner]

/-- The metadata triple determines the complete source analysis for
fixed input, settings and samples, up to the abstraction inner. -/
theorem analysis_alias (files : BuiltinPin.Files) (rs : Resources) (t : Public.Time)
    (cfg : NativeConfig) (a b : Selection) (pattern s : String)
    (same :
      let x := runtime a (cfg.request pattern s)
      let y := runtime b (cfg.request pattern s)
      (x.name, x.orientation, x.witnessOrder) = (y.name, y.orientation, y.witnessOrder)) :
    Builtin.analyze files rs t cfg a pattern s = Builtin.analyze files rs t cfg b pattern s := by
  obtain ⟨outer,orientation⟩ :=
    (runtime_alias a b (cfg.request pattern s) (cfg.request pattern s)).mp same
  have eq : a = {b with inner := a.inner} := by
    cases a; cases b
    exact Selection.mk.injEq .. |>.mpr ⟨outer,rfl,orientation⟩
  exact (congrArg (fun sel => Builtin.analyze files rs t cfg sel pattern s) eq).trans
    (analyze_inner files rs t cfg b a.inner pattern s)

end RegexRel.SourceMatch.Orient
