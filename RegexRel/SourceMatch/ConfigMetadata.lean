module

public import RegexRel.SourceMatch.Config
public import RegexRel.MatchRelA4BaseReportRuntime

@[expose] public section
namespace RegexRel.SourceMatch.Config

open MatchRelG3CliEndpoint (Input Format defaultSelection)
open MatchRelG3ConfigFile (Services)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3Dispatch (WorkerCalls runConfigured)
open MatchRelA4BaseReport (Runtime Value invocationRuntime assumptionStrings runBase pinnedBase)
open MatchRelA4MatchReport (BaseArguments)
open MatchOrient (Mode mode)
open RustAstAdapter (Expr)
open RustNfaArena (Nfa)
open MatchReport (RawResult)

/-- The pinned automata impl supplies the first two strings directly.
The orientation, selection and witness order come from the trait defaults.
The version here is the constant in pin.mir, after env! expansion. -/
def automataRuntime (cfg : NativeConfig) : Runtime :=
  ⟨id, id, 0, "in_process_automata", "0.1.2", "forward", .absent,
    "shortest_codepoint_length_then_lowest_scalar_value",
    .strings (assumptionStrings cfg.settings), true⟩

/-- OrientedBackend delegates name and version. It clones the contents of
its own selection RefCell, independently of the inner backend. Observe
the Auto witness comparison even though Forward does not need that call. -/
def wrapperRuntime (inner : Runtime) (reverseOrder : String) (orientation : Mode)
    (selection : Option Value) : Runtime :=
  {inner with
    orientation := match orientation with
      | .forward => inner.orientation
      | .reversed => "reversed"
      | .auto => "auto"
    selection := selection.getD .absent
    witnessOrder := match orientation with
      | .forward => inner.witnessOrder
      | .reversed => reverseOrder
      | .auto => if inner.witnessOrder = reverseOrder then inner.witnessOrder
          else "shortest_codepoint_length_then_orientation_specific_tie_break"}

/-- AutomataBackend::reversed_witness_order delegates to witness_order. -/
def orientedRuntime (cfg : NativeConfig) (orientation : Mode) (selection : Option Value) : Runtime :=
  let inner := automataRuntime cfg
  wrapperRuntime inner inner.witnessOrder orientation selection

theorem direct_metadata (cfg : NativeConfig) :
    automataRuntime cfg = invocationRuntime cfg.settings .automata .forward := rfl

theorem wrapper_delegation (inner : Runtime) (reverseOrder : String) (cell : Option Value) :
    let r := wrapperRuntime inner reverseOrder .forward cell
    r.name = inner.name ∧ r.version = inner.version ∧ r.orientation = inner.orientation ∧
      r.witnessOrder = inner.witnessOrder ∧ r.selection = cell.getD .absent :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Fresh wrapper metadata used by both a parser-unsupported report and
the ordinary report. The worker lemma below proves that an ordinary
Match call leaves the fresh cell unchanged. -/
theorem forward_metadata (input : Input) (cfg : NativeConfig)
    (sel : input.options.selection = defaultSelection) :
    orientedRuntime cfg (mode input.options.selection.orientation) none =
      invocationRuntime cfg.settings .automata .forward := by
  rw [sel]
  exact direct_metadata cfg

theorem forward_base (input : Input) (cfg : NativeConfig)
    (sel : input.options.selection = defaultSelection)
    (args : BaseArguments MatchJSON.Settings Nat B) :
    runBase pinnedBase (orientedRuntime cfg (mode input.options.selection.orientation) none) args =
      runBase pinnedBase (invocationRuntime cfg.settings .automata .forward) args := by
  rw [forward_metadata input cfg sel]

theorem post_dispatch_metadata (workers : WorkerCalls NativeConfig) (input : Input)
    (sel : input.options.selection = defaultSelection) (expr : Expr) (g : Nfa) (cfg : NativeConfig)
    {cell raw drops}
    (dispatched : runConfigured workers id input.options.selection input.pattern input.subject expr g cfg =
      some (cell, raw, drops)) :
    cell = none ∧ drops = [] ∧ workers.nfa g input.subject cfg = some raw ∧
      ∀ encode : Unit → Value, orientedRuntime cfg (mode input.options.selection.orientation) (cell.map encode) =
        invocationRuntime cfg.settings .automata .forward := by
  rw [dispatch_forward workers input sel] at dispatched
  cases worker : workers.nfa g input.subject cfg with
  | none => rw [worker] at dispatched; contradiction
  | some out =>
    rw [worker] at dispatched
    cases Option.some.inj dispatched
    exact ⟨rfl, rfl, rfl, fun _ => forward_metadata input cfg sel⟩

/-- The worker call in the configured analyzer. The orientation machine's
postcondition above accounts for the two projected fields. -/
def configuredDispatch (workers : WorkerCalls NativeConfig) (input : Input) (exprOf : E → Expr) :
    Runtime → E → Nfa → String → NativeConfig → Option RawResult :=
  fun _ expression graph subject cfg =>
    (runConfigured workers id input.options.selection input.pattern subject (exprOf expression) graph cfg).map
      (fun result => result.2.1)

theorem configured_dispatch_eq (workers : WorkerCalls NativeConfig) (input : Input)
    (sel : input.options.selection = defaultSelection) (exprOf : E → Expr) :
    configuredDispatch workers input exprOf = fun _ _ g s cfg => workers.nfa g s cfg := by
  funext runtime expression g s cfg
  unfold configuredDispatch
  rw [sel]
  change ((workers.nfa g s cfg).bind (fun raw => some (none, raw, [])) :
    Option (Option Unit × RawResult × List MatchRelG3Orientation.Cleanup)).map (·.2.1) = _
  cases workers.nfa g s cfg <;> rfl

/-- In the captured analyzer, replacing the configured worker by the direct
NFA worker and the forward wrapper's report methods by the Automata methods
preserves all outcomes, including parser exits and validator residuals.
Remaining calls are parametric in their actual runtime arguments. -/
theorem forward_analyzer (input : Input) (cfg : NativeConfig)
    (sel : input.options.selection = defaultSelection)
    (workers : WorkerCalls NativeConfig) (exprOf : E → Expr)
    (calls : MatchRelG3Analyze.Calls NativeConfig Runtime T D F E Nfa RawResult R X) :
    MatchRelG3Analyze.run MatchRelG3Analyze.captured
      {calls with dispatch := configuredDispatch workers input exprOf}
      ⟨input.pattern, input.subject, cfg,
        orientedRuntime cfg (mode input.options.selection.orientation) none⟩ =
    MatchRelG3Analyze.contract
      {calls with dispatch := fun _ _ g s c => workers.nfa g s c}
      ⟨input.pattern, input.subject, cfg, invocationRuntime cfg.settings .automata .forward⟩ := by
  rw [configured_dispatch_eq workers input sel, forward_metadata input cfg sel]
  exact MatchRelG3Analyze.captured_analyzer_refines ..

theorem executable_startup (input : Input) (fs : Services I S) (fmt : Format I S)
    (stateSlots edgeSlots : Nat) :
    startup input fs fmt = (MatchRelG3Config.executableStartup
      (input.errorText fs fmt) (input.job fs stateSlots edgeSlots)).map
      (fun pair => (native pair.1.val, pair.2)) := by
  rw [startup_exact input fs fmt stateSlots edgeSlots, input.startup_exact,
    MatchRelG3Config.executable_startup_eq]

/-- Raw library admission has no file, validation, or printing branch.
The native record passes unchanged even when no validated startup could
produce it. This statement does not assume that parse or execution succeeds. -/
theorem direct_entry (calls : MatchRelG3Analyze.Calls NativeConfig RustPublicRoutes.Backend
    T D F E G O R X) (cfg : NativeConfig) (pattern subject : String) :
    MatchRelG3ApiEntry.analyzeDefault calls pattern subject cfg =
      MatchRelG3Analyze.contract calls ⟨pattern, subject, cfg, .native .automata⟩ :=
  MatchRelG3ApiEntry.default_api_contract ..

end RegexRel.SourceMatch.Config
