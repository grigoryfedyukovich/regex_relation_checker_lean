module

public import RegexRel.SourceMatch.ConfigStart

@[expose] public section
namespace RegexRel.SourceMatch.Config

open MatchRelG3CliEndpoint (Input Options Format defaultSelection)
open MatchRelG3ConfigFile (Services)
open MatchRelG3RawNfa (NativeConfig)
open MatchCLI (Process)
open MatchRelG3Dispatch (capturedFactory capturedMethods WorkerCalls runConfigured)
open MatchRelG3Orientation (captured)

/-- The pinned CLI's omitted orientation denotes Forward. An explicit Auto
also sends the original subject but has a different selection-cell effect. -/
theorem canonical_selection (opts : Options) :
    opts.selection = defaultSelection ↔
      opts.backend.getD .automata = .automata ∧
      opts.inner.getD .automata = .automata ∧
      opts.orientation.getD .forward = .forward := by
  simp [Options.selection, defaultSelection]

theorem omitted_is_forward :
    ({} : Options).selection = ⟨.automata, .automata, .forward⟩ ∧
      ({orientation := some .auto} : Options).selection ≠ defaultSelection := by
  exact ⟨rfl, by decide⟩

theorem wrappers_initialized :
    capturedFactory.abstraction = #[.automata, .minimized, .derivative, .antimirov, .antichain, .hkc] ∧
      capturedFactory.abstractionBudget = 8 := ⟨rfl, rfl⟩

/-- The wildcard inner field in the Automata arm has no effect. R01 fixes
it to Automata to give this route its canonical representative. -/
theorem automata_wildcard (inner : RegexConfig.InnerBackend) (pattern subject : String) :
    capturedFactory.matchCall ⟨.automata, inner, .forward⟩ pattern subject =
      some ⟨.native .automata, .forward, pattern, subject⟩ := rfl

theorem selected_call (input : Input) (sel : input.options.selection = defaultSelection) :
    capturedFactory.matchCall input.options.selection input.pattern input.subject =
      some ⟨.native .automata, .forward, input.pattern, input.subject⟩ ∧
    capturedMethods.select (.native .automata) = .inheritedNfa ∧
    captured.route .forward = .original := by
  rw [sel]
  exact ⟨rfl, rfl, rfl⟩

theorem forward_no_borrow (available : Bool) (prior : Option α) :
    captured.clear available .forward prior = some prior := rfl

/-- OrientedBackend::match_input forwards the original operands to the
inherited trait method. This even holds when the worker returns none.
There are no well-formedness or allocator hypotheses on the unused reverse
operations, and no reversed temporaries to clean up. -/
theorem dispatch_forward (workers : WorkerCalls C) (input : Input)
    (sel : input.options.selection = defaultSelection) (expr : RustAstAdapter.Expr)
    (g : RustNfaArena.Nfa) (cfg : C) :
    runConfigured workers id input.options.selection input.pattern input.subject expr g cfg =
      (workers.nfa g input.subject cfg).map (fun raw => (none, raw, [])) := by
  rw [sel]
  change (workers.nfa g input.subject cfg).bind (fun raw => some (none, raw, [])) = _
  cases workers.nfa g input.subject cfg <;> rfl

/-- Projection onto the R01 analysis representative. Other selections are
outside this projection (none), not Rust errors or UNKNOWN results. The
continuation receives the arguments in the actual factory's call order. -/
def forward (input : Input) (fs : Services I S) (fmt : Format I S)
    (k : NativeConfig → String → String → α) : Except Process (ByteArray × Option α) :=
  match startup input fs fmt with
  | .error err => .error err
  | .ok (cfg, header) =>
    if input.options.selection = defaultSelection ∧ cfg.alphabet = .ascii then
      let result := (capturedFactory.matchCall input.options.selection input.pattern input.subject).bind
        fun call =>
          if call.backend = .native .automata ∧ call.orientation = .forward ∧
              captured.route call.orientation = .original ∧
              capturedMethods.select call.backend = .inheritedNfa then
            some (k cfg call.pattern call.subject)
          else none
      .ok (header, result)
    else .ok (header, none)

theorem forward_ok (input : Input) (fs : Services I S) (fmt : Format I S)
    (k : NativeConfig → String → String → α) {cfg : NativeConfig} {header : ByteArray}
    (ok : startup input fs fmt = .ok (cfg, header))
    (sel : input.options.selection = defaultSelection) (ascii : cfg.alphabet = .ascii) :
    forward input fs fmt k = .ok (header, some (k cfg input.pattern input.subject)) := by
  unfold forward
  rw [ok, sel]
  simp only [ascii, and_self, ite_true]
  rfl

theorem forward_error (input : Input) (fs : Services I S) (fmt : Format I S)
    (k : NativeConfig → String → String → α) {err : Process}
    (bad : startup input fs fmt = .error err) :
    forward input fs fmt k = .error err := by
  unfold forward
  rw [bad]

theorem forward_error_iff (input : Input) (fs : Services I S) (fmt : Format I S)
    (k : NativeConfig → String → String → α) {err : Process} :
    forward input fs fmt k = .error err ↔ startup input fs fmt = .error err := by
  unfold forward
  cases startup input fs fmt with
  | error => simp
  | ok p => obtain ⟨cfg, header⟩ := p; simp only; split <;> simp

theorem forward_other (input : Input) (fs : Services I S) (fmt : Format I S)
    (k : NativeConfig → String → String → α) {cfg : NativeConfig} {header : ByteArray}
    (ok : startup input fs fmt = .ok (cfg, header))
    (other : ¬ (input.options.selection = defaultSelection ∧ cfg.alphabet = .ascii)) :
    forward input fs fmt k = .ok (header, none) := by
  simp [forward, ok, other]

theorem forward_iff (input : Input) (fs : Services I S) (fmt : Format I S)
    (k : NativeConfig → String → String → α) {header : ByteArray} {out : α} :
    forward input fs fmt k = .ok (header, some out) ↔
      ∃ cfg, startup input fs fmt = .ok (cfg, header) ∧ input.options.selection = defaultSelection ∧
        cfg.alphabet = .ascii ∧ out = k cfg input.pattern input.subject := by
  constructor
  · intro seen
    cases h : startup input fs fmt with
    | error err => rw [forward_error input fs fmt k h] at seen; contradiction
    | ok p =>
      obtain ⟨cfg, bytes⟩ := p
      by_cases route : input.options.selection = defaultSelection ∧ cfg.alphabet = .ascii
      · rw [forward_ok input fs fmt k h route.1 route.2] at seen
        obtain ⟨rfl, eq⟩ := Prod.mk.inj (Except.ok.inj seen)
        exact ⟨cfg, rfl, route.1, route.2, (Option.some.inj eq).symm⟩
      · rw [forward_other input fs fmt k h route] at seen
        cases (Prod.mk.inj (Except.ok.inj seen)).2
  · rintro ⟨cfg, ok, sel, ascii, rfl⟩
    exact forward_ok input fs fmt k ok sel ascii

end RegexRel.SourceMatch.Config
