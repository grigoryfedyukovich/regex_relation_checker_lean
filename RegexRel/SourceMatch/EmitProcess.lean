module

public import RegexRel.SourceMatch.EmitRun

@[expose] public section
namespace RegexRel.SourceMatch.Emit

open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Input Format defaultRule)
open MatchRelG3ConfigFile (Services)
open MatchRelG3CliControl (AnalysisError RunError captured executableMatchReply
  executable_match_process jsonOutput textOutput)
open MatchCLI (Reply Process utf)

theorem run_exact (input : Input) (fs : Services I S) (fmt : Format I S)
    (analyze : Analyze) (render : Render) (args : List String) :
    observe (run good input fs fmt analyze render args) =
      match Config.startup input fs fmt with
      | .error err => some err
      | .ok (cfg, head) => do
        match ← analyze cfg with
        | .error err => return captured.finish head (.error (captured.analysisError args err))
        | .ok reply =>
          match ← render reply with
          | .error err => return captured.finish head (.error err)
          | .ok bytes => return ⟨status cfg input.options.rule (MatchCLI.status reply),
              head ++ bytes, ByteArray.empty⟩ := by
  unfold run program
  cases start : Config.startup input fs fmt with
  | error err =>
    rw [observe_reject, ← (error_empty start).1]
  | ok pair =>
    obtain ⟨cfg, head⟩ := pair
    simp only [observe_before start, dispatch, observe_analyze]
    cases analyze cfg with
    | none => rfl
    | some result =>
      cases result with
      | error e =>
        simp only [observe_diagnostic, Option.map_some, attach, Site.channel,
          MatchRelG3CliControl.captured_renderer_failure, ByteArray.append_empty]
        rfl
      | ok reply =>
        simp only [rendering, observe_render, Option.bind_eq_bind, Option.bind_some]
        cases render reply with
        | none => rfl
        | some rendered =>
          cases rendered with
          | error e =>
            simp only [observe_failed, Option.map_some, attach, Site.channel,
              MatchRelG3CliControl.captured_renderer_failure, ByteArray.append_empty]
            rfl
          | ok bytes =>
            simp only [observe_publish]
            rfl

variable (input : Input) (fs : Services I S) (fmt : Format I S)
    (analyze : Analyze) (render : Render) (args : List String)
    {cfg : NativeConfig} {head : ByteArray} {reply : Reply} {bytes : ByteArray}

theorem run_ok
    (start : Config.startup input fs fmt = .ok (cfg, head))
    (ha : analyze cfg = some (.ok reply)) (hr : render reply = some (.ok bytes)) :
    observe (run good input fs fmt analyze render args) =
      some ⟨status cfg input.options.rule (MatchCLI.status reply), head ++ bytes, ByteArray.empty⟩ := by
  rw [run_exact, start]
  simp only [ha, hr, Option.bind_eq_bind, Option.bind_some]
  rfl

theorem run_startup_error {err : Process}
    (start : Config.startup input fs fmt = .error err) :
    observe (run good input fs fmt analyze render args) = some err := by
  rw [run_exact, start]

theorem run_analysis_error {err : AnalysisError}
    (start : Config.startup input fs fmt = .ok (cfg, head))
    (ha : analyze cfg = some (.error err)) :
    observe (run good input fs fmt analyze render args) =
      some (captured.finish head (.error (captured.analysisError args err))) := by
  rw [run_exact, start]
  simp only [ha]
  rfl

theorem run_render_error {err : RunError}
    (start : Config.startup input fs fmt = .ok (cfg, head))
    (ha : analyze cfg = some (.ok reply)) (hr : render reply = some (.error err)) :
    observe (run good input fs fmt analyze render args) =
      some (captured.finish head (.error err)) := by
  rw [run_exact, start]
  simp only [ha, hr, Option.bind_eq_bind, Option.bind_some]
  rfl

theorem run_executable (states edges : Nat)
    (analyze' : MatchConfig.Checked → Option (Except AnalysisError Reply)) (old : Nat)
    (ha : ∀ cfg c head, Config.startup input fs fmt = .ok (cfg, head) →
      input.startup fs fmt states edges = .ok (c, head) → analyze cfg = analyze' c)
    (hr : ∀ r, render r =
      if input.options.json then
        jsonOutput MatchRelA4CliJson.modelPretty input.options.selection.backend
          (MatchOrient.mode input.options.selection.orientation) r old
      else (textOutput input.options.stats r old).map Except.ok) :
    observe (run good input fs fmt analyze render args) =
      executableMatchReply (input.errorText fs fmt) (input.job fs states edges)
        input.options.json input.options.selection old MatchRelA4CliJson.modelPretty analyze' args := by
  rw [run_exact, executableMatchReply, executable_match_process, ← input.startup_exact,
    Config.startup_exact input fs fmt states edges]
  cases h : input.startup fs fmt states edges with
  | error => rfl
  | ok pair =>
    obtain ⟨c, head⟩ := pair
    have st : Config.startup input fs fmt = .ok (Config.native c.val, head) := by
      rw [Config.startup_exact input fs fmt states edges, h]
      rfl
    simp only [Except.map, ha _ c head st h, hr, status_checked, Input.job]
    cases analyze' c with
    | none => rfl
    | some result =>
      cases result with
      | error => rfl
      | ok reply =>
        simp only [Option.bind_eq_bind, Option.bind_some]
        cases input.options.json <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · cases (textOutput input.options.stats reply old).map (Except.ok (ε := RunError)) with
          | none => rfl
          | some rendered => cases rendered <;> rfl
        · cases jsonOutput MatchRelA4CliJson.modelPretty input.options.selection.backend
              (MatchOrient.mode input.options.selection.orientation) reply old with
          | none => rfl
          | some rendered => cases rendered <;> rfl

end RegexRel.SourceMatch.Emit
