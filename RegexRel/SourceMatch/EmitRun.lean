module

public import RegexRel.SourceMatch.EmitTrace
public import RegexRel.SourceMatch.TextOutDiagnostics

@[expose] public section
namespace RegexRel.SourceMatch.Emit

open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Input Format defaultRule)
open MatchRelG3ConfigFile (Services)
open MatchRelG3CliControl (AnalysisError RunError captured)
open MatchCLI (Reply Process utf)

abbrev Analyze := NativeConfig → Option (Except AnalysisError Reply)
abbrev Render := Reply → Option (Except RunError ByteArray)

/-- main bb17–bb21. Error paths leave policy_fails uncalled. -/
def reject (code : UInt8) (bytes : ByteArray) : Script :=
  .step (.write .diagnostic bytes) fun _ => .exit code

def failed (e : RunError) : Script := reject e.code (utf (e.message ++ ['\n']))

def diagnostic (args : List String) (e : AnalysisError) : Script :=
  match e with
  | .internal _ => .step .debugArgs fun _ => failed (TextOut.diagnosticError args e)
  | .frontend _ => failed (TextOut.diagnosticError args e)

/-- Text and pretty JSON renderers supply the whole print or println
frame including any newline. CI policy is downstream of that call. -/
def publish (input : Input) (cfg : NativeConfig) (reply : Reply) (bytes : ByteArray) : Script :=
  .step (.write (body input.options.json) bytes) fun _ =>
    .step (.policy (input.options.rule.getD defaultRule) (MatchCLI.status reply)) fun _ =>
      .exit (status cfg input.options.rule (MatchCLI.status reply))

def rendering (input : Input) (cfg : NativeConfig) (render : Render) (reply : Reply) : Script :=
  .step (.render input.options.json) fun _ =>
    match render reply with
    | none => .unavailable
    | some (.error e) => failed e
    | some (.ok bytes) => publish input cfg reply bytes

def dispatch (input : Input) (cfg : NativeConfig) (analyze : Analyze) (render : Render)
    (args : List String) : Script :=
  .step .analyze fun _ =>
    match analyze cfg with
    | none => .unavailable
    | some (.error e) => diagnostic args e
    | some (.ok reply) => rendering input cfg render reply

def before (enabled : Bool) (head : ByteArray) (next : Unit → Script) : Script :=
  if enabled then .step (.write .header head) next else next ()

def program (input : Input) (fs : Services I S) (fmt : Format I S)
    (analyze : Analyze) (render : Render) (args : List String) : Script :=
  match Config.startup input fs fmt with
  | .error e => reject e.code e.err
  | .ok (cfg, head) =>
    before input.options.printConfig head fun _ => dispatch input cfg analyze render args

def run (io : Service) (input : Input) (fs : Services I S) (fmt : Format I S)
    (analyze : Analyze) (render : Render) (args : List String) : Trace :=
  play io (program input fs fmt analyze render args)

theorem no_header {input : Input} {fs : Services I S} {fmt : Format I S}
    {cfg : NativeConfig} {head : ByteArray}
    (start : Config.startup input fs fmt = .ok (cfg, head))
    (off : input.options.printConfig = false) : head = ByteArray.empty := by
  have eq := ((Config.startup_ok input fs fmt).mp start).2
  rw [off] at eq
  exact (Except.ok.inj (show Except.ok ByteArray.empty = (Except.ok head : Except Process ByteArray)
    from eq)).symm

theorem error_empty {input : Input} {fs : Services I S} {fmt : Format I S}
    {e : Process} (h : Config.startup input fs fmt = .error e) :
    e.out = ByteArray.empty ∧ (e.code = 2 ∨ e.code = 3) := by
  rcases (Config.startup_error_iff input fs fmt).mp h with
    ⟨err, _, rfl⟩ | ⟨v, _, failed⟩
  · exact ⟨rfl, Or.inl rfl⟩
  · rw [MatchRelG3Config.executable_display_eq, MatchConfig.display_error] at failed
    rw [failed.2.2]
    exact ⟨rfl, Or.inr rfl⟩

theorem observe_exit (io : Service) (code : UInt8) :
    observe (play io (.exit code)) = some ⟨code, .empty, .empty⟩ := rfl

theorem observe_unavailable (io : Service) : observe (play io .unavailable) = none := rfl

def attach (site : Site) (bs : ByteArray) (p : Process) : Process :=
  match site.channel with
  | .stdout => ⟨p.code, bs ++ p.out, p.err⟩
  | .stderr => ⟨p.code, p.out, bs ++ p.err⟩

theorem observe_write (site : Site) (frame : ByteArray) (k : Unit → Script) :
    observe (play good (.step (.write site frame) k)) =
      (observe (play good (k ()))).map (attach site frame) := by
  rw [step_good]
  cases h : play good (k ()) with
  | mk events stop =>
    cases stop <;> cases site <;> rfl

theorem observe_analyze (k : Unit → Script) :
    observe (play good (.step .analyze k)) = observe (play good (k ())) := rfl

theorem observe_render (json : Bool) (k : Unit → Script) :
    observe (play good (.step (.render json) k)) = observe (play good (k ())) := rfl

theorem observe_debug (k : Unit → Script) :
    observe (play good (.step .debugArgs k)) = observe (play good (k ())) := rfl

theorem observe_policy (r : MatchCLI.Rule) (v : MatchCLI.Status) (k : Unit → Script) :
    observe (play good (.step (.policy r v) k)) = observe (play good (k ())) := rfl

theorem observe_reject (code : UInt8) (err : ByteArray) :
    observe (play good (reject code err)) = some ⟨code, .empty, err⟩ := by
  simp only [reject, observe_write, observe_exit, Option.map_some, attach, Site.channel,
    ByteArray.append_empty]

theorem observe_failed (e : RunError) :
    observe (play good (failed e)) = some (captured.finish .empty (.error e)) :=
  observe_reject _ _

theorem observe_diagnostic (args : List String) (e : AnalysisError) :
    observe (play good (diagnostic args e)) =
      some (captured.finish .empty (.error (captured.analysisError args e))) := by
  cases e <;> simp only [diagnostic, observe_debug, observe_failed, TextOut.diagnosticError_exact]

theorem observe_publish (input : Input) (cfg : NativeConfig) (reply : Reply) (bytes : ByteArray) :
    observe (play good (publish input cfg reply bytes)) =
      some ⟨status cfg input.options.rule (MatchCLI.status reply), bytes, .empty⟩ := by
  simp only [publish, observe_write, observe_policy, observe_exit, Option.map_some,
    attach, body_stdout, ByteArray.append_empty]

theorem observe_before {input : Input} {fs : Services I S} {fmt : Format I S}
    {cfg : NativeConfig} {head : ByteArray}
    (start : Config.startup input fs fmt = .ok (cfg, head)) (k : Unit → Script) :
    observe (play good (before input.options.printConfig head k)) =
      (observe (play good (k ()))).map (attach .header head) := by
  cases h : input.options.printConfig
  · rw [no_header start h]
    simp only [before, Bool.false_eq_true, ↓reduceIte]
    cases observe (play good (k ())) <;> simp [attach, Site.channel]
  · exact observe_write _ _ _

end RegexRel.SourceMatch.Emit
