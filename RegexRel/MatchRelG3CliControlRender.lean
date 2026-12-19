module

public import RegexRel.MatchRelG3CliControlRefine
public import RegexRel.MatchRelA4CliJson
public import RegexRel.MatchRelA4CliDraft

@[expose] public section
namespace RegexRel.MatchRelG3CliControl

open MatchJSON (lit sum)
open MatchCLI (CI Reply Process elapsed)
open MatchConfig (Job Checked)
open MatchOrient (Mode)

/-- Only the renderer's emitted bytes are used here. The CLI continuation
computes the real CI status from the validated configuration and verdict. -/
def rendererCI : CI := ⟨.never, 1, by decide, by decide⟩

def textOutput (stats : Bool) (reply : Reply) (oldRendering : Nat) : Option ByteArray :=
  (MatchRelA4CliDraft.textProcess stats rendererCI reply
    (sum (MatchText.metrics reply).2.1 oldRendering)).map Process.out

def projectJson (outcome : Except MatchRelA4CliJson.Failure Process) :
    Option (Except RunError ByteArray) :=
  match outcome with
  | .ok process => some (.ok process.out)
  | .error err => err.internalMessage.map fun (code, message) => .error ⟨code, lit message⟩

theorem project_json_failures (detail key : String) :
    projectJson (.error (.serialization detail)) =
      some (.error ⟨3, lit ("internal error while rendering JSON: " ++ detail)⟩) ∧
    projectJson (.error (.missingField key)) =
      some (.error ⟨3, lit ("internal error while finalizing JSON timing field \"" ++ key ++ "\"")⟩) ∧
    projectJson (.error .timingOverflow) = none := ⟨rfl, rfl, rfl⟩

def jsonOutput (pretty : MatchRelA4CliJson.PrettyCall) (backend : RegexConfig.Backend) (mode : Mode)
    (reply : Reply) (oldRendering : Nat) : Option (Except RunError ByteArray) :=
  projectJson (MatchRelA4CliJson.runJson MatchRelA4CliJson.pinnedJson pretty
    (MatchRelA4CliJson.capturedSerde backend mode reply oldRendering
      (sum (MatchText.metrics reply).2.1 oldRendering)) rendererCI)

theorem text_output_exact (stats : Bool) (reply : Reply) (oldRendering : Nat) :
    textOutput stats reply oldRendering =
      if elapsed (.result reply) < 2 ^ 128 then some (MatchText.bytes stats reply) else none := by
  rw [textOutput, MatchRelA4CliDraft.pinned_match_text_process, MatchText.runText]
  split <;> rfl

theorem json_output_exact (backend : RegexConfig.Backend) (mode : Mode) (reply : Reply) (oldRendering : Nat) :
    jsonOutput MatchRelA4CliJson.modelPretty backend mode reply oldRendering =
      if elapsed (.result reply) < 2 ^ 128 then
        some (.ok (MatchRelF3.jsonBytes backend mode reply)) else none := by
  rw [jsonOutput, MatchRelA4CliJson.model_serde_json_exact]
  split <;> rfl

def executableMatchReply (ext : RegexConfig.Error → String) (job : Job) (json : Bool)
    (selection : RegexConfig.Selection) (oldRendering : Nat)
    (pretty : MatchRelA4CliJson.PrettyCall) (analyze : Checked → Option (Except AnalysisError Reply))
    (debugArgs : List String) : Option Process :=
  executableMatch ext job json analyze (fun stats reply => textOutput stats reply oldRendering)
    (fun reply => jsonOutput pretty selection.backend (MatchOrient.mode selection.orientation) reply oldRendering)
    MatchCLI.status debugArgs

theorem executable_reply_process {ext : RegexConfig.Error → String} {job : Job} (json : Bool)
    (selection : RegexConfig.Selection) (oldRendering : Nat)
    (analyze : Checked → Option (Except AnalysisError Reply)) (debugArgs : List String)
    {config : Checked} {header : ByteArray} {reply : Reply}
    (started : MatchConfig.startup ext job = .ok (config, header))
    (analyzed : analyze config = some (.ok reply)) :
    executableMatchReply ext job json selection oldRendering MatchRelA4CliJson.modelPretty
      analyze debugArgs =
      if elapsed (.result reply) < 2 ^ 128 then
        some ⟨MatchCLI.exitCode (MatchConfig.policy config job.rule) (MatchCLI.status reply),
          header ++ (if json then MatchRelF3.jsonBytes selection.backend (MatchOrient.mode selection.orientation) reply
            else MatchText.bytes job.stats reply),
          ByteArray.empty⟩ else none := by
  unfold executableMatchReply
  rw [executable_match_process, started]
  simp only [analyzed, Option.bind_eq_bind, Option.bind_some, text_output_exact, json_output_exact]
  by_cases fits : elapsed (.result reply) < 2 ^ 128
  · cases json <;> simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_left fits, Option.map_some, Option.bind_some]
    all_goals rfl
  · cases json <;> simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right fits, Option.map_none, Option.bind_none]

end RegexRel.MatchRelG3CliControl
