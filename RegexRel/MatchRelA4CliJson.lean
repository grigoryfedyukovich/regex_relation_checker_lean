module

public import RegexRel.MatchRelA4CliJsonImage
public import RegexRel.MatchRelA4Assumptions

@[expose] public section
namespace RegexRel.MatchRelA4CliJson

open MatchJSON (Text lit dec sum Settings)
open MatchCLI (Reply Status Rule CI Process)
open MatchOrient (Mode)
open MatchRelA4ReportLeaves (refreshTotal refresh_total_exact)

structure SerdeShape where
  report : List String
  backend : List String
  witness : Option (List String)
  diagnostic : List String
  statistics : List String
  timings : List String
  semantics : List String
  frontend : Option (List String)
  deriving DecidableEq

def replyFlags : Reply → Bool × Bool × Bool
  | .normal doc =>
    match doc.pre.d with
    | .yes _ => (true, false, false)
    | .no _ => (false, true, false)
    | .unknown _ => (false, false, false)
  | .declined _ => (false, true, true)

def serdeShape (timingSchema : Schema) (reply : Reply) : SerdeShape :=
  let (hasWitness, hasInput, hasError) := replyFlags reply
  ⟨reportFields.keys (fun _ => hasWitness), backendFields.keys (fun _ => false),
    if hasWitness then some (witnessFields.keys (fun _ => true)) else none,
    diagnosticFields.keys (fun slot => if slot = 2 then hasInput else hasError),
    statisticsFields.keys (fun _ => false), timingSchema.keys (fun _ => true),
    semanticsFields.keys (fun _ => true),
    if hasError then some (frontendFields.keys (fun _ => true)) else none⟩

theorem selected_serde_report_fields (reply : Reply) :
    let shape := serdeShape timingFields reply
    let (hasWitness, hasInput, hasError) := replyFlags reply
    shape.report = ["schema_version", "tool_version", "backend", "query", "verdict"] ++
      (if hasWitness then ["witness"] else []) ++ ["diagnostic", "statistics", "semantics"] ∧
    shape.backend = ["name", "version", "orientation"] ∧
    shape.diagnostic = ["id", "message"] ++ (if hasInput then ["input"] else []) ++
      (if hasError then ["error"] else []) ++ ["assumptions"] ∧
    shape.statistics = ["left_nfa_states", "visited_product_states", "generated_transitions",
      "max_product_states", "timeout_ms", "alphabet", "timings"] ∧
    shape.semantics = ["match_mode", "witness_order", "shorthand_classes", "dot_matches_newline", "bounded"] := by
  cases reply with
  | normal doc =>
    rcases doc with ⟨⟨d, cfg, counts, phases⟩, elapsed⟩
    cases d <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | declined issue => exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem selected_serde_payload_fields (reply : Reply) :
    let shape := serdeShape timingFields reply
    let (hasWitness, _, hasError) := replyFlags reply
    shape.witness = (if hasWitness then some ["value", "relation", "codepoints"] else none) ∧
    shape.frontend = (if hasError then some ["kind", "message", "span_start", "span_end", "hint"] else none) ∧
    shape.timings = ["parsing_ms", "automata_build_ms", "backend_ms", "witness_extraction_ms",
      "witness_validation_ms", "rendering_ms", "total_ms"] := by
  cases reply with
  | normal doc =>
    rcases doc with ⟨⟨d, cfg, counts, phases⟩, elapsed⟩
    cases d <;> exact ⟨rfl, rfl, rfl⟩
  | declined issue => exact ⟨rfl, rfl, rfl⟩

def replySettings : Reply → Settings
  | .normal doc => doc.pre.settings
  | .declined issue => issue.config

structure SerdeInvocation where
  backend : RegexConfig.Backend
  mode : Mode
  reply : Reply
  shape : SerdeShape
  previousRendering : Nat
  previousTotal : Nat

def capturedSerde (b : RegexConfig.Backend) (mode : Mode) (reply : Reply)
    (previousRendering previousTotal : Nat) : SerdeInvocation :=
  ⟨b, mode, reply, serdeShape timingFields reply, previousRendering, previousTotal⟩

def SerdeInvocation.runtime (call : SerdeInvocation) : MatchRelA4BaseReport.Runtime :=
  MatchRelA4BaseReport.invocationRuntime (replySettings call.reply) call.backend call.mode

theorem captured_serde_metadata (b : RegexConfig.Backend) (m : Mode) (reply : Reply) (old total : Nat) :
    let call := capturedSerde b m reply old total
    (call.runtime.name, call.runtime.orientation, call.runtime.witnessOrder) = MatchOrient.metadata b m ∧
    call.runtime.version = MatchRelF3.backendVersion b ∧
    call.runtime.selection = .absent ∧
    call.runtime.assumptions =
      .strings (MatchRelA4BaseReport.runAssumptions MatchRelA4BaseReport.pinnedAssumptions
        (replySettings reply)) :=
  ⟨rfl, rfl, rfl, MatchRelA4BaseReport.source_assumptions_runtime_exact _ _ _⟩

/-- Serde pretty formatting supplies the result of the exact checked
    Report serialization entry. Its error text is the Error Display output. -/
abbrev PrettyCall := SerdeInvocation → Except String Text

def modelPretty : PrettyCall :=
  fun call => .ok (MatchRelF3.jsonDraft call.backend call.mode call.reply call.previousRendering)

inductive Failure where
  | serialization (display : String)
  | timingOverflow
  | missingField (key : String)
  deriving DecidableEq

def Failure.internalMessage : Failure → Option (UInt8 × String)
  | .serialization display => some (3, "internal error while rendering JSON: " ++ display)
  | .missingField key => some (3, "internal error while finalizing JSON timing field \"" ++ key ++ "\"")
  | .timingOverflow => none

def runPatch (field : String) (previous current : Nat) (draft : Text) : Except Failure Text :=
  match MatchJSON.replaceNumber (lit field) previous current draft with
  | none => .error (.missingField field)
  | some next => .ok next

theorem run_patch_first_exact (field : String) (old new : Nat) (draft : Text) :
    runPatch field old new draft = .error (.missingField field) ↔
      MatchJSON.patch (MatchJSON.marker (lit field) ++ dec old)
        (MatchJSON.marker (lit field) ++ dec new) draft = none := by
  unfold runPatch MatchJSON.replaceNumber
  split <;> simp_all

def runPatches (flow : JsonFlow) (old new oldTotal newTotal : Nat) (draft : Text) : Except Failure Text := do
  let first ← runPatch flow.renderingKey old new draft
  runPatch flow.totalKey oldTotal newTotal first

def failPolicy : Rule → Status → Bool
  | .never, _ => false
  | .no, status => status == .no
  | .unknown, .unknown | .unknown, .unsupported => true
  | .unknown, _ => false
  | .nonYes, status => status != .yes

def processExit (ci : CI) (status : Status) : UInt8 :=
  if failPolicy ci.rule status then UInt8.ofNat ci.value else 0

theorem policy_and_exit_exact (ci : CI) (status : Status) :
    failPolicy ci.rule status = MatchCLI.fails ci.rule status ∧
      processExit ci status = MatchCLI.exitCode ci status := by
  have fails : failPolicy ci.rule status = MatchCLI.fails ci.rule status := by
    cases ci.rule <;> cases status <;> rfl
  exact ⟨fails, by simp only [processExit, MatchCLI.exitCode, fails]⟩

def runJson (flow : JsonFlow) (pretty : PrettyCall) (call : SerdeInvocation) (ci : CI) :
    Except Failure Process := do
  let draft ← (pretty call).mapError Failure.serialization
  let phases := (MatchText.metrics call.reply).2.1
  let rendering := (MatchText.metrics call.reply).2.2
  let total ← match refreshTotal phases rendering call.previousTotal with
    | some result => .ok result
    | none => .error .timingOverflow
  let final ← runPatches flow call.previousRendering rendering call.previousTotal total draft
  return ⟨processExit ci (MatchCLI.status call.reply), MatchCLI.utf (final ++ ['\n']), ByteArray.empty⟩

theorem pinned_serde_error_exact (pretty : PrettyCall) (call : SerdeInvocation)
    (ci : CI) (diagnostic : String) (failed : pretty call = .error diagnostic) :
    runJson pinnedJson pretty call ci = .error (.serialization diagnostic) := by
  unfold runJson
  rw [failed]
  rfl

private def patchFailure : MatchRelF2.MissingTimingField → Failure
  | .renderingMs => .missingField "rendering_ms"
  | .totalMs => .missingField "total_ms"

private theorem pinned_patches_model (t : MatchJSON.Phases) (prior rendering : Nat) (draft : Text) :
    runPatches pinnedJson prior rendering (sum t prior) (sum t rendering) draft =
      (MatchRelF2.patchTimings t prior rendering draft).mapError patchFailure := by
  have renderingKey : lit pinnedJson.renderingKey = MatchJSON.rendering := rfl
  have totalKey : lit pinnedJson.totalKey = MatchJSON.total := rfl
  unfold runPatches runPatch MatchRelF2.patchTimings
  rw [renderingKey, totalKey]
  cases MatchJSON.replaceNumber MatchJSON.rendering prior rendering draft with
  | none => rfl
  | some line =>
    simp only [bind, Except.bind, Except.mapError]
    cases MatchJSON.replaceNumber MatchJSON.total (sum t prior) (sum t rendering) line <;> rfl

private theorem pinned_patches_exact (b : RegexConfig.Backend) (mode : Mode) (reply : Reply)
    (prior rendering : Nat) :
    runPatches pinnedJson prior rendering (sum (MatchText.metrics reply).2.1 prior)
      (sum (MatchText.metrics reply).2.1 rendering) (MatchRelF3.jsonDraft b mode reply prior) =
        .ok (MatchRelF3.jsonDraft b mode reply rendering) := by
  rw [pinned_patches_model, MatchRelF3.selected_json_patch_exact]
  rfl

/-- On successful pretty serialization, the patches use the exact
    pre-refresh values, then the selected exit byte and final JSON are
    published. The checked refresh rejects overflow before either patch. -/
theorem pinned_json_exact (b : RegexConfig.Backend) (mode : Mode) (reply : Reply) (prior : Nat)
    (ci : CI) (pretty : PrettyCall)
    (serialized : pretty (capturedSerde b mode reply prior (sum (MatchText.metrics reply).2.1 prior)) =
      .ok (MatchRelF3.jsonDraft b mode reply prior)) :
    runJson pinnedJson pretty (capturedSerde b mode reply prior (sum (MatchText.metrics reply).2.1 prior)) ci =
      if MatchCLI.elapsed (.result reply) < 2^128 then
        .ok ⟨MatchCLI.exitCode ci (MatchCLI.status reply), MatchRelF3.jsonBytes b mode reply, ByteArray.empty⟩
      else .error .timingOverflow := by
  unfold runJson
  rw [serialized]
  simp only [Except.mapError, capturedSerde, refresh_total_exact]
  rw [← MatchText.elapsed_metrics]
  by_cases fits : sum (MatchText.metrics reply).2.1 (MatchText.metrics reply).2.2 < 2^128
  · simp only [fits, ite_true, bind, Except.bind, pinned_patches_exact, (policy_and_exit_exact ci _).2]
    rfl
  · simp only [fits, ite_false]
    rfl

theorem model_serde_json_exact (b : RegexConfig.Backend) (mode : Mode) (reply : Reply) (prior : Nat)
    (ci : CI) :
    runJson pinnedJson modelPretty (capturedSerde b mode reply prior (sum (MatchText.metrics reply).2.1 prior)) ci =
      if MatchCLI.elapsed (.result reply) < 2^128 then
        .ok ⟨MatchCLI.exitCode ci (MatchCLI.status reply), MatchRelF3.jsonBytes b mode reply, ByteArray.empty⟩
      else .error .timingOverflow :=
  pinned_json_exact b mode reply prior ci modelPretty rfl

theorem model_serde_matches_selected_renderer (b : RegexConfig.Backend) (mode : Mode)
    (reply : Reply) (prior : Nat) (ci : CI) :
    (runJson pinnedJson modelPretty
      (capturedSerde b mode reply prior (sum (MatchText.metrics reply).2.1 prior)) ci).toOption =
      (MatchRelF3.renderJson b mode ci (.result reply)).toOption := by
  rw [model_serde_json_exact, MatchRelF3.selected_json_exact]
  split <;> rfl

theorem serde_timing_rename_distinguished :
    wrongTimingSchema.keys (fun _ => true) ≠ timingFields.keys (fun _ => true) := by
  decide +kernel

private theorem decimal_zero : dec 0 = ['0'] := by
  rw [dec, Nat.toDigits_zero]

private theorem decimal_two : dec 2 = ['2'] := by
  rw [dec, Nat.toDigits_of_lt_base (by decide)]
  simp

theorem wrong_total_key_distinguished :
    let draft := lit "{\"rendering_ms\": 0, \"total_ms\": 0}"
    runPatches pinnedJson 0 2 0 2 draft = .ok (lit "{\"rendering_ms\": 2, \"total_ms\": 2}") ∧
    runPatches wrongTotalKey 0 2 0 2 draft = .error (.missingField "total_us") := by
  simp only [runPatches, runPatch, pinnedJson, wrongTotalKey, MatchJSON.replaceNumber,
    decimal_zero, decimal_two]
  exact ⟨rfl, rfl⟩

theorem wrong_total_key_diagnostic :
    (Failure.missingField "total_us").internalMessage =
      some (3, "internal error while finalizing JSON timing field \"total_us\"") := by
  decide +kernel

end RegexRel.MatchRelA4CliJson
