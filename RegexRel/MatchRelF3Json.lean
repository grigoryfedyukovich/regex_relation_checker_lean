module

public import RegexRel.MatchRelF3Process

@[expose] public section
namespace RegexRel.MatchRelF3

open MatchJSON MatchCLI
open MatchOrient (Mode nameOfBackend label advertised)

def backendVersion (b : RegexConfig.Backend) : String :=
  if b = .antimirov then "1" else "0.1.2"

def headerStart : MatchJSON.Fragment :=
  fixed "{\n  \"schema_version\": \"1\",\n  \"tool_version\": \"0.1.2\",\n  \"backend\": {\n    \"name\": "
    (by decide +kernel)

def headerVersion : MatchJSON.Fragment := fixed "\n    \"version\": " (by decide +kernel)
def headerOrientation : MatchJSON.Fragment := fixed "\n    \"orientation\": " (by decide +kernel)
def headerEnd : MatchJSON.Fragment := fixed "  },\n  \"query\": \"match\",\n  \"verdict\": " (by decide +kernel)

/-- Fresh Match wrappers emit no orientation probe telemetry. The JSON
header records the backend and advertised orientation of the selected call. -/
def selectedHeader (b : RegexConfig.Backend) (m : Mode) : MatchJSON.Fragment :=
  cat headerStart (cat (stringField (nameOfBackend b))
    (cat headerVersion (cat (stringField (backendVersion b))
      (cat headerOrientation
        (cat ⟨quoted (label b m) ++ ['\n'], by
          cases m <;> by_cases rev : b = .reversal <;>
            simp only [label, rev, ↓reduceIte] <;> decide +kernel⟩ headerEnd)))))

def selectedSemantics (b : RegexConfig.Backend) (m : Mode) (dotNewline : Bool) : Text :=
  lit "    }\n  },\n  \"semantics\": {\n    \"match_mode\": \"full_string\",\n    \"witness_order\": " ++
    (quoted (advertised b m) ++
      (lit ",\n    \"shorthand_classes\": \"ascii_defined\",\n    \"dot_matches_newline\": " ++
        (flag.emit dotNewline ++ lit ",\n    \"bounded\": false\n  }\n}")))

def normalBody (p : Front) : MatchJSON.Fragment :=
  ⟨contents.emit p ++ indent, clean_append
    (clean_append (decision_clean p.d) (clean_append (assumptions_clean p.settings)
      (clean_append (counts_clean p.counters) (clean_append (copied_clean p.settings)
        (times_clean p.phases)))))
    (by decide +kernel)⟩

def unsupportedBody (x : Unsupported) : MatchJSON.Fragment :=
  ⟨(pair expanded (pair assumptions (pair counts (pair copied times)))).emit (headOf x) ++ indent,
    clean_append
      (clean_append (issue_clean x.issue) (clean_append (assumptions_clean x.config)
        (clean_append (counts_clean zeros)
          (clean_append (copied_clean x.config) (times_clean (early x.parsingMs))))))
      (by decide +kernel)⟩

def replyBody : Reply → MatchJSON.Fragment
  | .normal x => normalBody x.pre
  | .declined x => unsupportedBody x

def dotSetting : Reply → Bool
  | .normal x => x.pre.settings.dotNewline
  | .declined x => x.config.dotNewline

def jsonDraft (b : RegexConfig.Backend) (m : Mode) (reply : Reply) (renderingMs : Nat) : Text :=
  let phases := (MatchText.metrics reply).2.1
  assembled (cat (selectedHeader b m) (replyBody reply)) renderingMs (sum phases renderingMs)
    ('\n' :: selectedSemantics b m (dotSetting reply))

def jsonBytes (b : RegexConfig.Backend) (m : Mode) (reply : Reply) : ByteArray :=
  utf (jsonDraft b m reply (MatchText.metrics reply).2.2 ++ ['\n'])

inductive JsonPublishError where
  | timingOverflow
  | missingTimingField (field : MatchRelF2.MissingTimingField)
  deriving DecidableEq, Repr

def renderJson (b : RegexConfig.Backend) (m : Mode) (ci : CI) : Outcome → Except JsonPublishError Process
  | .invalid err => .ok (syntaxProcess err)
  | .result reply =>
    if elapsed (.result reply) < 2 ^ 128 then
      match MatchRelF2.patchTimings (MatchText.metrics reply).2.1 0
          (MatchText.metrics reply).2.2 (jsonDraft b m reply 0) with
      | .error field => .error (.missingTimingField field)
      | .ok patched => .ok (report ci (status reply) (utf (patched ++ ['\n'])))
    else .error .timingOverflow

theorem selected_json_patch_exact (b : RegexConfig.Backend) (m : Mode) (reply : Reply)
    (old new : Nat) :
    MatchRelF2.patchTimings (MatchText.metrics reply).2.1 old new (jsonDraft b m reply old) =
      .ok (jsonDraft b m reply new) := by
  simp only [MatchRelF2.patchTimings, jsonDraft, first_patch, second_patch]

theorem selected_json_exact (b : RegexConfig.Backend) (m : Mode) (ci : CI) (reply : Reply) :
    renderJson b m ci (.result reply) =
      if elapsed (.result reply) < 2 ^ 128 then
        .ok ⟨exitCode ci (status reply), jsonBytes b m reply, ByteArray.empty⟩
      else .error .timingOverflow := by
  simp only [renderJson, selected_json_patch_exact, report, jsonBytes]

set_option maxRecDepth 1000 in
theorem baseline_json (reply : Reply) :
    jsonBytes .automata .forward reply = bytesOf reply := by
  have headerEq : (selectedHeader .automata .forward).text = header := by decide +kernel
  have semEq (dots : Bool) : selectedSemantics .automata .forward dots = semantics.emit dots := by
    cases dots <;> decide +kernel
  cases reply with
  | normal x =>
    simp only [jsonBytes, jsonDraft, MatchText.metrics, replyBody, dotSetting, bytesOf, cat,
      normalBody, headerEq, semEq, encode, pretty, layoutText, fragment, front, wrap]
    simp only [assembled, line_end, List.append_assoc, List.cons_append]
    rfl
  | declined x =>
    simp only [jsonBytes, jsonDraft, MatchText.metrics, replyBody, dotSetting, bytesOf, cat,
      unsupportedBody, headerEq, semEq, issueBytes, assembled_text, baseText, headPiece, headSchema,
      wrap, early_total]

end RegexRel.MatchRelF3
