module

public import RegexRel.MatchRelA4SerdeWriter

@[expose] public section
namespace RegexRel.MatchRelA4SerdeWriter

open MatchJSON (Text lit dec sum)
open MatchRelA4PrettyJson (JsonValue pretty indent separate report)
open MatchRelA4CliJson (PrettyCall capturedSerde pinnedJson runJson)

def writerQuoted (input : String) : Text :=
  match runStringWriter (accumulate (Err := Unit)) [] pinnedWriter input with
  | .error _ => []
  | .ok bytes => (MatchJSON.readText ((bytes.map UInt8.ofNat).toByteArray)).getD []

private theorem restore_bytes (value : ByteArray) :
    ((value.data.toList.map UInt8.toNat).map UInt8.ofNat).toByteArray = value := by
  apply ByteArray.ext
  rw [List.data_toByteArray]
  rw [List.map_map]
  simp [Function.comp_def]

theorem writer_quoted_exact (input : String) : writerQuoted input = MatchJSON.quoted input := by
  unfold writerQuoted
  rw [serde_string_writer_quote_wire]
  dsimp only
  rw [restore_bytes]
  have text : MatchJSON.readText (MatchCLI.utf (MatchJSON.quoted input)) =
      some (MatchJSON.quoted input) := by
    unfold MatchCLI.utf
    rw [String.toByteArray_ofList, MatchJSON.text_iff]
  rw [text]
  rfl

/-- Use the captured byte scanner at every ordinary string leaf and
    object key. The remaining renderer is structural over ordered fields. -/
def prettyWriter : Nat → Nat → JsonValue → Text
  | 0, _, _ => []
  | _fuel + 1, _depth, .null => lit "null"
  | _fuel + 1, _depth, .string s => writerQuoted s
  | _fuel + 1, _depth, .ascii s => '"' :: (s ++ ['"'])
  | _fuel + 1, _depth, .number n => dec n
  | _fuel + 1, _depth, .flag b => lit (toString b)
  | _fuel + 1, _, .object [] => lit "{}"
  | _fuel + 1, _, .array [] => lit "[]"
  | fuel + 1, depth, .object fields =>
    let entries := fields.map fun (key, value) => writerQuoted key ++ lit ": " ++ prettyWriter fuel (depth + 1) value
    ['{'] ++ indent (depth + 1) ++ separate (',' :: indent (depth + 1)) entries ++ indent depth ++ ['}']
  | fuel + 1, depth, .array items =>
    let entries := items.map (prettyWriter fuel (depth + 1))
    ['['] ++ indent (depth + 1) ++ separate (',' :: indent (depth + 1)) entries ++ indent depth ++ [']']

theorem pretty_writer_exact (fuel depth : Nat) (value : JsonValue) :
    prettyWriter fuel depth value = pretty fuel depth value := by
  induction fuel generalizing depth value with
  | zero => rfl
  | succ fuel ih =>
    cases value with
    | null | ascii | number | flag => rfl
    | string s => exact writer_quoted_exact s
    | object fields =>
      cases fields with
      | nil => rfl
      | cons first rest =>
        simp only [prettyWriter, pretty, writer_quoted_exact, ih]
    | array items =>
      cases items with
      | nil => rfl
      | cons first rest =>
        simp only [prettyWriter, pretty, List.map_cons, ih]
        have formatter : prettyWriter fuel (depth + 1) = pretty fuel (depth + 1) :=
          funext (ih (depth + 1))
        rw [formatter]

def capturedPretty : PrettyCall :=
  fun call => .ok (prettyWriter 8 0 (report call))

theorem captured_pretty_call_exact (b : RegexConfig.Backend) (mode : MatchOrient.Mode)
    (reply : MatchCLI.Reply) (prior : Nat) :
    let call := capturedSerde b mode reply prior (sum (MatchText.metrics reply).2.1 prior)
    capturedPretty call = .ok (MatchRelF3.jsonDraft b mode reply prior) := by
  simp only [capturedPretty, pretty_writer_exact]
  exact MatchRelA4PrettyJson.pretty_call_exact b mode reply prior

theorem captured_writer_json_publication (b : RegexConfig.Backend) (mode : MatchOrient.Mode)
    (reply : MatchCLI.Reply) (prior : Nat) (ci : MatchCLI.CI) :
    let call := capturedSerde b mode reply prior (sum (MatchText.metrics reply).2.1 prior)
    runJson pinnedJson capturedPretty call ci =
      if MatchCLI.elapsed (.result reply) < 2^128 then
        .ok ⟨MatchCLI.exitCode ci (MatchCLI.status reply), MatchRelF3.jsonBytes b mode reply,
          ByteArray.empty⟩
      else .error .timingOverflow :=
  MatchRelA4CliJson.pinned_json_exact b mode reply prior ci capturedPretty
    (captured_pretty_call_exact b mode reply prior)

end RegexRel.MatchRelA4SerdeWriter
