module

public import RegexRel.MatchRelA4CliJson

@[expose] public section
namespace RegexRel.MatchRelA4PrettyJson

open MatchJSON (Text lit dec quoted sum Counters Phases Settings)
open MatchCLI (Reply Issue)
open MatchRelA4CliJson (Schema Field reportFields backendFields witnessFields diagnosticFields
  statisticsFields timingFields semanticsFields frontendFields SerdeInvocation PrettyCall)
open MatchRelA4BaseReport (assumptionTexts)

inductive JsonValue where
  | null
  | string (s : String)
  | ascii (s : Text)
  | number (n : Nat)
  | flag (b : Bool)
  | object (fields : List (String × JsonValue))
  | array (items : List JsonValue)

def separate (sep : Text) : List Text → Text
  | [] => []
  | [one] => one
  | one :: next :: more => one ++ sep ++ separate sep (next :: more)

def indent (n : Nat) : Text := '\n' :: List.replicate (2 * n) ' '

def pretty : Nat → Nat → JsonValue → Text
  | 0, _, _ => []
  | _fuel + 1, _depth, .null => lit "null"
  | _fuel + 1, _depth, .string s => quoted s
  | _fuel + 1, _depth, .ascii s => '"' :: (s ++ ['"'])
  | _fuel + 1, _depth, .number n => dec n
  | _fuel + 1, _depth, .flag b => lit (toString b)
  | _fuel + 1, _, .object [] => lit "{}"
  | _fuel + 1, _, .array [] => lit "[]"
  | fuel + 1, depth, .object fields =>
    let entries := fields.map fun (key, value) => quoted key ++ lit ": " ++ pretty fuel (depth + 1) value
    ['{'] ++ indent (depth + 1) ++ separate (',' :: indent (depth + 1)) entries ++ indent depth ++ ['}']
  | fuel + 1, depth, .array items =>
    let entries := items.map (pretty fuel (depth + 1))
    ['['] ++ indent (depth + 1) ++ separate (',' :: indent (depth + 1)) entries ++ indent depth ++ [']']

def pack (schema : Schema) (values : List (Option JsonValue)) : JsonValue :=
  .object (schema.fields.filterMap fun field =>
    match (values[field.source]?).getD none with
    | some value => some (field.key, value)
    | none => if field.optional then none else some (field.key, .null))

def witness (subject : String) : JsonValue :=
  let w := MatchReport.makeWitness subject
  pack witnessFields [some (.string w.value), some (.string w.relation), some (.number w.codepoints)]

def issue (fault : Issue) : JsonValue :=
  pack frontendFields
    [some (.string "unsupported"), some (.string fault.message), some (.number fault.loc.start),
      some (.number fault.loc.stop), some (.string (MatchCLI.hint fault.tip))]

def diagnostic (settings : Settings) (id message : String) (subject : Option String)
    (fault : Option Issue) : JsonValue :=
  pack diagnosticFields
    [some (.string id), some (.string message), subject.map JsonValue.string, fault.map issue,
      some (.array ((assumptionTexts settings).map JsonValue.ascii))]

def details (r : Reply) : String × Option JsonValue × JsonValue :=
  match r with
  | .normal doc =>
    match doc.pre.d with
    | .yes subject =>
      ("YES", some (witness subject),
        diagnostic doc.pre.settings (MatchReport.ident .found) (MatchReport.message .found) none none)
    | .no subject =>
      ("NO", none,
        diagnostic doc.pre.settings (MatchReport.ident .exhausted) (MatchReport.message .exhausted)
          (some subject) none)
    | .unknown exceeded =>
      let code := if exceeded then MatchReport.Code.limit else .timeout
      ("UNKNOWN", none, diagnostic doc.pre.settings (MatchReport.ident code) (MatchReport.message code)
        none none)
  | .declined e =>
    ("UNSUPPORTED", none, diagnostic e.config "RR_UNSUPPORTED" e.issue.message (some "regex") (some e.issue))

def timing (phases : Phases) (rendering total : Nat) : JsonValue :=
  pack timingFields
    [some (.number phases.parse), some (.number phases.build), some (.number phases.backend),
      some (.number phases.extract), some (.number phases.validate),
      some (.number rendering), some (.number total)]

def statistics (counts : Counters) (settings : Settings) (phases : Phases)
    (rendering total : Nat) : JsonValue :=
  pack statisticsFields
    [some (.number counts.left), none, some (.number counts.visited), some (.number counts.generated),
      some (.number settings.cap), some (.number settings.timeout),
      some (.string (if settings.ascii then "ascii" else "unicode")), some (timing phases rendering total)]

def report (call : SerdeInvocation) : JsonValue :=
  let h := call.runtime
  let (verdict, w, d) := details call.reply
  let cfg := MatchRelA4CliJson.replySettings call.reply
  let metrics := MatchText.metrics call.reply
  let backend := pack backendFields [some (.string h.name), some (.string h.version),
    some (.string h.orientation), none]
  let semantics := pack semanticsFields
    [some (.string "full_string"), some (.string h.witnessOrder), some (.string "ascii_defined"),
      some (.flag cfg.dotNewline), some (.flag false)]
  pack reportFields
    [some (.string "1"), some (.string "0.1.2"), some backend, some (.string "match"),
      some (.string verdict), w, some d,
      some (statistics metrics.1.counters cfg metrics.2.1 call.previousRendering call.previousTotal),
      some semantics]

def prettyCall : PrettyCall := fun call => .ok (pretty 8 0 (report call))

theorem separate_singleton (sep x : Text) : separate sep [x] = x := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
set_option linter.unusedSimpArgs false in
theorem pretty_call_exact (b : RegexConfig.Backend) (m : MatchOrient.Mode) (reply : Reply) (old : Nat) :
    let total := sum (MatchText.metrics reply).2.1 old
    prettyCall (MatchRelA4CliJson.capturedSerde b m reply old total) =
      .ok (MatchRelF3.jsonDraft b m reply old) := by
  cases reply
  case' normal doc =>
    rcases doc with ⟨⟨d, ⟨ascii, cap, timeout, repeats, dots⟩, counts, phases⟩, elapsed⟩
    cases ascii <;> cases dots <;> (cases d; case' unknown exceeded => cases exceeded)
  case' declined x =>
    rcases x with ⟨⟨message, location, tip⟩, ⟨ascii, cap, timeout, repeats, dots⟩, parsing, rendering⟩
    cases ascii <;> cases dots
  all_goals
    simp only [prettyCall, MatchRelA4CliJson.capturedSerde, report, MatchRelA4CliJson.SerdeInvocation.runtime,
      MatchRelA4BaseReport.invocationRuntime, MatchRelA4CliJson.replySettings, details, issue, diagnostic, timing,
      statistics, witness, MatchReport.makeWitness, MatchReport.message, MatchReport.ident, String.length_toList,
      pack, reportFields, backendFields, witnessFields, diagnosticFields, statisticsFields, timingFields,
      semanticsFields, frontendFields, assumptionTexts, MatchText.metrics, MatchCLI.headOf,
      MatchRelF3.jsonDraft, MatchRelF3.selectedHeader, MatchRelF3.selectedSemantics,
      MatchRelF3.headerStart, MatchRelF3.headerVersion, MatchRelF3.headerOrientation, MatchRelF3.headerEnd,
      MatchRelF3.replyBody, MatchRelF3.normalBody, MatchRelF3.unsupportedBody, MatchRelF3.dotSetting,
      MatchJSON.cat, MatchJSON.fixed, MatchJSON.stringField, MatchJSON.contents, MatchJSON.sections,
      MatchJSON.parts, MatchJSON.assumptions, MatchJSON.alphaForm, MatchJSON.stateCap,
      MatchJSON.deadline, MatchJSON.repeats, MatchJSON.dot, MatchJSON.counts, MatchJSON.copied,
      MatchJSON.leftCount, MatchJSON.visits, MatchJSON.moves, MatchJSON.maxStates, MatchJSON.timeoutMs,
      MatchJSON.alphabet, MatchJSON.mode, MatchJSON.limits, MatchJSON.times, MatchJSON.parsing,
      MatchJSON.building, MatchJSON.backTime, MatchJSON.extraction, MatchJSON.validation,
      MatchJSON.assembled, MatchJSON.marker, MatchJSON.rendering, MatchJSON.total, MatchJSON.gap, MatchJSON.indent,
      MatchJSON.decision, MatchJSON.yesForm, MatchJSON.noForm, MatchJSON.unknownForm,
      MatchJSON.yesSuffix, MatchJSON.field, MatchJSON.flag, MatchJSON.quantity, MatchJSON.commaNat,
      MatchJSON.numeric, MatchJSON.via, MatchJSON.pair, MatchJSON.wrap, MatchJSON.select,
      MatchCLI.details, MatchCLI.expanded, MatchCLI.messages, MatchCLI.topMsg, MatchCLI.detailMsg,
      MatchCLI.spanKeys, MatchCLI.startKey, MatchCLI.stopKey, MatchCLI.hintProperty, MatchCLI.tipValue,
      MatchCLI.lastString, MatchCLI.zeros, MatchCLI.early, pretty, separate, indent,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.filterMap_cons, List.filterMap_nil,
      List.map_cons, List.map_nil, Option.getD_some, Option.map_none, Option.map_some,
      Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil, List.append_assoc, List.cons_append]
    rfl

private theorem escape_decimal (n : Nat) : MatchJSON.escape (dec n) = dec n := by
  have allDigits := (MatchJSON.digits n).2
  generalize dec n = chars at allDigits ⊢
  induction chars with
  | nil => rfl
  | cons ch later ih =>
    have range := Char.isDigit_iff_toNat.mp (allDigits ch List.mem_cons_self)
    have above : ¬ch.toNat < 32 := by
      change 48 ≤ ch.toNat ∧ ch.toNat ≤ 57 at range
      omega
    have ordinary : ¬(ch = MatchJSON.quote ∨ ch = MatchJSON.slash) := by
      rcases range with ⟨lo, hi⟩
      intro special
      rcases special with rfl | rfl
      · change 48 ≤ 34 at lo
        omega
      · change 92 ≤ 57 at hi
        omega
    rw [MatchJSON.escape_cons, MatchJSON.atom, ite_eq_right above, ite_eq_right ordinary,
      ih (fun c mem => allDigits c (List.mem_cons_of_mem _ mem))]
    rfl

/-- The fast plain-text leaves used for the captured assumptions coincide
    with the general JSON string renderer on every produced value. -/
theorem escaped_assumption_exact (cfg : Settings) (text : Text)
    (member : text ∈ assumptionTexts cfg) : MatchJSON.escape text = text := by
  rcases cfg with ⟨ascii, cap, timeout, repeatBound, dots⟩
  cases ascii <;> cases dots <;>
    simp only [assumptionTexts, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_nil_iff,
      or_false] at member <;>
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (try simp only [MatchJSON.escape_append, escape_decimal]) <;> rfl

theorem pretty_assumption_uses_string (cfg : Settings) (chars : Text) (depth fuel : Nat)
    (member : chars ∈ assumptionTexts cfg) :
    pretty (fuel + 1) depth (.ascii chars) =
      pretty (fuel + 1) depth (.string (String.ofList chars)) := by
  change '"' :: (chars ++ ['"']) =
    MatchJSON.quote :: (MatchJSON.escape (String.ofList chars).toList ++ [MatchJSON.quote])
  rw [String.toList_ofList, escaped_assumption_exact cfg chars member]
  rfl

/-- Witness values, diagnostic input and both unsupported message copies
    use this same inverse, with no restriction on the subject's scalars. -/
theorem pretty_string_roundtrip (value : String) (fuel depth : Nat) (tail : Text) :
    MatchJSON.readQuoted (pretty (fuel + 1) depth (.string value) ++ tail) = some (value, tail) :=
  MatchJSON.quoted_inverse value tail

/-- Start with the typed report and run the executable ordered printer,
    checked refresh, numeric patches and selected CI process result. -/
theorem pretty_json_process_exact (b : RegexConfig.Backend) (mode : MatchOrient.Mode)
    (reply : Reply) (old : Nat) (ci : MatchCLI.CI) :
    let invocation := MatchRelA4CliJson.capturedSerde b mode reply old (sum (MatchText.metrics reply).2.1 old)
    MatchRelA4CliJson.runJson MatchRelA4CliJson.pinnedJson prettyCall invocation ci =
      if MatchCLI.elapsed (.result reply) < 2^128 then
        .ok ⟨MatchCLI.exitCode ci (MatchCLI.status reply), MatchRelF3.jsonBytes b mode reply,
          ByteArray.empty⟩
      else .error .timingOverflow :=
  MatchRelA4CliJson.pinned_json_exact b mode reply old ci prettyCall (pretty_call_exact b mode reply old)

theorem pretty_json_process_correspondence (b : RegexConfig.Backend)
    (mode : MatchOrient.Mode) (reply : Reply) (old : Nat) (ci : MatchCLI.CI) :
    let invocation := MatchRelA4CliJson.capturedSerde b mode reply old (sum (MatchText.metrics reply).2.1 old)
    (MatchRelA4CliJson.runJson MatchRelA4CliJson.pinnedJson prettyCall invocation ci).toOption =
      (MatchRelF3.renderJson b mode ci (.result reply)).toOption := by
  dsimp only
  rw [pretty_json_process_exact, MatchRelF3.selected_json_exact]
  split <;> rfl

end RegexRel.MatchRelA4PrettyJson
