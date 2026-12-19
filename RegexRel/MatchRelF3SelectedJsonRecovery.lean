module

public import RegexRel.MatchRelG3Endpoint

@[expose] public section
namespace RegexRel.MatchRelF3

open MatchJSON (Text lit dec sum readText)
open MatchCLI (Reply utf bytesOf readReply)
open MatchOrient (Mode)

def finalFlagTail (flag : Bool) : Text :=
  lit (if flag then "true,\n    \"bounded\": false\n  }\n}\n"
               else "false,\n    \"bounded\": false\n  }\n}\n")

def chosenJsonTail (b : RegexConfig.Backend) (m : Mode) (flag : Bool) : Text :=
  ('\n' :: selectedSemantics b m flag) ++ ['\n']

theorem selected_flag_tail (b : RegexConfig.Backend) (m : Mode) (flag : Bool) :
    finalFlagTail flag <:+ chosenJsonTail b m flag := by
  refine ⟨['\n'] ++ lit "    }\n  },\n  \"semantics\": {\n    \"match_mode\": \"full_string\",\n    \"witness_order\": " ++
    MatchJSON.quoted (MatchOrient.advertised b m) ++ lit ",\n    \"shorthand_classes\": \"ascii_defined\",\n    \"dot_matches_newline\": ", ?_⟩
  cases flag <;> simp only [finalFlagTail, chosenJsonTail, selectedSemantics, List.cons_append,
    List.nil_append, List.append_assoc]
  all_goals rfl

def readFinalFlag (text : Text) : Bool :=
  !(finalFlagTail false).isSuffixOf text

theorem final_flag_exact (b : RegexConfig.Backend) (m : Mode) (flag : Bool) (initial : Text) :
    readFinalFlag (initial ++ chosenJsonTail b m flag) = flag := by
  have terminal : finalFlagTail flag <:+ initial ++ chosenJsonTail b m flag :=
    (selected_flag_tail b m flag).trans ⟨initial, rfl⟩
  cases flag with
  | false =>
    unfold readFinalFlag
    rw [(List.isSuffixOf_iff_suffix).mpr terminal]
    rfl
  | true =>
    have disjoint : ¬finalFlagTail false <:+ initial ++ chosenJsonTail b m true := by
      intro also
      rcases List.suffix_or_suffix_of_suffix terminal also with wrong | wrong
      · exact (show ¬finalFlagTail true <:+ finalFlagTail false by decide +kernel) wrong
      · exact (show ¬finalFlagTail false <:+ finalFlagTail true by decide +kernel) wrong
    have absent : (finalFlagTail false).isSuffixOf (initial ++ chosenJsonTail b m true) = false := by
      cases h : (finalFlagTail false).isSuffixOf (initial ++ chosenJsonTail b m true)
      · rfl
      · exact False.elim (disjoint ((List.isSuffixOf_iff_suffix).mp h))
    unfold readFinalFlag
    rw [absent]
    rfl

def selectedPayload (reply : Reply) : Text :=
  let phases := (MatchText.metrics reply).2.1
  let r := (MatchText.metrics reply).2.2
  (replyBody reply).text ++ ((MatchJSON.marker MatchJSON.rendering ++ dec r) ++
    (MatchJSON.gap ++ (MatchJSON.marker MatchJSON.total ++ dec (sum phases r))))

theorem selected_json_envelope (b : RegexConfig.Backend) (m : Mode) (reply : Reply) :
    jsonDraft b m reply (MatchText.metrics reply).2.2 ++ ['\n'] =
      (selectedHeader b m).text ++ selectedPayload reply ++ chosenJsonTail b m (dotSetting reply) := by
  simp only [jsonDraft, MatchJSON.assembled, MatchJSON.cat, selectedPayload, chosenJsonTail,
    List.append_assoc]

/-- Parse the already-identified JSON report segment. A combined stdout
stream with an optional printed configuration header is a different input. -/
def alignSelectedEnvelope (b : RegexConfig.Backend) (m : Mode) (text : Text) : Text :=
  let dots := readFinalFlag text
  let body := text.drop (selectedHeader b m).text.length
  let payload := body.take (body.length - (chosenJsonTail b m dots).length)
  (selectedHeader .automata .forward).text ++ payload ++ chosenJsonTail .automata .forward dots

noncomputable def readSelectedReply (b : RegexConfig.Backend) (m : Mode) (wire : ByteArray) : Option Reply := do
  let text ← readText wire
  if (selectedHeader b m).text.isPrefixOf text &&
      (chosenJsonTail b m (readFinalFlag text)).isSuffixOf text then
    readReply (utf (alignSelectedEnvelope b m text))
  else none

theorem selected_envelope_normalizes (b : RegexConfig.Backend) (m : Mode) (reply : Reply) :
    alignSelectedEnvelope b m (jsonDraft b m reply (MatchText.metrics reply).2.2 ++ ['\n']) =
      jsonDraft .automata .forward reply (MatchText.metrics reply).2.2 ++ ['\n'] := by
  rw [selected_json_envelope, selected_json_envelope]
  unfold alignSelectedEnvelope
  rw [final_flag_exact]
  simp only [List.append_assoc, List.drop_left]
  simp only [List.length_append, Nat.add_sub_cancel]
  rw [List.take_left]

theorem selected_envelope_checked (b : RegexConfig.Backend) (m : Mode) (reply : Reply) :
    let text := jsonDraft b m reply (MatchText.metrics reply).2.2 ++ ['\n']
    ((selectedHeader b m).text.isPrefixOf text &&
      (chosenJsonTail b m (readFinalFlag text)).isSuffixOf text) = true := by
  dsimp only
  rw [selected_json_envelope, final_flag_exact]
  simp only [Bool.and_eq_true]
  constructor
  · exact List.isPrefixOf_iff_prefix.mpr ⟨_, (List.append_assoc ..).symm⟩
  · exact List.isSuffixOf_iff_suffix.mpr ⟨_, rfl⟩

/-- Arbitrary user text, including exact timing-key spellings, remains
recoverable for all fixed selections through the same proved baseline decoder. -/
theorem selected_reply_roundtrip (b : RegexConfig.Backend) (m : Mode) (reply : Reply) :
    readSelectedReply b m (jsonBytes b m reply) = some reply := by
  have decoded : readText (jsonBytes b m reply) =
      some (jsonDraft b m reply (MatchText.metrics reply).2.2 ++ ['\n']) := by
    rw [jsonBytes, MatchCLI.utf, String.toByteArray_ofList]
    exact (MatchJSON.text_iff ..).mpr rfl
  unfold readSelectedReply
  rw [decoded]
  simp only [Option.bind_eq_bind, Option.bind_some, selected_envelope_checked, ↓reduceIte,
    selected_envelope_normalizes]
  change readReply (jsonBytes .automata .forward reply) = some reply
  rw [baseline_json]
  exact (MatchCLI.read_reply ..).mpr rfl

theorem selected_json_injective (b : RegexConfig.Backend) (m : Mode) :
    Function.Injective (jsonBytes b m) := by
  intro first second same
  exact Option.some.inj ((selected_reply_roundtrip b m first).symm.trans
    ((congrArg (readSelectedReply b m) same).trans (selected_reply_roundtrip b m second)))

/-- The native search is a string-needle search. Supplying a previous
    digit sequence unrelated to the draft can hit a proper numeric prefix. -/
theorem mismatched_old_can_hit_numeric_prefix :
    MatchRelA4CliJson.runPatch "rendering_ms" 1 3 (lit "{\"rendering_ms\": 12}") =
      .ok (lit "{\"rendering_ms\": 32}") := by
  have one : dec 1 = ['1'] := by rw [dec, Nat.toDigits_of_lt_base (by decide)]; simp
  have three : dec 3 = ['3'] := by rw [dec, Nat.toDigits_of_lt_base (by decide)]; simp
  simp only [MatchRelA4CliJson.runPatch, MatchJSON.replaceNumber, one, three]
  rfl

end RegexRel.MatchRelF3
