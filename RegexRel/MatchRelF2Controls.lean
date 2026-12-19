module

public import RegexRel.MatchRelF2Bytes

@[expose] public section
namespace RegexRel.MatchRelF2

open MatchJSON MatchCLI

theorem escaped_positive_fields (settings : Settings) (counters : Counters) (phases : Phases)
    (renderingMs : Nat) :
    let x : Document := ⟨⟨.yes "\"雪\n", settings, counters, phases⟩, renderingMs⟩
    MatchText.bytes false (.normal x) =
      "YES\nmatched input: \"\\\"雪\\n\"\n".toByteArray ∧
    decision.emit x.pre.d =
      lit "\"YES\",\n  \"witness\": {\n    \"value\": \"\\\"雪\\n\",\n    \"relation\": \"in_language\",\n    \"codepoints\": 3\n  },\n  \"diagnostic\": {\n    \"id\": \"match.yes\",\n    \"message\": \"input belongs to the language\",\n" := by
  have quotedSubject : quoted "\"雪\n" = lit "\"\\\"雪\\n\"" := by decide +kernel
  have exactCount : dec "\"雪\n".length = lit "3" := by
    change dec 3 = lit "3"
    rw [dec, Nat.toDigits_of_lt_base (by decide)]
    change [Nat.digitChar 3] = ['3']
    simp
  dsimp only
  constructor
  · rw [MatchText.bytes, (MatchText.yes_faithful _ _ rfl).mpr
      (MatchText.clear_absent MatchText.slot_ne (by decide +kernel)), quotedSubject]
    rfl
  · change lit "\"YES\",\n  \"witness\": {\n    \"value\": " ++
      ((quoted "\"雪\n" ++ [',']) ++ yesSuffix "\"雪\n") = _
    rw [quotedSubject, yesSuffix, exactCount]
    rfl

set_option maxRecDepth 600 in
theorem escaped_negative_omits_witness :
    decision.emit (.no "\"雪\n") =
      lit "\"NO\",\n  \"diagnostic\": {\n    \"id\": \"match.no\",\n    \"message\": \"input does not belong to the language\",\n    \"input\": \"\\\"雪\\n\",\n" := by
  have quotedSubject : quoted "\"雪\n" = lit "\"\\\"雪\\n\"" := by decide +kernel
  change lit "\"NO\",\n  \"diagnostic\": {\n    \"id\": \"match.no\",\n    \"message\": \"input does not belong to the language\",\n    \"input\": " ++
    ((quoted "\"雪\n" ++ [',']) ++ ['\n']) = _
  rw [quotedSubject]
  rfl

/-- Distinct affirmative witnesses can emit the same compact process bytes
because of the terminal timing marker. Stats and JSON preserve the distinction. -/
theorem compact_text_ambiguity (ci : CI) (m : MatchText.Metrics)
    (fits : sum m.2.1 m.2.2 < 2 ^ 128) :
    ∃ a b : String, a ≠ b ∧
      let x := Outcome.result (.normal (MatchText.sample (.yes a) m))
      let y := Outcome.result (.normal (MatchText.sample (.yes b) m))
      render false false ci x = render false false ci y ∧
      render false true ci x ≠ render false true ci y ∧
      render true false ci x ≠ render true false ci y := by
  obtain ⟨a, b, different, compact, verbose⟩ := MatchText.yes_collision m
  let x := MatchText.sample (.yes a) m
  let y := MatchText.sample (.yes b) m
  have fx : elapsed (.result (.normal x)) < 2 ^ 128 := fits
  have fy : elapsed (.result (.normal y)) < 2 ^ 128 := fits
  refine ⟨a, b, different, ?_, ?_, ?_⟩
  · rw [render_bytes_exact, render_bytes_exact, ite_eq_left fx, ite_eq_left fy]
    exact congrArg (fun t => Except.ok (report ci .yes (utf t))) compact
  · rw [render_bytes_exact, render_bytes_exact, ite_eq_left fx, ite_eq_left fy]
    intro eq
    have out := congrArg Process.out (Except.ok.inj eq)
    exact verbose ((utf_inj ..).mp out)
  · rw [render_bytes_exact, render_bytes_exact, ite_eq_left fx, ite_eq_left fy]
    intro eq
    have out : encode x = encode y := congrArg Process.out (Except.ok.inj eq)
    have doc := Option.some.inj ((decode_encode x).symm.trans
      ((congrArg decode out).trans (decode_encode y)))
    exact different (Decision.yes.inj (congrArg (fun d => d.pre.d) doc))

theorem u128_render_boundary (json stats : Bool) (ci : CI) (front : Front)
    (baseFits : Fits128 front.phases 0) :
    let last : Reply := .normal ⟨front, available front.phases - 1⟩
    let overflow : Reply := .normal ⟨front, available front.phases⟩
    (∃ exact, render json stats ci (.result last) = .ok exact) ∧
      render json stats ci (.result overflow) = .error .timingOverflow := by
  obtain ⟨last, overflow⟩ := tight_budget front.phases baseFits
  dsimp only
  refine ⟨?_, (timing_boundary ..).mpr (Nat.le_of_not_gt overflow)⟩
  have bound : elapsed (.result (.normal ⟨front, available front.phases - 1⟩)) < 2 ^ 128 := last
  rw [render_bytes_exact, ite_eq_left bound]
  exact ⟨_, rfl⟩

end RegexRel.MatchRelF2
