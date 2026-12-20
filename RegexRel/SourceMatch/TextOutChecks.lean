module

public import RegexRel.SourceMatch.TextOutTrace
public import RegexRel.SourceMatch.TextOutFormat

/-! Positive and negative observations at the print boundary. The timing
marker can be user data in a compact report. Successful printing therefore
does not imply that a decoder can recover every original subject. -/

@[expose] public section
namespace RegexRel.SourceMatch.TextOut

open MatchJSON (Decision Document Text Phases lit sum quoted)
open MatchCLI (Reply utf elapsed FitsTime)
open MatchText (metrics slot)
open MatchRelA4CliDraft (fixtureReply)

theorem old_irrelevant (q : Quote) (stats : Bool) (r : Reply) (x y : Nat) :
    run q stats r x = run q stats r y := by
  rw [run_control, run_control, MatchRelA4CliTiming.pinned_finalizer_exact,
    MatchRelA4CliTiming.pinned_finalizer_exact]

theorem compact_fallback (q : Quote) (d : Document) (s : String)
    (yes : d.pre.d = .yes s) (failed : q s = none) :
    draft q false (.normal d) = lit "YES\nmatched input: <invalid>\n" := by
  simp only [draft, lines, pushDiagnostic, startLines, fields, yes, escape, failed]
  rfl

theorem fallback_printed (q : Quote) (d : Document) (s : String)
    (yes : d.pre.d = .yes s) (failed : q s = none) (old : Nat)
    (fits : FitsTime (.result (.normal d))) :
    run q false (.normal d) old = some "YES\nmatched input: <invalid>\n".toUTF8 := by
  unfold FitsTime at fits
  rw [run_control, MatchRelA4CliTiming.pinned_finalizer_exact, MatchText.elapsed_metrics,
    ite_eq_left fits, compact_fallback q d s yes failed]
  have miss : MatchText.locate slot (lit "YES\nmatched input: <invalid>\n") = none :=
    by decide +kernel
  rw [MatchText.finishText, MatchText.replaceLast, miss]
  change some (lit "YES\nmatched input: <invalid>\n").utf8Encode = _
  rw [← String.toByteArray_ofList, lit, String.ofList_toList]
  rfl

theorem stats_metadata {x y : Document} (old other : Nat)
    (xf : FitsTime (.result (.normal x))) (yf : FitsTime (.result (.normal y))) :
    run successfulQuote true (.normal x) old = run successfulQuote true (.normal y) other ↔
    x.pre.d = y.pre.d ∧ metrics (.normal x) = metrics (.normal y) := by
  unfold FitsTime at xf yf
  rw [run_rendered, run_rendered, ite_eq_left xf, ite_eq_left yf, Option.some.injEq,
    MatchText.byte_eq, MatchText.normal_eq]

theorem compact_faithful (d : Document) (s : String) (positive : Bool)
    (kind : d.pre.d = (if positive then .yes s else .no s))
    (fits : FitsTime (.result (.normal d))) (old : Nat) :
    run successfulQuote false (.normal d) old = some (utf (if positive then
      MatchText.yesLead ++ (quoted s ++ ['\n']) else MatchText.noLead ++ (lit s ++ ['\n']))) ↔
    MatchText.Absent slot s.toList := by
  unfold FitsTime at fits
  rw [run_rendered, ite_eq_left fits, Option.some.injEq, MatchText.bytes, MatchCLI.utf_inj]
  cases positive
  · exact MatchText.no_faithful d s kind
  · exact MatchText.yes_faithful d s kind

/-- A mutation that searches only if a stats line was requested succeeds
exactly when verbose or marker-free. Includes unsupported messages. -/
theorem guarded_mutation (stats : Bool) (r : Reply) (old : Nat) (fits : FitsTime (.result r)) :
    run successfulQuote stats r old = some (utf (MatchText.guarded stats r)) ↔
      MatchText.verbose stats r = true ∨ MatchText.Absent slot (MatchText.payload r) := by
  unfold FitsTime at fits
  rw [run_rendered, ite_eq_left fits, Option.some.injEq, MatchText.bytes, MatchCLI.utf_inj,
    MatchText.compatible]

/-- At any fixed in-range timing, a subject spelling the marker and one
spelling that timing line give identical compact bytes, for each definite
verdict. Stats separate them, even at that same timing. -/
theorem marker_collision (positive : Bool) (m : MatchText.Metrics)
    (room : sum m.2.1 m.2.2 < 2^128) (old : Nat) :
    let a := String.ofList slot
    let b := String.ofList (MatchText.timing m.2.1 m.2.2)
    let response := fun s => Reply.normal
      (MatchText.sample (if positive then .yes s else .no s) m)
    a ≠ b ∧
      run successfulQuote false (response a) old = run successfulQuote false (response b) old ∧
      run successfulQuote true (response a) old ≠ run successfulQuote true (response b) old := by
  let a := String.ofList slot
  let b := String.ofList (MatchText.timing m.2.1 m.2.2)
  let doc := fun s => MatchText.sample (if positive then .yes s else .no s) m
  have fits : ∀ s, FitsTime (.result (.normal (doc s))) := fun _ => room
  obtain ⟨different,same⟩ := MatchText.unconditional_collision m
  refine ⟨different, ?_, ?_⟩
  · have left := fits a
    have right := fits b
    unfold FitsTime at left right
    change run successfulQuote false (.normal (doc a)) old =
      run successfulQuote false (.normal (doc b)) old
    rw [run_rendered, run_rendered, ite_eq_left left, ite_eq_left right, Option.some.injEq,
      MatchText.byte_eq]
    unfold doc
    cases positive
    · rw [MatchText.no_text _ a rfl, MatchText.no_text _ b rfl]
      exact congrArg (fun s => MatchText.noLead ++ (lit s ++ ['\n'])) same
    · rw [MatchText.yes_text _ a rfl, MatchText.yes_text _ b rfl]
      exact congrArg (fun s => MatchText.yesLead ++ (quoted s ++ ['\n'])) same
  · intro sameBytes
    have d := ((stats_metadata old old (fits a) (fits b)).mp sameBytes).1
    unfold doc at d
    cases positive
    · exact different (Decision.no.inj d)
    · exact different (Decision.yes.inj d)

def tricky : String := "雪\n\"\\\t"

theorem quoted_vs_raw :
    draft successfulQuote false (fixtureReply (.yes tricky)) =
      lit "YES\nmatched input: \"雪\\n\\\"\\\\\\t\"\n" ∧
    draft successfulQuote false (fixtureReply (.no tricky)) =
      lit "NO\nreason: input does not belong to the language\ninput: 雪\n\"\\\t\n" := by
  decide +kernel

theorem non_ascii_span :
    diagnosticBytes [] (.frontend ⟨.syntax, 3, 4, "雪", some "λ"⟩) =
      utf (lit "input error [syntax] at bytes 3..4: 雪\nhint: λ\n") := by
  rw [diagnostic_lf, MatchCLI.utf_inj]
  have three : MatchJSON.dec 3 = ['3'] := by
    rw [MatchJSON.dec, Nat.toDigits_of_lt_base (by decide)]
    simp
  have four : MatchJSON.dec 4 = ['4'] := by
    rw [MatchJSON.dec, Nat.toDigits_of_lt_base (by decide)]
    simp
  simp only [diagnosticError, frontendMessage, three, four]
  rfl

end RegexRel.SourceMatch.TextOut
