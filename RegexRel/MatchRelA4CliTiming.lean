module

public import RegexRel.MatchRelA4CliTimingImage
public import RegexRel.MatchRelA4ReportLeaves

@[expose] public section
namespace RegexRel.MatchRelA4CliTiming

open MatchJSON (Text Phases lit dec sum)
open MatchCLI (Reply utf)
open MatchRelA4ReportLeaves (refreshTotal refresh_total_exact)

def Finalizer.patch (flow : Finalizer) (draft timing : Text) : Option ByteArray :=
  match flow.order with
  | .last => MatchBytes.patchBytes (utf draft) (utf (lit flow.marker)) (utf timing)
  | .first =>
    let edited := MatchText.replaceLast (lit flow.marker).reverse timing.reverse draft.reverse
    some (utf edited.reverse)

/-- Finalize the draft using the observed rendering milliseconds. Overflow
    interrupts at refresh before a marker scan can change any output. -/
def finalizeText (flow : Finalizer) (formatter : TimingLine) (draft : Text)
    (phases : Phases) (rendering oldTotal : Nat) : Option ByteArray := do
  let total ← refreshTotal phases rendering oldTotal
  flow.patch draft (formatter.render (timingInputs phases rendering total))

theorem pinned_finalizer_exact (draft : Text) (phases : Phases) (rendering oldTotal : Nat) :
    finalizeText pinnedFinalizer pinnedTimingLine draft phases rendering oldTotal =
      if sum phases rendering < 2^128 then
        some (MatchText.finishText phases rendering draft).utf8Encode
      else none := by
  unfold finalizeText
  rw [refresh_total_exact]
  split
  · simp only [Option.bind_eq_bind, Option.bind_some, pinned_timing_line_exact]
    simp only [Finalizer.patch, pinnedFinalizer, utf, String.toByteArray_ofList]
    change MatchBytes.patchBytes draft.utf8Encode MatchText.slot.utf8Encode
      (MatchText.timing phases rendering).utf8Encode = _
    exact MatchBytes.refined _ _ _ MatchText.slot_ne
  · rfl

theorem pinned_text_output (stats : Bool) (reply : Reply) (oldTotal : Nat) :
    let phases := (MatchText.metrics reply).2.1
    let rendering := (MatchText.metrics reply).2.2
    finalizeText pinnedFinalizer pinnedTimingLine (MatchText.beforeTiming stats reply)
      phases rendering oldTotal =
      if sum phases rendering < 2^128 then some (MatchText.bytes stats reply) else none := by
  dsimp only
  rw [pinned_finalizer_exact]
  rw [MatchText.bytes, MatchCLI.utf, String.toByteArray_ofList, MatchText.render]

/-- The matched marker starts and ends at UTF-8 boundaries, and the
    checked pointer-sized addition is exact for an addressable draft. -/
theorem marker_range_safe (draft : Text) (i : Nat)
    (found : MatchBytes.rfind draft.utf8Encode MatchText.slot.utf8Encode = some i)
    (fits : draft.utf8Encode.size < 2^64) :
    MatchBytes.safeRange draft.utf8Encode i (i + MatchText.slot.utf8Encode.size) = true ∧
      i + MatchText.slot.utf8Encode.size < 2^64 := by
  have hit := ((MatchBytes.rfind_some ..).mp found).1
  exact ⟨MatchBytes.search_safe ByteArray.isValidUTF8_utf8Encode ByteArray.isValidUTF8_utf8Encode found,
    hit.1.trans_lt fits⟩

private theorem dec_one : dec 1 = ['1'] := by
  rw [dec, Nat.toDigits_of_lt_base (by decide)]
  simp

private theorem dec_two : dec 2 = ['2'] := by
  rw [dec, Nat.toDigits_of_lt_base (by decide)]
  simp

theorem timing_input_mutation_distinguished :
    pinnedTimingLine.render [1, 1, 1, 1, 1, 2, 1] ≠
      wrongTimingField.render [1, 1, 1, 1, 1, 2, 1] := by
  intro same
  have read := congrArg String.ofList same
  have left : String.ofList (pinnedTimingLine.render [1, 1, 1, 1, 1, 2, 1]) =
      "timing: parse=1 ms, build=1 ms, backend=1 ms, extract=1 ms, validate=1 ms, render=2 ms, total=1 ms" := by
    simp only [TimingLine.render, pinnedTimingLine, List.flatMap_cons, List.flatMap_nil,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      dec_one, dec_two]
    decide +kernel
  have right : String.ofList (wrongTimingField.render [1, 1, 1, 1, 1, 2, 1]) =
      "timing: parse=1 ms, build=1 ms, backend=1 ms, extract=1 ms, validate=1 ms, render=1 ms, total=1 ms" := by
    simp only [TimingLine.render, wrongTimingField, List.flatMap_cons, List.flatMap_nil,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, dec_one]
    decide +kernel
  rw [left, right] at read
  contradiction

theorem first_match_mutation_distinguished :
    let text := lit "input: __REGEXREL_TIMING_LINE__\n__REGEXREL_TIMING_LINE__\n"
    let line := lit "timing"
    pinnedFinalizer.patch text line = some (lit "input: __REGEXREL_TIMING_LINE__\ntiming\n").utf8Encode ∧
    firstMatchFinalizer.patch text line = some (lit "input: timing\n__REGEXREL_TIMING_LINE__\n").utf8Encode := by
  decide +kernel

end RegexRel.MatchRelA4CliTiming
