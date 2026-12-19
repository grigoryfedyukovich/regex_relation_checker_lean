module

public import RegexRel.MatchRelA4OutputCapacity

@[expose] public section
namespace RegexRel.MatchRelA4JsonCapacity

open MatchJSON (Text dec sum assembled marker rendering total sectionToTotal)
open MatchCLI (Reply)
open MatchRelA4OutputCapacity (bytes bytes_append utf_bytes decimal_width)
open MatchRelF3 (jsonDraft jsonBytes)
open MatchRelA4CliJson (runPatch runPatches pinnedJson)

set_option maxRecDepth 8192


theorem split_marker_range (head field tail : Text) (nonempty : field ≠ []) :
    MatchBytes.safeRange (head ++ (field ++ tail)).utf8Encode
      (bytes head) (bytes head + bytes field) = true := by
  have hit := MatchBytes.text_hit head field tail
  obtain ⟨left, right⟩ := MatchBytes.aligned nonempty hit
  apply (MatchBytes.safe_iff ..).mpr
  exact ⟨Nat.le_add_right .., hit.1, MatchBytes.boundary_left left, MatchBytes.boundary_right right⟩

theorem prefix_byte_monotone {a b : Text} (isPrefix : a <+: b) : bytes a ≤ bytes b := by
  obtain ⟨tail, rfl⟩ := isPrefix
  rw [bytes_append]
  exact Nat.le_add_right ..

theorem clear_suffix (field before after : Text)
    (clean : MatchJSON.clear field (before ++ after) = true) : MatchJSON.clear field after = true := by
  induction before with
  | nil => exact clean
  | cons c before ih => exact ih ((MatchJSON.clear_cons ..).1 clean).2

theorem first_marker_hit (head field tail : Text) (nonempty : field ≠ [])
    (clean : MatchJSON.clear field head = true) :
    MatchBytes.Hit (head ++ (field ++ tail)).utf8Encode field.utf8Encode (bytes head) ∧
      ∀ i, MatchBytes.Hit (head ++ (field ++ tail)).utf8Encode field.utf8Encode i → bytes head ≤ i := by
  refine ⟨MatchBytes.text_hit head field tail, ?_⟩
  intro i hit
  obtain ⟨before, after, eq, offset⟩ := MatchBytes.hit_to_text nonempty hit
  change bytes before = i at offset
  rw [← offset]
  by_contra! earlier
  have first : head <+: head ++ (field ++ tail) := ⟨_, rfl⟩
  have second : before <+: head ++ (field ++ tail) := ⟨_, eq.symm⟩
  rcases List.prefix_or_prefix_of_prefix first second with wrong | ordered
  · exact (Nat.not_le_of_lt earlier) (prefix_byte_monotone wrong)
  · obtain ⟨remains, rfl⟩ := ordered
    have nonemptyRest : remains ≠ [] := by
      rintro rfl
      rw [List.append_nil] at earlier
      omega
    have restClear := clear_suffix field before remains clean
    have split := List.append_cancel_left (by
      simpa only [List.append_assoc] using eq)
    cases remains with
    | nil => contradiction
    | cons c remains =>
      have rejected := MatchJSON.no_hit ((MatchJSON.clear_cons ..).1 restClear).1 (field ++ tail)
      exact rejected (by rw [split]; simp)

/-- The UTF-8 boundaries are the ones of the matched field even when a
    multibyte character lies in the surrounding string. -/
theorem splice_byte_length (head field replacement tail : Text) :
    bytes (head ++ (replacement ++ tail)) + bytes field =
      bytes (head ++ (field ++ tail)) + bytes replacement := by
  simp only [bytes_append]
  omega

def reportLead (b : RegexConfig.Backend) (mode : MatchOrient.Mode) (reply : Reply) :=
  MatchJSON.cat (MatchRelF3.selectedHeader b mode) (MatchRelF3.replyBody reply)

def suffix (b : RegexConfig.Backend) (mode : MatchOrient.Mode) (reply : Reply) : Text :=
  '\n' :: MatchRelF3.selectedSemantics b mode (MatchRelF3.dotSetting reply)

def intermediate (b : RegexConfig.Backend) (mode : MatchOrient.Mode) (reply : Reply)
    (old current : Nat) : Text :=
  let phases := (MatchText.metrics reply).2.1
  assembled (reportLead b mode reply) current (sum phases old) (suffix b mode reply)

theorem first_patch_byte_count (b : RegexConfig.Backend) (mode : MatchOrient.Mode)
    (reply : Reply) (old current : Nat) :
    runPatch pinnedJson.renderingKey old current (jsonDraft b mode reply old) =
      .ok (intermediate b mode reply old current) ∧
    bytes (intermediate b mode reply old current) + bytes (dec old) =
      bytes (jsonDraft b mode reply old) + bytes (dec current) := by
  constructor
  · simp only [runPatch, pinnedJson, jsonDraft, intermediate, reportLead, suffix]
    have exactPatch := MatchJSON.first_patch (reportLead b mode reply) old current
      (sum (MatchText.metrics reply).2.1 old) (suffix b mode reply)
    simp only [rendering, reportLead, suffix] at exactPatch
    rw [exactPatch]
  · simp only [intermediate, jsonDraft, reportLead, suffix, assembled, bytes_append]
    omega

theorem second_patch_byte_count (b : RegexConfig.Backend) (mode : MatchOrient.Mode)
    (reply : Reply) (old current : Nat) :
    let phases := (MatchText.metrics reply).2.1
    runPatch pinnedJson.totalKey (sum phases old) (sum phases current)
        (intermediate b mode reply old current) = .ok (jsonDraft b mode reply current) ∧
    bytes (jsonDraft b mode reply current) + bytes (dec (sum phases old)) =
      bytes (intermediate b mode reply old current) + bytes (dec (sum phases current)) := by
  constructor
  · simp only [runPatch, pinnedJson, jsonDraft, intermediate, reportLead, suffix]
    have exactPatch := MatchJSON.second_patch (reportLead b mode reply) current
      (sum (MatchText.metrics reply).2.1 old) (sum (MatchText.metrics reply).2.1 current)
      (suffix b mode reply)
    simp only [total, reportLead, suffix] at exactPatch
    rw [exactPatch]
  · simp only [intermediate, jsonDraft, reportLead, suffix, assembled, bytes_append]
    omega

theorem selected_marker_ranges (b : RegexConfig.Backend) (mode : MatchOrient.Mode)
    (reply : Reply) (old current : Nat) :
    let lead := reportLead b mode reply
    let phases := (MatchText.metrics reply).2.1
    let first := bytes lead.text
    let second := bytes (sectionToTotal lead current)
    MatchBytes.safeRange (jsonDraft b mode reply old).utf8Encode
      first (first + bytes (marker rendering ++ dec old)) = true ∧
    MatchBytes.safeRange (intermediate b mode reply old current).utf8Encode
      second (second + bytes (marker total ++ dec (sum phases old))) = true := by
  constructor
  · unfold jsonDraft assembled
    exact split_marker_range _ _ _ (by simp [marker])
  · unfold intermediate
    dsimp only
    rw [MatchJSON.separate_total]
    exact split_marker_range _ _ _ (by simp [marker])

theorem selected_markers_first (b : RegexConfig.Backend) (mode : MatchOrient.Mode)
    (reply : Reply) (old current : Nat) :
    let lead := reportLead b mode reply
    let phases := (MatchText.metrics reply).2.1
    (∀ i, MatchBytes.Hit (jsonDraft b mode reply old).utf8Encode
      (marker rendering ++ dec old).utf8Encode i → bytes lead.text ≤ i) ∧
    (∀ i, MatchBytes.Hit (intermediate b mode reply old current).utf8Encode
      (marker total ++ dec (sum phases old)).utf8Encode i → bytes (sectionToTotal lead current) ≤ i) := by
  constructor
  · unfold jsonDraft assembled
    exact (first_marker_hit _ _ _ (by simp [marker])
      (MatchJSON.clear_extend (reportLead b mode reply).safe.1 _)).2
  · unfold intermediate
    dsimp only
    rw [MatchJSON.separate_total]
    exact (first_marker_hit _ _ _ (by simp [marker])
      (MatchJSON.clear_extend (MatchJSON.safe_to_total _ _) _)).2

/-- A preallocated capacity covers every emitted chunk reportLead. Native
    allocation and short-write behavior are separate from this length check. -/
theorem fits_all_chunk_prefixes (chunks : List Text) (cap : Nat)
    (fits : bytes chunks.flatten ≤ cap) :
    ∀ first last, chunks = first ++ last → bytes first.flatten ≤ cap := by
  intro first last eq
  rw [eq, List.flatten_append, bytes_append] at fits
  exact Nat.le_trans (Nat.le_add_right ..) fits

/-- The bound on the actual Serde draft is also a bound on every
    completed formatter chunk-write prefix of the same draft. -/
theorem captured_chunk_capacity (b : RegexConfig.Backend) (mode : MatchOrient.Mode)
    (reply : Reply) (old cap : Nat) (room : bytes (jsonDraft b mode reply old) ≤ cap) :
    let call := MatchRelA4CliJson.capturedSerde b mode reply old (sum (MatchText.metrics reply).2.1 old)
    ∃ final chunks, MatchRelA4Numeric.render MatchRelA4PrettyFormatter.pinnedPlan 8 ⟨0, false⟩
        (MatchRelA4PrettyJson.report call) = some (⟨0, final⟩, chunks) ∧
      chunks.flatten = jsonDraft b mode reply old ∧
      (∀ first last, chunks = first ++ last → bytes first.flatten ≤ cap) := by
  dsimp only
  let call := MatchRelA4CliJson.capturedSerde b mode reply old (sum (MatchText.metrics reply).2.1 old)
  obtain ⟨final, chunks, steps, _⟩ := MatchRelA4PrettyFormatter.compiled_render 8 ⟨0, false⟩
    (MatchRelA4PrettyJson.report call) (by decide)
  have rendered := MatchRelA4PrettyFormatter.captured_container_pretty_exact b mode reply old
  change MatchRelA4PrettyFormatter.capturedContainerPretty call = .ok (jsonDraft b mode reply old) at rendered
  unfold MatchRelA4PrettyFormatter.capturedContainerPretty at rendered
  rw [steps] at rendered
  have same := Except.ok.inj rendered
  exact ⟨final, chunks, by rwa [MatchRelA4Numeric.render_numeric_exact], same,
    fits_all_chunk_prefixes chunks cap (by rwa [same])⟩

/-- Relative to a concrete draft, the first replacement needs at most 38
    further bytes and both replacements together need at most 76. The
    terminating LF is accounted for only in the wire length. -/
theorem selected_json_capacity (b : RegexConfig.Backend) (mode : MatchOrient.Mode)
    (reply : Reply) (old : Nat) (fits : MatchCLI.FitsTime (.result reply))
    (cap : Nat) (room : bytes (jsonDraft b mode reply old) + 77 ≤ cap)
    (addressable : cap < 2^64) :
    let metric := MatchText.metrics reply
    let lead := reportLead b mode reply
    let current := metric.2.2
    bytes (intermediate b mode reply old current) ≤ cap ∧
    (jsonBytes b mode reply).size ≤ cap ∧
    bytes lead.text + bytes (marker rendering ++ dec old) < 2^64 ∧
    bytes (sectionToTotal lead current) + bytes (marker total ++ dec (sum metric.2.1 old)) < 2^64 := by
  dsimp only
  let metric := MatchText.metrics reply
  have time : sum metric.2.1 metric.2.2 < 2^128 := by
    rwa [MatchText.elapsed_metrics]
  have render : metric.2.2 < 2^128 := by
    unfold sum at time
    omega
  have oldAtLeast (n : Nat) : 1 ≤ bytes (dec n) := by
    rw [MatchRelA4OutputCapacity.decimal_bytes, dec]
    exact Nat.length_toDigits_pos
  have newRendering := (decimal_width _ render).2
  have newTotal := (decimal_width _ time).2
  have passOne := (first_patch_byte_count b mode reply old metric.2.2).2
  have passTwo := (second_patch_byte_count b mode reply old metric.2.2).2
  have intermediateFits : bytes (intermediate b mode reply old metric.2.2) ≤ cap := by
    have := oldAtLeast old
    omega
  have wire : (jsonBytes b mode reply).size = bytes (jsonDraft b mode reply metric.2.2) + 1 := by
    rw [jsonBytes, utf_bytes, bytes_append]
    rfl
  have pair := selected_marker_ranges b mode reply old metric.2.2
  have endsOne := ((MatchBytes.safe_iff ..).mp pair.1).2.1
  have endsTwo := ((MatchBytes.safe_iff ..).mp pair.2).2.1
  refine ⟨intermediateFits, ?_, endsOne.trans_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right ..) room) addressable),
    endsTwo.trans_lt (intermediateFits.trans_lt addressable)⟩
  rw [wire]
  have oldR := oldAtLeast old
  have oldT := oldAtLeast (sum (MatchText.metrics reply).2.1 old)
  change bytes (dec (sum (MatchText.metrics reply).2.1 metric.2.2)) ≤ 39 at newTotal
  omega

/-- When all preceding phases have zero cost, the maximum u128
    rendering time takes both values from one digit to 39. The final
    LF accounts for the remaining byte. -/
theorem json_growth_bound_attained (b : RegexConfig.Backend) (mode : MatchOrient.Mode)
    (reply : Reply) (initial : (MatchText.metrics reply).2.1 = ⟨0, 0, 0, 0, 0⟩)
    (maximal : (MatchText.metrics reply).2.2 = 2^128 - 1) :
    (jsonBytes b mode reply).size = bytes (jsonDraft b mode reply 0) + 77 := by
  let metric := MatchText.metrics reply
  have zeroTotal : sum metric.2.1 0 = 0 := by rw [initial]; rfl
  have same : sum metric.2.1 metric.2.2 = metric.2.2 := by rw [initial]; simp [sum]
  have passOne := (first_patch_byte_count b mode reply 0 metric.2.2).2
  have passTwo := (second_patch_byte_count b mode reply 0 metric.2.2).2
  have zeroWidth : bytes (dec 0) = 1 := by
    rw [MatchRelA4OutputCapacity.decimal_bytes, dec, Nat.toDigits_zero]
    rfl
  have maxWidth : bytes (dec (2^128 - 1)) = 39 := by
    rw [MatchRelA4OutputCapacity.decimal_bytes, dec]
    have high := (Nat.length_toDigits_le_iff (b := 10) (k := 39) (by decide) (by decide)).2
      (by decide : 2^128 - 1 < 10^39)
    have low : ¬(Nat.toDigits 10 (2^128 - 1)).length ≤ 38 := by
      intro h
      have impossible := (Nat.length_toDigits_le_iff (by decide) (by decide)).1 h
      exact (by decide : ¬2^128 - 1 < 10^38) impossible
    omega
  change bytes (jsonDraft b mode reply metric.2.2) + bytes (dec (sum metric.2.1 0)) =
    bytes (intermediate b mode reply 0 metric.2.2) + bytes (dec (sum metric.2.1 metric.2.2)) at passTwo
  rw [zeroTotal, same, maximal, maxWidth, zeroWidth] at passTwo
  rw [maximal, maxWidth, zeroWidth] at passOne
  rw [jsonBytes, utf_bytes, bytes_append, maximal, show bytes ['\n'] = 1 by decide +kernel]
  omega

end RegexRel.MatchRelA4JsonCapacity
