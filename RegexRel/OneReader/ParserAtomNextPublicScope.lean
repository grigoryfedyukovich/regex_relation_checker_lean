import RegexRel.OneReader.ParserAtomNextPublicConfig
import RegexRel.SourceMatch.Budget
import RegexRel.MatchRelA3Counters

namespace RegexRel.OneReader.ParserGroup
open RustParserStream
open MatchRelG3RawNfa (NativeConfig)
open SourceMatch
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

private theorem indexList_length (offset : Nat) (chars : List Char) :
    (charIndicesFrom offset chars).length = chars.length := by
  induction chars generalizing offset with
  | nil => rfl
  | cons c rest ih => simp [charIndicesFrom,ih]

theorem nativeParserScopeFits (cfg : NativeConfig) (texts : List String)
    (scope : SourceMatch.Scope.Canonical cfg texts) (input : String) (member : input ∈ texts) :
    (charIndices input).length < 2^64 ∧ input.toList.length+2 < 2^64 ∧ input.utf8ByteSize < 2^64 := by
  have bytes := scope.bytes input member
  have scalar : input.toList.length ≤ input.utf8ByteSize := by
    simpa [RustSearchWitness.decode] using MatchRelA3Counters.scalar_count_le_utf8_bytes input
  have idx : (charIndices input).length = input.toList.length := indexList_length 0 input.toList
  omega

/-- The certified public request-size scope already proves all parser
machine-word hypotheses; no new parser fit premise is imposed on the
public Match entry. E3 service fidelity and the separate external
source-safety/capture gate remain the original release boundaries. -/
theorem sccRanked_checked_scopedNative {img : Array String} (gate : sccCheck img = true)
    (cfg : NativeConfig) (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (input : String) (member : input ∈ texts) :
    let config := BaseReport.configValue cfg.settings
    ∃ schedule, ∀ id pos, pos ≤ input.toList.length →
      ∀ fuel, 6*(input.toList.length-pos)+3 ≤ fuel →
      SccSiteRefines cfg.policy input config fuel id pos
        (checkedPublicScc img schedule (4*input.toList.length+5) id (Owner input pos config)) := by
  obtain ⟨indices,scalar,bytes⟩ := nativeParserScopeFits cfg texts scope input member
  exact sccRanked_checked_native gate cfg input indices scalar bytes

theorem sccRanked_checked_scopedFull {img : Array String} (gate : sccCheck img = true)
    (cfg : NativeConfig) (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (input : String) (member : input ∈ texts) :
    let config := fullParserConfig cfg
    ∃ schedule, ∀ id pos, pos ≤ input.toList.length →
      ∀ fuel, 6*(input.toList.length-pos)+3 ≤ fuel →
      SccSiteRefines cfg.policy input config fuel id pos
        (checkedPublicScc img schedule (4*input.toList.length+5) id (Owner input pos config)) := by
  obtain ⟨indices,scalar,bytes⟩ := nativeParserScopeFits cfg texts scope input member
  obtain ⟨schedule,ran⟩ := sccRanked_checked_leafCfg gate cfg.policy (nativePolicy_fields cfg).2.2.2 input
    (.nat cfg.cap.toNat) (.nat cfg.deadline.toNat) (.nat cfg.repeatLimit.toNat) [.int cfg.ciExit.toInt] indices scalar bytes
  refine ⟨schedule,?_⟩
  intro id pos inside fuel enough
  rw [checkedPublicScc_fullNative]
  change SccSiteRefines cfg.policy input (fullParserConfig cfg) fuel id pos
    (checkedScc img cfg.repeatLimit.toNat schedule (4*input.toList.length+5) id (Owner input pos (fullParserConfig cfg)))
  rw [←(nativePolicy_fields cfg).2.2.1]
  exact ran id pos inside fuel enough

end RegexRel.OneReader.ParserGroup
