module

public import RegexRel.SourceRelation.Checked.PeakFrontend
import RegexRel.SourceMatch.Trust.ClassLiveOperands

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Peak

open SourceMatch SourceMatch.Trust
open MatchRelG3RawNfa (NativeConfig)
open MatchRelC1NfaResource (requestCeiling)
open ParserClassTimeline (Cut)

private theorem no_unusable_operand (c : SiteMatch.Certificate files) (cfg : NativeConfig)
    (text : String) (width : text.utf8ByteSize < 2^64) (quota cursor : Nat) :
    Cut.unusableOperand cursor ∉ SiteMatch.reference c quota cfg text width := by
  unfold SiteMatch.reference ParserClassTimeline.cuts
  intro visit
  rcases List.mem_cons.mp visit with head | tail
  · cases head
  obtain ⟨event,_,member⟩ := List.mem_flatMap.mp tail
  unfold ParserClassTimeline.eventCuts at member
  split at member
  · exact ClassLiveOperands.unusable_cut_absent _ _ _ _ cursor quota member
  · obtain ⟨site,_,eq⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp member)
    cases eq

private theorem grammar_slots_le (text : String) (site : ParserAllocation.Site) :
    Relation42.parserSlots text site ≤ parserRequestBound text.utf8ByteSize := by
  let slots := 6 * (text.utf8ByteSize + 1) + 1
  have ceiling : slots ≤ requestCeiling 4 slots :=
    (le_max_left _ _).trans (le_max_right _ _)
  exact ceiling.trans (Nat.le_mul_of_pos_left _ (by decide))

/-- The frontend byte allowance funds every reached parser slot request and
every simultaneous class allocation at the same quota. The checked class
lowering cannot produce the defensive unusable-operand cut. -/
theorem parser_paid (c : SiteMatch.Certificate files) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) (quota : Nat)
    (room : frontendBound text.utf8ByteSize ≤ quota) (cut : Cut)
    (visit : cut ∈ SiteMatch.reference c quota cfg text width) :
    ParserClassTimeline.denied (fun _ => quota) quota cut = false := by
  have bytes : max (parserRequestBound text.utf8ByteSize) classScratchBound ≤ quota := by
    apply le_trans _ room
    unfold frontendBound parserBound
    omega
  have charge := (referenceCutBytes_le c cfg text width quota cut visit).trans bytes
  cases cut with
  | parser site =>
    have requested := referenceParserSlots c cfg text width quota site visit
    have fits := requested.trans ((grammar_slots_le text site.site).trans
      ((le_max_left _ _).trans bytes))
    exact decide_eq_false (Nat.not_lt_of_ge fits)
  | union => exact decide_eq_false (Nat.not_lt_of_ge charge)
  | close => exact decide_eq_false (Nat.not_lt_of_ge charge)
  | unusableOperand cursor => exact (no_unusable_operand c cfg text width quota cursor visit).elim

end RegexRel.SourceRelation.Checked.Peak
