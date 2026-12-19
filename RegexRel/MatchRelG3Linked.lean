module

public import RegexRel.MatchRelG3Domain
public import RegexRel.MatchRelA4Linked

@[expose] public section
namespace RegexRel.MatchRelG3Linked
open MatchConfig (Job request)
open MatchRelG3Domain (Receipt Admissible Certified)
open MatchRelA4Linked (replay bit)
open MatchOrient (Run)
open MatchSource (Samples)
open RustPublicParsedMatch (sourceWord)

def Linked (j : Job) (recpt : Receipt) : Prop :=
  replay recpt.analysis.graph j.rs.stateSlots (sourceWord j.subject) =
    some (MatchRelA4Matches.resultOf 0 recpt.validator) ∧
  bit j.rs.stateSlots recpt.analysis.graph j.subject = some recpt.validator.exit.bit

variable {j : Job} {ext : RegexConfig.Error → String} {sel : RegexConfig.Selection}
  {run : Run} {samples : Samples}

theorem certified_linked {r : Receipt} (ok : Certified ext j sel run samples r) : Linked j r := by
  obtain ⟨_,rel,checked⟩ := ok
  obtain ⟨ready,_⟩ := rel.compiled
  have wf := ready.2.1
  have validated := checked.replay
  rw [MatchRelA4.replayImage_eq] at validated
  simp only [Linked, bit, MatchRelA4Linked.replay_exact wf wf.stateSlots, validated,
    Option.map_some, MatchRelA4Matches.result_bit, and_self]

/-- All selections share the same original-subject independent validator.
    Its decoded program is also run on executions where the worker refuses.
    This is a mathematical cross-check, without assuming that the Rust public
    path actually invokes validation after an inconclusive answer. -/
theorem match_release_linked (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (ext : RegexConfig.Error → String) (sel : RegexConfig.Selection)
    (run : Run) (samples : Samples) :
    Admissible ext j ↔ ∃! r, Certified ext j sel run samples r ∧ Linked j r := by
  constructor
  · intro admitted
    obtain ⟨r,ok,unique⟩ :=
      (MatchRelG3Domain.certified_domain platform typed ext sel run samples).mp admitted
    exact ⟨r,⟨ok,certified_linked ok⟩,fun _ other => unique _ other.1⟩
  · rintro ⟨r,⟨cert,_⟩,_⟩
    exact ⟨r.config,r.header,cert.1,
      MatchRelG3Domain.receipt_implies_admission platform typed cert.1 cert.2.1⟩

theorem definitive_iff_linked {r : Receipt} (ok : Certified ext j sel run samples r)
    (answer : Bool) :
    r.analysis.observation.data.verdict = (if answer then .yes else .no) ↔
      r.analysis.profile.Fits samples (request j r.config).cap (request j r.config).deadline ∧
      bit j.rs.stateSlots r.analysis.graph j.subject = some answer := by
  rw [(certified_linked ok).2, Option.some.injEq]
  cases answer
  · exact ok.2.2.no
  · exact ok.2.2.yes

end RegexRel.MatchRelG3Linked
