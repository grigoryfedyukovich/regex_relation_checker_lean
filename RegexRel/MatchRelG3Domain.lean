module

public import RegexRel.MatchRelG3Agreement
public import RegexRel.MatchRelG3TypedCases
public import RegexRel.MatchRelA4Wired

@[expose] public section
namespace RegexRel.MatchRelG3Domain

open MatchConfig (Job Checked request startup)
open MatchRelG3 (ReleaseReceipt ModelRelease selectedIndex)
open MatchRelB4 (TextAdmitted)
open MatchOrient (Run)
open MatchSource (Samples)
open RustPublicParsedMatch (sourceWord)

variable {j : Job} {c : Checked} {ext : RegexConfig.Error → String} {header : ByteArray}
  {sel : RegexConfig.Selection} {run : Run} {samples : Samples} {r : ReleaseReceipt}

/-- The input test uses neither the worker outcome nor any supplied graph. -/
def Admissible (ext : RegexConfig.Error → String) (j : Job) : Prop :=
  ∃ c header, startup ext j = .ok (c,header) ∧ TextAdmitted j c

theorem receipt_implies_admission (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (started : startup ext j = .ok (c, header))
    (h : ModelRelease (selectedIndex sel) ext j c header sel run samples r) :
    TextAdmitted j c := by
  obtain ⟨ready,_⟩ := h.compiled
  have size := MatchArena.startup_size platform typed started
  refine (MatchRelB4.text_admitted_iff j c).mpr ⟨r.tree,h.parsed,?_⟩
  apply (MatchArena.allocated_iff size h.parsed).mp
  exact ⟨r.graph,ready, fun _ prepared => Option.some.inj (prepared.1.symm.trans ready.1)⟩

/-- The separately interpreted validator always returns a membership bit.
    The public worker can still run out of time or states. -/
structure Validated (j : Job) (c : Checked) (samples : Samples) (r : ReleaseReceipt)
    (o : MatchRelA4.Observation) : Prop where
  replay : MatchRelA4.replayImage MatchRelA1Lookup.lookupImage r.graph j.rs.stateSlots
    (sourceWord j.subject) = some o
  member : o.exit.bit = true ↔ sourceWord j.subject ∈ MatchArena.source j c
  yes : r.observation.data.verdict = .yes ↔
    r.profile.Fits samples (request j c).cap (request j c).deadline ∧ o.exit.bit = true
  no : r.observation.data.verdict = .no ↔
    r.profile.Fits samples (request j c).cap (request j c).deadline ∧ o.exit.bit = false
  unknown : r.observation.data.verdict = .unknown ↔
    ¬ r.profile.Fits samples (request j c).cap (request j c).deadline

theorem unique_validation
    (release : ModelRelease (selectedIndex sel) ext j c header sel run samples r) :
    ∃! o, Validated j c samples r o := by
  obtain ⟨o, ⟨checked, bit, _⟩, _⟩ := release.replay
  have replayed := (MatchRelA4.replayImage_eq ..).trans checked
  have v := release.route.exactVerdicts
  refine ⟨o, ⟨replayed,bit,?_,?_,v.unknown⟩,fun _ other =>
    Option.some.inj (other.replay.symm.trans replayed)⟩
  · rw [v.yes, bit]
  · rw [v.no, ← bit]
    simp

structure Receipt where
  config : Checked
  header : ByteArray
  analysis : ReleaseReceipt
  validator : MatchRelA4.Observation

def Certified (ext : RegexConfig.Error → String) (j : Job) (sel : RegexConfig.Selection)
    (run : Run) (samples : Samples) (record : Receipt) : Prop :=
  startup ext j = .ok (record.config,record.header) ∧
  ModelRelease (selectedIndex sel) ext j record.config record.header sel run samples record.analysis ∧
  Validated j record.config samples record.analysis record.validator

theorem certified_domain (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags) (ext : RegexConfig.Error → String)
    (sel : RegexConfig.Selection) (run : Run) (samples : Samples) :
    Admissible ext j ↔ ∃! record, Certified ext j sel run samples record := by
  constructor
  · rintro ⟨c,header,started,admitted⟩
    obtain ⟨r,rel,unique⟩ := MatchRelG3.match_release_contract platform typed started admitted sel run samples
    obtain ⟨o,validation,one⟩ := unique_validation rel
    refine ⟨⟨c,header,r,o⟩,⟨started,rel,validation⟩,?_⟩
    rintro ⟨d,bytes,q,x⟩ ⟨start',rel',val'⟩
    change startup ext j = .ok (d,bytes) at start'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (start'.symm.trans started))
    obtain rfl := unique q rel'
    obtain rfl := one x val'
    rfl
  · rintro ⟨record,⟨started,release,_⟩,_⟩
    exact ⟨record.config,record.header,started,receipt_implies_admission platform typed started release⟩

theorem excluded_no_receipt (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (excluded : ¬ Admissible ext j) (record : Receipt) :
    ¬ Certified ext j sel run samples record := by
  rintro ⟨started,release,_⟩
  exact excluded ⟨_,_,started,receipt_implies_admission platform typed started release⟩

end RegexRel.MatchRelG3Domain
