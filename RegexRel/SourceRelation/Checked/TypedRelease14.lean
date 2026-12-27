module

public import RegexRel.SourceRelation.Checked.TypedCommand14

/-! Preserve the conditional release obligations while requiring actual
typed admission evidence on the same command capture. These wrappers do
not assert machine-level execution refinement (E9). -/

@[expose] public section
namespace RegexRel.TypedRelease14

open SourceMatch SourceMatch.Trust SourceRelation SourceRelation.Checked
open MatchRelG3RawNfa (NativeConfig)
open BuilderDispatch (Memory)
open Command42 (Host CommandScope ordinary)

variable {pin : Canonical.Capture} {cfg : NativeConfig} {host : Host} {m : Memory}
  {rule : MatchCLI.Rule} {json stats : Bool}

/-- The earlier semantic/runtime contracts and the actual local typed
capture obligations are represented separately. -/
def Verified (c : TypedCommand14.Certificate pin) : Prop :=
  TypedCharsetRegions14.Image.Checked c.typed ∧ ReleaseEvidence13.Verified c.base

theorem verified (c : TypedCommand14.Certificate pin) : Verified c := TypedCommand14.admitted c

theorem empty (c : TypedCommand14.Certificate pin) {text : String}
    (scope : CommandScope cfg (ordinary rule json stats) (.relation (.empty text)))
    (ascii : cfg.alphabet = .ascii) (mem : m.Valid) (clock : host.clock.valid = true) :
    ∃ r out span, Release42.RelationRun c.base m host cfg (ordinary rule json stats) (.empty text) r out span ∧ Verified c := by
  obtain ⟨r,out,span,done,_⟩ := ReleaseEvidence13.empty c.base scope ascii mem clock
  exact ⟨r,out,span,done,verified c⟩

theorem overlap (c : TypedCommand14.Certificate pin) {left right : String}
    (scope : CommandScope cfg (ordinary rule json stats) (.relation (.pair .overlap left right)))
    (ascii : cfg.alphabet = .ascii) (mem : m.Valid) (clock : host.clock.valid = true) :
    ∃ r out span, Release42.RelationRun c.base m host cfg (ordinary rule json stats)
      (.pair .overlap left right) r out span ∧ Verified c := by
  obtain ⟨r,out,span,done,_⟩ := ReleaseEvidence13.overlap c.base scope ascii mem clock
  exact ⟨r,out,span,done,verified c⟩

theorem includes (c : TypedCommand14.Certificate pin) {left right : String}
    (scope : CommandScope cfg (ordinary rule json stats) (.relation (.pair .inclusion left right)))
    (ascii : cfg.alphabet = .ascii) (mem : m.Valid) (clock : host.clock.valid = true) :
    ∃ r out span, Release42.RelationRun c.base m host cfg (ordinary rule json stats)
      (.pair .inclusion left right) r out span ∧ Verified c := by
  obtain ⟨r,out,span,done,_⟩ := ReleaseEvidence13.includes c.base scope ascii mem clock
  exact ⟨r,out,span,done,verified c⟩

theorem equivalent (c : TypedCommand14.Certificate pin) {left right : String}
    (scope : CommandScope cfg (ordinary rule json stats) (.relation (.pair .equivalence left right)))
    (ascii : cfg.alphabet = .ascii) (mem : m.Valid) (clock : host.clock.valid = true) :
    ∃ r out span, Release42.RelationRun c.base m host cfg (ordinary rule json stats)
      (.pair .equivalence left right) r out span ∧ Verified c := by
  obtain ⟨r,out,span,done,_⟩ := ReleaseEvidence13.equivalent c.base scope ascii mem clock
  exact ⟨r,out,span,done,verified c⟩

theorem «match» (c : TypedCommand14.Certificate pin) (m : Memory) {text input : String}
    (scope : CommandScope cfg (ordinary rule json stats) (.matchText text input))
    (clock : host.clock.valid = true) :
    let mode := ordinary rule json stats
    let obs := Command42.measureMatch c.base.matcher cfg text input host.matchHost
    let time := obs.readings.time host.clock
    (∃ paid cut, Release42.MatchDenied c.base m host cfg mode text input time paid cut ∧ Verified c) ∨
    (∃ r reply draft, Release42.MatchRun c.base m host cfg mode text input time r reply draft ∧ Verified c) := by
  rcases ReleaseEvidence13.«match» c.base m scope clock with ⟨paid,cut,denied,_⟩ | ⟨r,reply,draft,done,_⟩
  · exact .inl ⟨paid,cut,denied,verified c⟩
  · exact .inr ⟨r,reply,draft,done,verified c⟩

end RegexRel.TypedRelease14
