module

public import RegexRel.MatchArena
public import RegexRel.ParserSites

@[expose] public section
namespace RegexRel.MatchRelB4

open MatchConfig (Job Checked request)
open MatchArena (Room)
open RegexSourceLanguage (TextAdmission)

/-- Text admission is independent of implementation parse success. Capacity is
    checked against the resulting plan whenever the implementation yields an
    AST, so admission never carries a caller-provided parse trace. -/
def TextAdmitted (job : Job) (config : Checked) : Prop :=
  let q := request job config
  TextAdmission q.policy job.pattern.toList ∧
    ∀ tree, ParserSites.parse q.policy job.pattern = .ok tree → Room job.rs tree.expr

theorem text_admitted_iff (job : Job) (config : Checked) :
    TextAdmitted job config ↔
      ∃ tree, ParserSites.parse (request job config).policy job.pattern = .ok tree ∧
        Room job.rs tree.expr := by
  constructor
  · intro admitted
    obtain ⟨tree, parsed⟩ := (ParserSites.admitted ..).mp admitted.1
    exact ⟨tree, parsed, admitted.2 tree parsed⟩
  · rintro ⟨tree, parsed, room⟩
    refine ⟨(ParserSites.admitted ..).mpr ⟨tree, parsed⟩, ?_⟩
    intro other produced
    obtain rfl := Except.ok.inj (produced.symm.trans parsed)
    exact room

end RegexRel.MatchRelB4
