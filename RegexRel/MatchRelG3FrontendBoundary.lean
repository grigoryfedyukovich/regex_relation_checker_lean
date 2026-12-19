module

public import RegexRel.MatchRelG2Frontend

@[expose] public section
namespace RegexRel.MatchRelG3

open MatchConfig (Job Checked Typed input startup request Printable)
open MatchRelB4 (TextAdmitted)
open MatchArena (Room)
open RegexConfig (Error Config ValidConfig applyOverrides loadRaw sourceProfile)
open RegexSourceLanguage (TextAdmission)

/-- The model's frontend admission is exactly successful typed override
    validation and optional display, independent syntax admission, and
    room for the computed plan. File and CLI decoding are inputs. -/
theorem frontend_hypotheses_exact (job : Job) (formatError : Error → String) :
    (∃ (config : Checked) (header : ByteArray), startup formatError job = .ok (config, header) ∧
      TextAdmitted job config) ↔
    ∃ raw : Config, loadRaw job.rs.wordMax (input job.files) = .ok raw ∧
      let configured := applyOverrides raw job.flags
      let policy := sourceProfile job.rs.wordMax configured
      ValidConfig configured ∧
        (job.showConfig = true → Printable configured) ∧
        TextAdmission policy job.pattern.toList ∧
        ∀ tree, ParserSites.parse policy job.pattern = .ok tree → Room job.rs tree.expr := by
  constructor
  · rintro ⟨config, header, started, admitted⟩
    obtain ⟨checked, printable⟩ := (MatchConfig.can_start ..).mp ⟨header, started⟩
    obtain ⟨raw, loaded, valid, fixed⟩ :=
      (MatchConfig.effective_ok ..).mp ((MatchConfig.check_ok ..).mp checked)
    refine ⟨raw, loaded, valid, ?_, ?_, ?_⟩
    · exact fixed ▸ printable
    · have text := admitted.1
      change TextAdmission (sourceProfile job.rs.wordMax config.val) job.pattern.toList at text
      exact fixed ▸ text
    · intro tree actual
      exact admitted.2 tree (by simpa only [request, fixed] using actual)
  · rintro ⟨raw, loaded, valid, printable, text, room⟩
    let config : Checked := ⟨applyOverrides raw job.flags, valid⟩
    have checked : MatchConfig.resolveJob job = .ok config :=
      (MatchConfig.check_ok ..).mpr ((MatchConfig.effective_ok ..).mpr ⟨raw, loaded, valid, rfl⟩)
    obtain ⟨header, started⟩ := (MatchConfig.can_start formatError job config).mpr ⟨checked, printable⟩
    exact ⟨config, header, started, text, room⟩

theorem frontend_exclusion (job : Job)
    (config : Checked) :
    ¬ TextAdmitted job config ↔
      (∃ fault, ParserSites.parse (request job config).policy job.pattern = .error fault ∧
        ParserSites.Origin fault.report) ∨
      (∃ tree, ParserSites.parse (request job config).policy job.pattern = .ok tree ∧
        ¬ Room job.rs tree.expr) := by
  rw [MatchRelB4.text_admitted_iff]
  cases parsed : ParserSites.parse (request job config).policy job.pattern with
  | error fault =>
    simp [ParserSites.parse_source _ _ _ parsed]
  | ok tree => simp

end RegexRel.MatchRelG3
