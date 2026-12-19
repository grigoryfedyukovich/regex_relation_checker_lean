module

public import RegexRel.MatchRelG3FrontendBoundary

@[expose] public section
namespace RegexRel.MatchRelG3

open MatchConfig (Job Checked Typed request startup)
open RegexConfig (Config ValidConfig Selection defaults)
open RustAstAdapter (Expr)
open RustParserRecursive (Parsed)

def frontendFixture (alphabet : Alphabet) : Job :=
  ⟨⟨10, 9, 2^64 - 1⟩, MatchConfig.bare, { alphabet := some alphabet, maxRepeat := some 2 },
    "^a{2}$", "aa", .never, false, false⟩

def fixtureTree : Parsed :=
  let a := RustDebugChar.ofChar 'a'
  let body := Expr.repeat (.literal a ⟨1, 2⟩) 2 (some 2) ⟨1, 5⟩
  ⟨.concat [.anchorStart ⟨0, 1⟩, body, .anchorEnd ⟨5, 6⟩] ⟨0, 6⟩, 6⟩

set_option maxRecDepth 4096 in
/-- A nonempty Match fixture passes the frontend for both supported alphabets
    and every typed backend and orientation at its exact graph capacities. -/
theorem frontend_fixture_admitted (alphabet : Alphabet) (selection : Selection)
    (formatError : RegexConfig.Error → String) :
    let job := frontendFixture alphabet
    100000 ≤ job.rs.wordMax ∧ Typed job.rs.wordMax job.flags ∧
    ∃ config : Checked, startup formatError job = .ok (config, ByteArray.empty) ∧
      (request job config).policy.alphabet = alphabet ∧
      (request job config).policy.maxRepeat = 2 ∧
      (request job config).subject = "aa" ∧
      MatchRelB1.bindRequest ⟨config.val, selection, job.rs.wordMax⟩ job.pattern job.subject =
        (request job config, selection) ∧
      MatchRelB4.TextAdmitted job config ∧
      MatchArena.Room job.rs fixtureTree.expr ∧
      ∃! graph, MatchRelB4.CompiledGraph job config fixtureTree graph := by
  let job := frontendFixture alphabet
  let values : Config := {defaults with alphabet := alphabet, maxRepeat := 2}
  have valid : ValidConfig values := by simp [ValidConfig, values, defaults]
  let config : Checked := ⟨values, valid⟩
  have platform : 100000 ≤ job.rs.wordMax := by
    change 100000 ≤ (2^64 - 1 : Nat)
    decide +kernel
  have typed : Typed job.rs.wordMax job.flags := by simp [job, frontendFixture, Typed]
  have loaded : RegexConfig.loadRaw job.rs.wordMax (MatchConfig.input job.files) = .ok defaults := rfl
  have checked : MatchConfig.resolveJob job = .ok config :=
    (MatchConfig.check_ok ..).mpr ((MatchConfig.effective_ok ..).mpr ⟨defaults, loaded, valid, rfl⟩)
  have start : startup formatError job = .ok (config, ByteArray.empty) :=
    (MatchConfig.startup_ok ..).mpr ⟨checked, rfl⟩
  have accepted : ParserSites.parse (request job config).policy job.pattern = .ok fixtureTree := by
    cases alphabet <;> cbv
  have room : MatchArena.Room job.rs fixtureTree.expr := by cbv
  have admitted := (MatchRelB4.text_admitted_iff job config).mpr ⟨fixtureTree, accepted, room⟩
  have size := MatchArena.startup_size platform typed start
  exact ⟨platform, typed, config, start, rfl, rfl, rfl, rfl, admitted, room,
    MatchRelB4.compiled_graph_coherent size accepted room⟩

end RegexRel.MatchRelG3
