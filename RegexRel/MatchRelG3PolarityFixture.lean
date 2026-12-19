module

public import RegexRel.MatchRelG3FrontendFixture

@[expose] public section
namespace RegexRel.MatchRelG3

open MatchConfig (Job Checked Typed request startup)
open MatchArena (Room source)
open RustPublicParsedMatch (sourceWord)
open RustAstAdapter (Expr)

def polarityFixture (alphabet : Alphabet) (answer : Bool) (rule : MatchCLI.Rule) : Job :=
  {frontendFixture alphabet with
    subject := if answer then "aa" else "a"
    rule}

def polarityConfig (alphabet : Alphabet) : Checked :=
  ⟨{RegexConfig.defaults with alphabet, maxRepeat := 2}, by
    simp [RegexConfig.ValidConfig, RegexConfig.defaults]⟩

theorem fixture_language (word : List Scalar) :
    word ∈ fixtureTree.expr.denote ↔
      word = [RustDebugChar.ofChar 'a', RustDebugChar.ofChar 'a'] := by
  simp only [fixtureTree, Expr.denote, List.map_cons, List.map_nil, PublicAst.concatLanguages,
    Nat.sub_self, pow_zero, mul_one, one_mul]
  let literal : Language Scalar := {word | word = [RustDebugChar.ofChar 'a']}
  change word ∈ literal ^ 2 ↔ _
  rw [pow_two, Language.mem_mul]
  constructor
  · rintro ⟨left, first, right, second, rfl⟩
    change left = [RustDebugChar.ofChar 'a'] at first
    change right = [RustDebugChar.ofChar 'a'] at second
    rw [first, second]
    rfl
  · rintro rfl
    exact ⟨[RustDebugChar.ofChar 'a'], rfl, [RustDebugChar.ofChar 'a'], rfl, rfl⟩

set_option maxRecDepth 4096 in
/-- The same typed startup admits a positive and a negative, nonempty
    subject for every alphabet and CI rule. The fixture is independent of
    backend, inner selection, and orientation. -/
theorem polarity_fixture_admitted (alphabet : Alphabet) (answer : Bool) (rule : MatchCLI.Rule)
    (formatError : RegexConfig.Error → String) :
    let job := polarityFixture alphabet answer rule
    let config := polarityConfig alphabet
    100000 ≤ job.rs.wordMax ∧ Typed job.rs.wordMax job.flags ∧
    startup formatError job = .ok (config, ByteArray.empty) ∧
    ParserSites.parse (request job config).policy job.pattern = .ok fixtureTree ∧
    MatchRelB4.TextAdmitted job config ∧
    (sourceWord job.subject ∈ source job config ↔ answer = true) ∧
    (sourceWord job.subject).length ≤ 2 ∧
    (request job config).cap = 100000 ∧ (request job config).deadline = 5000 := by
  let job := polarityFixture alphabet answer rule
  let config := polarityConfig alphabet
  have platform : 100000 ≤ job.rs.wordMax := by
    change 100000 ≤ (2^64 - 1 : Nat)
    decide +kernel
  have typed : Typed job.rs.wordMax job.flags := by
    simp [job, polarityFixture, frontendFixture, Typed]
  have started : startup formatError job = .ok (config, ByteArray.empty) :=
    (MatchConfig.startup_ok ..).mpr ⟨(MatchConfig.check_ok ..).mpr rfl, rfl⟩
  have parsed : ParserSites.parse (request job config).policy job.pattern = .ok fixtureTree := by
    cases alphabet <;> cbv
  have room : Room job.rs fixtureTree.expr := by cbv
  have admitted := (MatchRelB4.text_admitted_iff job config).mpr ⟨fixtureTree, parsed, room⟩
  have size := MatchArena.startup_size platform typed started
  have meaning := (MatchArena.parsed_profile size parsed).2
  refine ⟨platform, typed, started, parsed, admitted, ?_, ?_, rfl, rfl⟩
  · change sourceWord job.subject ∈ RegexSourceLanguage.PatternLanguage _ job.pattern.toList ↔ answer = true
    rw [← meaning, fixture_language]
    cases answer with
    | false =>
      change (sourceWord "a" = [RustDebugChar.ofChar 'a', RustDebugChar.ofChar 'a']) ↔ false = true
      decide +kernel
    | true =>
      change (sourceWord "aa" = [RustDebugChar.ofChar 'a', RustDebugChar.ofChar 'a']) ↔ true = true
      decide +kernel
  · cases answer with
    | false =>
      change (sourceWord "a").length ≤ 2
      decide +kernel
    | true =>
      change (sourceWord "aa").length ≤ 2
      decide +kernel

end RegexRel.MatchRelG3
