module

public import RegexRel.MatchRelG3Executable
public import RegexRel.MatchRelG3TypedMatrix
public import RegexRel.MatchRelG3CliEndpointRequest

@[expose] public section
namespace RegexRel.MatchRelG3CliFileMatrix

open MatchRelG3ConfigFile (Services)
open MatchRelG3CliEndpoint (Input Options Format platform)
open MatchRelG3Executable (Layout process typed_release)
open MatchRelG3Domain (Receipt Certified)
open MatchRelG3Total (Explains Outcome emit)
open MatchConfig (Job Checked request startup)
open MatchCLI (Rule Process status exitCode)
open MatchJSON (Document)
open MatchOrient (mode)
open MatchRelG1Resources (flatSamples)
open MatchRelG3 (polarityConfig polarityFixture fixtureTree fixtureRunInput fixtureMeasurements)
open RustPublicParsedMatch (sourceWord)

def documentText : Alphabet → String
  | .ascii => "alphabet = \"ascii\"\nmax_repeat = 0\nci_exit_code = 0\n"
  | .unicode => "alphabet = \"unicode\"\nmax_repeat = 0\nci_exit_code = 0\n"

def fileServices (alphabet : Alphabet) (explicit : Bool) : Services String String where
  isFile := fun path => path == "regexrel.toml"
  readText := fun path =>
    if path = "chosen.toml" then .ok (documentText alphabet)
    else if path = "regexrel.toml" then .ok (if explicit then "malformed default" else documentText alphabet)
    else .error "unexpected path"
  entries := fun text =>
    if text = documentText alphabet then
      .ok [("alphabet", .text (match alphabet with | .ascii => "ascii" | .unicode => "unicode")),
        ("max_repeat", .integer 0), ("ci_exit_code", .integer 0)]
    else .error "malformed document"
  displayPath := id

def formatter : Format String String := ⟨id, fun
  | .document message => message
  | .field _ _ => "invalid field value"⟩

def options (explicit : Bool) (sel : RegexConfig.Selection) (rule : Rule) (json : Bool) : Options :=
  ⟨if explicit then some "chosen.toml" else none,
    { repetition := some 2, exit := some 10 }, some sel.backend, some sel.inner,
    some sel.orientation, some rule, false, false, json⟩

def input (explicit : Bool) (sel : RegexConfig.Selection) (accepts : Bool) (rule : Rule) (json : Bool) : Input :=
  ⟨options explicit sel rule json, "^a{2}$", if accepts then "aa" else "a",
    by decide, by cases accepts <;> decide⟩

theorem raw_values (alphabet : Alphabet) (explicit : Bool) (sel : RegexConfig.Selection)
    (rule : Rule) (json : Bool) :
    MatchRelG3ConfigFile.loadConfig (fileServices alphabet explicit) MatchRelG3CliEndpoint.wordMax
      (options explicit sel rule json).explicit =
      .ok { RegexConfig.defaults with alphabet, maxRepeat := 0, ciExitCode := 0 } := by
  cases alphabet <;> cases explicit <;> rfl

theorem startup_succeeds (alphabet : Alphabet) (explicit : Bool) (sel : RegexConfig.Selection)
    (accepts : Bool) (rule : Rule) (json : Bool) :
    (input explicit sel accepts rule json).startup (fileServices alphabet explicit) formatter 10 9 =
      .ok (polarityConfig alphabet, ByteArray.empty) := by
  cases alphabet <;> cases explicit <;> rfl

/-- Both discovery paths yield a real nonempty Match through the fully linked
executable, for every outer/inner backend, orientation, alphabet, polarity,
CI policy and format. The file chooses the alphabet. Flags repair two raw
invalid fields in the selected decoded document before validation. -/
theorem file_matrix_process (alphabet : Alphabet) (explicit : Bool) (sel : RegexConfig.Selection)
    (accepts : Bool) (rule : Rule) (json : Bool) :
    let cli := input explicit sel accepts rule json
    let service := fileServices alphabet explicit
    let j := cli.job service 10 9
    ∃ (record : Receipt) (doc : Document),
      Certified (cli.errorText service formatter) j sel fixtureRunInput (flatSamples 0) record ∧
      record.config = polarityConfig alphabet ∧
      status (.normal doc) = (if accepts then .yes else .no) ∧
      (if accepts then record.analysis.observation.data.witness = some ⟨"aa", "in_language", 2⟩
        else record.analysis.observation.data.witness = none ∧ record.analysis.observation.data.input = some "a") ∧
      ∀ (layout : Layout) (old : Nat) (argv : List String),
        process cli service formatter 10 9 fixtureRunInput (flatSamples 0) layout old argv =
          some ⟨exitCode (MatchConfig.policy (polarityConfig alphabet) rule) (if accepts then .yes else .no),
            if json then MatchRelF3.jsonBytes sel.backend (mode sel.orientation) (.normal doc)
            else MatchText.bytes false (.normal doc), ByteArray.empty⟩ := by
  classical
  let cli := input explicit sel accepts rule json
  let service := fileServices alphabet explicit
  let j := cli.job service 10 9
  let cfg := polarityConfig alphabet
  let measurements := fixtureRunInput
  let samples := flatSamples 0
  have started : startup (cli.errorText service formatter) j = .ok (cfg, ByteArray.empty) :=
    (cli.startup_exact service formatter 10 9).symm.trans (startup_succeeds alphabet explicit sel accepts rule json)
  obtain ⟨_, _, _, parsedEarlier, admittedEarlier, meaning, _, _, _⟩ :=
    MatchRelG3.polarity_fixture_admitted alphabet accepts rule (fun _ => "")
  have parsed : ParserSites.parse (request j cfg).policy j.pattern = .ok fixtureTree := parsedEarlier
  obtain ⟨previous, previousParsed, room⟩ :=
    (MatchRelB4.text_admitted_iff (polarityFixture alphabet accepts rule) cfg).mp admittedEarlier
  have graphRoom : MatchArena.Room j.rs fixtureTree.expr :=
    Except.ok.inj (previousParsed.symm.trans parsedEarlier) ▸ room
  obtain ⟨outcome, ⟨classification, outputs⟩, _⟩ :=
    typed_release cli service formatter 10 9 measurements samples
  have accepted : Explains (cli.errorText service formatter) j sel measurements samples outcome :=
    classification
  unfold Explains at accepted
  rw [started] at accepted
  change (match ParserSites.parse (request j cfg).policy j.pattern with
    | .error fault => match fault.report with
      | .invalid issue => outcome = .invalid ByteArray.empty issue
      | .declined issue => outcome = .unsupported cfg ByteArray.empty issue
    | .ok x => if MatchArena.Room j.rs x.expr then ∃ record,
        Certified (cli.errorText service formatter) j sel measurements samples record ∧
          MatchRelG3Linked.Linked j record ∧ outcome = .evaluated record
      else outcome = .noRoom x) at accepted
  rw [parsed] at accepted
  change (if MatchArena.Room j.rs fixtureTree.expr then ∃ record,
      Certified (cli.errorText service formatter) j sel measurements samples record ∧
        MatchRelG3Linked.Linked j record ∧ outcome = .evaluated record
    else outcome = .noRoom fixtureTree) at accepted
  rw [ite_eq_left graphRoom] at accepted
  obtain ⟨record, cert, _, rfl⟩ := accepted
  have found := Prod.mk.inj (Except.ok.inj (cert.1.symm.trans started))
  have configEq : record.config = cfg := found.1
  have headerEq : record.header = ByteArray.empty := found.2
  let route := cert.2.1.route
  have cap : j.subject.length + 1 ≤ (request j record.config).cap := by
    rw [configEq]
    change (if accepts then "aa" else "a").length + 1 ≤ 100000
    cases accepts <;> decide
  have membership : sourceWord j.subject ∈ MatchArena.source j record.config ↔ accepts = true := by
    rw [configEq]
    exact meaning
  obtain ⟨ready, _⟩ := cert.2.1.compiled
  have fitted := route.flat_fit 0 ready.2.1 cap
  have verdict : record.analysis.observation.data.verdict = (if accepts then .yes else .no) := by
    cases accepts with
    | true => exact route.exactVerdicts.yes.mpr ⟨fitted, membership.mpr rfl⟩
    | false => exact route.exactVerdicts.no.mpr ⟨fitted, fun yes => Bool.noConfusion (membership.mp yes)⟩
  let doc := record.analysis.document j record.config measurements
  have timed := MatchRelG3.fixture_publication_numbers 0 route ready
    (MatchArena.startup_size (platform 10 9) (cli.job_typed ..) cert.1)
    cert.2.1.parsed fitted rfl record.analysis.decision
  have total : record.analysis.observation.data.total = 6 := timed.2.1
  have statusExact : status (.normal doc) = _ := cert.2.1.publication.verdict.trans verdict
  have witness : _ := route.exactVerdicts.witness
  have subject : _ := route.exactVerdicts.input
  refine ⟨record, doc, cert, configEq, statusExact, ?_, ?_⟩
  · rw [verdict] at witness subject
    cases accepts
    · exact ⟨witness, subject⟩
    · exact witness
  · intro layout old argv
    rw [outputs layout old argv]
    change MatchRelG3Process.published j sel measurements record json = _
    unfold MatchRelG3Process.published
    rw [total]
    have fits128 : 6 + measurements.t.renderingMs < 2^128 := by decide
    rw [ite_eq_left fits128]
    unfold MatchRelG3Process.output
    have editedPolicy : MatchConfig.policy record.config j.rule = MatchConfig.policy cfg rule :=
      congrArg (fun current => MatchConfig.policy current rule) configEq
    have publishedStatus : status (.normal (record.analysis.document j record.config measurements)) =
        (if accepts then .yes else .no) := statusExact
    rw [headerEq, ByteArray.empty_append, editedPolicy, publishedStatus]
    rfl

/-- Removing both repairs fails at exit validation. Repairing only the CI
field exposes the repeat failure on the same decoded local file. -/
theorem missing_repairs (sel : RegexConfig.Selection) (layout : Layout) (old : Nat) (argv : List String) :
    let cli := input false sel true .never false
    let noFlags := { cli with options := { cli.options with flags := {} } }
    let exitOnly := { cli with options := { cli.options with flags := { exit := some 10 } } }
    process noFlags (fileServices .unicode false) formatter 10 9 fixtureRunInput (flatSamples 0) layout old argv =
      some ⟨2, ByteArray.empty,
        MatchCLI.utf "configuration error: ci_exit_code must be between 1 and 255\n".toList⟩ ∧
    process exitOnly (fileServices .unicode false) formatter 10 9 fixtureRunInput (flatSamples 0) layout old argv =
      some ⟨2, ByteArray.empty,
        MatchCLI.utf "configuration error: max_repeat must be greater than zero\n".toList⟩ := by
  constructor <;> rfl

def malformedExplicit : Services String String :=
  let localServices := fileServices .unicode false
  {localServices with readText := fun path =>
    if path = "chosen.toml" then .ok "malformed explicit" else localServices.readText path}

/-- An explicit malformed file takes precedence over the available, valid
local document. Neither the overrides nor analysis can repair its decode. -/
theorem malformed_explicit_beats_valid_local (sel : RegexConfig.Selection) (layout : Layout)
    (old : Nat) (argv : List String) :
    process (input true sel true .never true) malformedExplicit formatter 10 9
      fixtureRunInput (flatSamples 0) layout old argv =
        some ⟨2, ByteArray.empty,
          MatchCLI.utf "configuration error: invalid configuration chosen.toml: malformed document\n".toList⟩ := rfl

end RegexRel.MatchRelG3CliFileMatrix
