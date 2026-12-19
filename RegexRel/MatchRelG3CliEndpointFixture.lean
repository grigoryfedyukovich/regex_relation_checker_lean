module

public import RegexRel.MatchRelG3CliEndpointRelease
public import RegexRel.MatchRelG3NfaReplayFixture

@[expose] public section
namespace RegexRel.MatchRelG3CliEndpoint.Fixture

open MatchRelG3NfaReplayFixture (config tree graph times measurements workerReport workerRaw observation document)
open MatchRelG3Domain (Receipt Certified)
open MatchRelG3Total (Outcome Explains emit)
open MatchRelG3ConfigFile (Services)
open MatchRelG3Measured (Hashes)
open MatchConfig (request)

def fileContents : String :=
  "alphabet = \"unicode\"\nmax_product_states = 0\ntimeout_ms = 0\n"

def services : Services String String where
  isFile := fun name => name == "regexrel.toml"
  readText := fun path => if path = "chosen.toml" then .ok fileContents else .ok "bad"
  entries := fun contents =>
    if contents = fileContents then
      .ok [("alphabet", .text "unicode"), ("max_product_states", .integer 0), ("timeout_ms", .integer 0)]
    else .error "unexpected document"
  displayPath := id

def format : Format String String := ⟨id, fun
  | .document message => message
  | .field _ _ => "invalid field"⟩

def options : Options :=
  { explicit := some "chosen.toml", flags := { states := some 3, timeout := some 1 },
    inner := some .hkc, orientation := some .reversed }

def input : Input := ⟨options, "a雪", "a雪", by decide, by decide⟩

def job : MatchConfig.Job := input.job services 4 3

def selection := input.options.selection

theorem decoded : ofDecoded options "a雪" "a雪" = some input := by
  have fits : "a雪".utf8ByteSize < 2^64 := input.subjectFits
  unfold ofDecoded
  rw [dite_eq_left fits, dite_eq_left fits]
  rfl

theorem raw_file_before_flags :
    MatchRelG3ConfigFile.loadConfig services wordMax (some "chosen.toml") =
      .ok { RegexConfig.defaults with alphabet := .unicode, maxProductStates := 0, timeoutMs := 0 } := rfl

theorem started : input.startup services format 4 3 = .ok (config, ByteArray.empty) := rfl

theorem request_source : request job config = request MatchRelG3NfaReplayFixture.job config := rfl

theorem analyzed_data {record : Receipt}
    (cert : Certified (input.errorText services format) job selection measurements times record) :
    record.config = config ∧ record.header = ByteArray.empty ∧ record.analysis.tree = tree ∧
      record.analysis.graph = graph ∧ record.analysis.terminal = 2 ∧
      record.analysis.raw = workerRaw ∧ record.analysis.observation = observation ∧
      record.analysis.decision = .yes "a雪" := by
  have boot := started
  rw [input.startup_exact] at boot
  obtain ⟨cfg, header⟩ := Prod.mk.inj (Except.ok.inj (cert.1.symm.trans boot))
  have parsed : record.analysis.tree = tree := by
    have same := cert.2.1.parsed
    rw [cfg, request_source] at same
    exact Except.ok.inj (same.symm.trans MatchRelG3NfaReplayFixture.parsed)
  have built : record.analysis.graph = graph := by
    have same := cert.2.1.compiled.1.1
    rw [parsed] at same
    exact Option.some.inj (same.symm.trans MatchRelG3NfaReplayFixture.compiled)
  have terminal : record.analysis.terminal = 2 := by
    have sample := cert.2.1.route.sampled
    rw [cfg, parsed, built] at sample
    change (MatchRelC4.orientedRun .reversed graph 4 3 1 times "a雪").map RustNfaMatch.Report.polls =
      some record.analysis.terminal at sample
    have run := (MatchRelG1Nfa.oriented_run_is_configured MatchRelG3NfaReplayFixture.ready.2.1
      .reversed 3 1 times "a雪").trans MatchRelG3NfaReplayFixture.reversed_scan
    exact Option.some.inj (sample.symm.trans (congrArg (Option.map RustNfaMatch.Report.polls) run))
  have raw : record.analysis.raw = workerRaw := by
    have ran := cert.2.1.route.rawRun
    rw [cfg, parsed, built, terminal] at ran
    exact Option.some.inj (ran.symm.trans MatchRelG3NfaReplayFixture.analyzed_and_origin.2.2.1)
  have witnessed : record.analysis.observation = observation := by
    have observed := cert.2.1.route.analysis
    rw [cfg, terminal] at observed
    have native := MatchRelG3NfaReplayFixture.analyzed_and_origin.1
    rw [MatchArena.analysis_eq] at native
    exact Sum.inr.inj (Option.some.inj (observed.symm.trans native))
  have result : record.analysis.decision = .yes "a雪" := by
    have decision := cert.2.1.decision
    rw [raw] at decision
    exact Option.some.inj decision.symm
  exact ⟨cfg, header, parsed, built, terminal, raw, witnessed, result⟩

/-- A real, nonempty two-scalar input follows the raw file reader, override
validation, reversed backend, original-subject replay, and public renderer. -/
theorem raw_reversed_process (hashes : Hashes) (old : Nat) (argv : List String) :
    processDecoded options "a雪" "a雪" services format 4 3 hashes measurements times old argv =
      some ⟨0, MatchText.bytes false (.normal document), ByteArray.empty⟩ := by
  classical
  change processDecoded input.options input.pattern input.subject services format 4 3 hashes
    measurements times old argv = _
  rw [process_decoded_exact input]
  obtain ⟨outcome, facts, _⟩ := match_from_typed_cli input services format 4 3 measurements times
  have boot := started
  rw [input.startup_exact] at boot
  have explains := facts.1
  unfold Explains at explains
  rw [boot] at explains
  have parsed : ParserSites.parse (request job config).policy job.pattern = .ok tree :=
    MatchRelG3NfaReplayFixture.parsed
  change (match ParserSites.parse (request job config).policy job.pattern with
      | .error fault => match fault.report with
        | .invalid issue => outcome = .invalid ByteArray.empty issue
        | .declined issue => outcome = .unsupported config ByteArray.empty issue
      | .ok x => if MatchArena.Room job.rs x.expr then ∃ record, Certified (input.errorText services format)
          job selection measurements times record ∧ MatchRelG3Linked.Linked job record ∧ outcome = .evaluated record
        else outcome = .noRoom x) at explains
  rw [parsed] at explains
  change (if MatchArena.Room job.rs tree.expr then ∃ record, Certified (input.errorText services format)
    job selection measurements times record ∧ MatchRelG3Linked.Linked job record ∧ outcome = .evaluated record
    else outcome = .noRoom tree) at explains
  have room : MatchArena.Room job.rs tree.expr := by
    exact ((MatchArena.erased_compiles ..).mp ⟨graph, MatchRelG3NfaReplayFixture.compiled⟩).2
  rw [ite_eq_left room] at explains
  obtain ⟨record, cert, _, rfl⟩ := explains
  rw [facts.2 hashes old argv]
  obtain ⟨cfg, header, _, built, _, raw, observed, decided⟩ := analyzed_data cert
  simp only [emit, MatchRelG3Process.published]
  rw [observed, cfg, header]
  have doc : record.analysis.document (input.job services 4 3) config measurements = document := by
    change record.analysis.document job config measurements = document
    unfold MatchRelG3.ReleaseReceipt.document
    rw [built, raw, decided, request_source]
    rfl
  rw [doc]
  rfl

/-- Dropping the explicit path, with all analysis inputs unchanged, takes the
local malformed-config route and publishes no normal report. -/
def localInput : Input := { input with options := { options with explicit := none } }

theorem local_rejection (hashes : Hashes) (old : Nat) (argv : List String) :
    localInput.process services format 4 3 hashes measurements times old argv =
      some ⟨2, ByteArray.empty, MatchCLI.utf
        "configuration error: invalid configuration regexrel.toml: unexpected document\n".toList⟩ := by
  apply localInput.rejected_before_analysis
  rfl

end RegexRel.MatchRelG3CliEndpoint.Fixture
