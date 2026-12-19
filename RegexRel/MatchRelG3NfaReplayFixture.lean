module

public import RegexRel.MatchRelG2NfaReplay

@[expose] public section

namespace RegexRel.MatchRelG3NfaReplayFixture

open MatchConfig (Job Checked Typed Sized request startup)
open MatchOrient (Run Observation observed parameters)
open RustNfaArena RustNfaMatch
open RustAstAdapter (Expr CheckedSet)
open RustParserRecursive (Parsed)
open RustPublicParsedMatch (sourceWord)

def job : Job :=
  ⟨⟨4, 3, 2 ^ 64 - 1⟩, MatchConfig.bare,
    {alphabet := some .unicode, maxProductStates := some 3, timeoutMs := some 1},
    "a雪", "a雪", .never, false, false⟩

def configValues : RegexConfig.Config :=
  {RegexConfig.defaults with alphabet := .unicode, maxProductStates := 3, timeoutMs := 1}

def config : Checked :=
  ⟨configValues, by simp [RegexConfig.ValidConfig, configValues, RegexConfig.defaults]⟩

def selection : RegexConfig.Selection :=
  {backend := .automata, orientation := .reversed}

def times : MatchSource.Samples where
  start := 0
  stamps i := 999998 + i
  ordered := fun {_ _} bound => Nat.add_le_add_left bound _
  afterStart _ := Nat.zero_le _

def measurements : Run :=
  ⟨.automata, .forward, MatchSource.clock times, MatchSource.clock times 2,
    ⟨2, 3, 5, 7⟩, true, false⟩

def actualRun : Run := MatchRelF3.selectedRun selection measurements

def tree : Parsed :=
  ⟨.concat [.literal (RustDebugChar.ofChar 'a') ⟨0, 1⟩,
    .literal (RustDebugChar.ofChar '雪') ⟨1, 4⟩] ⟨0, 4⟩, 2⟩

def graph : Nfa :=
  let ascii : CheckedSet := ⟨[⟨0x61, 0x61⟩], by
    simp [RustIntervals.WellFormed, RustIntervals.Separated]⟩
  ⟨[⟨[], [⟨ascii, 1⟩]⟩, ⟨[2], []⟩,
    ⟨[], [⟨RustNfaStep.Controls.label, 3⟩]⟩, ⟨[], []⟩], 0, 3⟩

def workerReport : Report :=
  ⟨.decided true, ⟨[0], {[0], [1, 2], [3]}, 2⟩, 2, 2⟩

def workerRaw : MatchReport.RawResult := MatchOrient.nfaRaw job.subject 1 workerReport

def observation : Observation :=
  observed selection.backend (MatchOrient.mode selection.orientation) (request job config)
    graph actualRun.t workerRaw

theorem typed_flags : Typed job.rs.wordMax job.flags := by simp [job, Typed]

theorem machine_width : 100000 ≤ job.rs.wordMax := by decide +kernel

theorem starts (formatError : RegexConfig.Error → String) :
    startup formatError job = .ok (config, ByteArray.empty) := by
  have loaded : RegexConfig.loadRaw job.rs.wordMax (MatchConfig.input job.files) =
      .ok RegexConfig.defaults := rfl
  have resolved : MatchConfig.resolveJob job = .ok config :=
    (MatchConfig.check_ok ..).mpr ((MatchConfig.effective_ok ..).mpr
      ⟨RegexConfig.defaults, loaded, config.property, rfl⟩)
  exact (MatchConfig.startup_ok ..).mpr ⟨resolved, rfl⟩

set_option maxRecDepth 4096 in
theorem parsed : ParserSites.parse (request job config).policy job.pattern = .ok tree := by
  cbv

theorem compiled : RustNfaCompile.fromExpr job.rs (RustParserAnchors.eraseAnchors tree.expr) =
    some graph := by
  simp only [tree, RustParserAnchors.eraseAnchors, List.map_cons, List.map_nil]
  decide +kernel

theorem ready : MatchArena.Ready job.rs tree.expr graph := by
  have sized := MatchArena.startup_size machine_width typed_flags (starts (fun _ => ""))
  have room : MatchArena.Room job.rs tree.expr := by cbv
  obtain ⟨other, prepared, _⟩ := (MatchArena.allocated_iff sized parsed).mpr room
  exact Option.some.inj (prepared.1.symm.trans compiled) ▸ prepared

theorem reversed_scan : MatchArena.nfaScan job.rs graph actualRun.orientation
    (MatchOrient.limits (request job config) actualRun.clock) job.subject = some workerReport := by
  with_unfolding_all rfl

theorem analyzed_and_origin :
    MatchArena.directAnalyze job.rs (request job config) actualRun = some (.inr observation) ∧
      MatchArena.Origin job config tree actualRun observation (graph, workerRaw) := by
  have sized := MatchArena.startup_size machine_width typed_flags (starts (fun _ => ""))
  obtain ⟨_, analyzed, invoked⟩ := MatchRelG1Nfa.configured_nfa_observation sized parsed ready
    (u := actualRun) (by rfl) reversed_scan
  rw [MatchRelC4.raw_witness_restored] at analyzed invoked
  exact ⟨analyzed, ready, invoked, rfl⟩

theorem original_replay :
    observation.data.witness = some ⟨"a雪", "in_language", 2⟩ ∧
      MatchRelA4.validate graph job.rs.stateSlots (sourceWord "a雪") = some ⟨.tested true, 2⟩ ∧
      MatchRelG2NfaReplay.replayBit graph job.rs.stateSlots "雪a" = some false := by
  decide +kernel

def document : MatchJSON.Document :=
  MatchReport.normalized (parameters (request job config) graph actualRun.t) workerRaw
    actualRun.t.validationMs actualRun.t.renderingMs (.yes job.subject)

theorem total_millis : MatchCLI.elapsed (.result (.normal document)) = 18 := rfl

theorem reversed_unicode_published (formatError : RegexConfig.Error → String) :
    MatchOrient.send actualRun.orientation job.subject = "雪a" ∧
      observation.data.verdict = .yes ∧
      observation.data.witness = some ⟨"a雪", "in_language", 2⟩ ∧
      observation.data.counters.visited = 3 ∧ observation.data.counters.generated = 2 ∧
      MatchRelA4.validate graph job.rs.stateSlots (sourceWord "a雪") = some ⟨.tested true, 2⟩ ∧
      MatchArena.runDirect formatError job actualRun = some
        ⟨0, MatchText.bytes false (.normal document), ByteArray.empty⟩ := by
  have sized := MatchArena.startup_size machine_width typed_flags (starts formatError)
  obtain ⟨decision, expected, ran⟩ := MatchArena.direct_lines sized parsed (starts formatError)
    analyzed_and_origin.2
  have found : decision = .yes job.subject := (Option.some.inj expected).symm
  subst decision
  refine ⟨rfl, rfl, original_replay.1, rfl, rfl, original_replay.2.1, ?_⟩
  rw [ran]
  change (MatchLines.runLines false false (MatchConfig.policy config job.rule)
    (.result (.normal document))).map (MatchConfig.attach ByteArray.empty) = _
  rw [MatchLines.run_lines, MatchBytes.run_ref, MatchText.runText, total_millis]
  rfl

end RegexRel.MatchRelG3NfaReplayFixture
