module

public import RegexRel.MatchRelB4TypedLiteral
public import RegexRel.MatchRelG3RouteTable
public import RegexRel.MatchRelG3FixtureTiming

@[expose] public section
namespace RegexRel.MatchRelG3

open MatchCLI MatchJSON MatchReport
open MatchConfig (Checked request startup)
open MatchOrient (Run Observation mode parameters observed)
open MatchRelF3 (selectedRun runConfiguredJson jsonBytes)

inductive LiteralRefusal where
  | stateLimit | timeout
  deriving DecidableEq

def LiteralRefusal.cap : LiteralRefusal → Nat
  | .stateLimit => 1
  | .timeout => 2

def LiteralRefusal.samples : LiteralRefusal → MatchSource.Samples
  | .stateLimit => MatchRelM3Coverage.exactSamples
  | .timeout => MatchRelM3Coverage.lateSamples

def LiteralRefusal.code : LiteralRefusal → Code
  | .stateLimit => .limit
  | .timeout => .timeout

def LiteralRefusal.diagnostic : LiteralRefusal → String
  | .stateLimit => "match.state_limit"
  | .timeout => "match.timeout"

def LiteralRefusal.generated : LiteralRefusal → Nat
  | .stateLimit => 1
  | .timeout => 0

def LiteralRefusal.backendMs : LiteralRefusal → Nat
  | .stateLimit => 1
  | .timeout => 2

def LiteralRefusal.decision : LiteralRefusal → Decision
  | .stateLimit => .unknown true
  | .timeout => .unknown false

def LiteralRefusal.raw (refusal : LiteralRefusal) (alphabet : Alphabet) : RawResult :=
  MatchOrient.emit (MatchRelM3Coverage.pattern alphabet) refusal.code 1 refusal.generated refusal.backendMs

def LiteralRefusal.job (refusal : LiteralRefusal) (alphabet : Alphabet) (rule : Rule) : MatchConfig.Job :=
  MatchRelB4TypedLiteral.job alphabet refusal.cap 1 1000 false 10 rule true

theorem LiteralRefusal.valid (refusal : LiteralRefusal) (alphabet : Alphabet) :
    RegexConfig.ValidConfig ⟨alphabet, refusal.cap, 1, 1000, false, 10⟩ := by
  cases refusal <;> simp [RegexConfig.ValidConfig, LiteralRefusal.cap]

def LiteralRefusal.config (refusal : LiteralRefusal) (alphabet : Alphabet) : Checked :=
  MatchRelB4TypedLiteral.config alphabet refusal.cap 1 1000 false 10 (refusal.valid alphabet)

def LiteralRefusal.measurements (refusal : LiteralRefusal) : Run :=
  ⟨.automata, .forward, MatchSource.clock refusal.samples, MatchSource.clock refusal.samples 1,
    fixtureMeasurements, false, false⟩

def LiteralRefusal.document (refusal : LiteralRefusal) (alphabet : Alphabet) (rule : Rule) : Document :=
  normalized (parameters (request (refusal.job alphabet rule) (refusal.config alphabet))
    (MatchRelM3Coverage.graph alphabet) fixtureMeasurements) (refusal.raw alphabet)
    fixtureMeasurements.validationMs fixtureMeasurements.renderingMs refusal.decision

def literalRefusalExit : Rule → UInt8
  | .never | .no => 0
  | .unknown | .nonYes => 10

private theorem fixed_publication {ext : RegexConfig.Error → String}
    {j : MatchConfig.Job} {c : Checked} {z : RustParserRecursive.Parsed}
    {g : RustNfaArena.Nfa} {measurements : Run} {raw : RawResult} {d : Decision}
    (size : MatchConfig.Sized j.rs.wordMax c.val)
    (start : startup ext j = .ok (c, ByteArray.empty))
    (parse : ParserSites.parse (request j c).policy j.pattern = .ok z)
    (ready : MatchArena.Ready j.rs z.expr g) (selection : RegexConfig.Selection)
    (workerRun : MatchArena.runWorker j c z g (selectedRun selection measurements) = some raw)
    (decision : asDecision j.subject raw.code = some d) :
    let u := selectedRun selection measurements
    let x := observed u.backend u.orientation (request j c) g u.t raw
    let doc := normalized (parameters (request j c) g u.t) raw u.t.validationMs u.t.renderingMs d
    let reply := Reply.normal doc
    MatchArena.directAnalyze j.rs (request j c) u = some (.inr x) ∧
    MatchArena.runDirect ext j u =
      (if elapsed (.result reply) < 2 ^ 128 then
        some ⟨exitCode (MatchConfig.policy c j.rule) x.data.verdict,
          MatchText.bytes j.stats reply, ByteArray.empty⟩ else none) ∧
    runConfiguredJson ext j selection measurements =
      (if elapsed (.result reply) < 2 ^ 128 then
        .ok ⟨exitCode (MatchConfig.policy c j.rule) x.data.verdict,
          jsonBytes selection.backend (mode selection.orientation) reply, ByteArray.empty⟩
        else .error (.rendering .timingOverflow)) := by
  let u := selectedRun selection measurements
  let x := observed u.backend u.orientation (request j c) g u.t raw
  obtain ⟨actual, unique, _, _, analyze⟩ := MatchArena.raw_exact size parse ready u
  have rawEq := (unique raw).mp workerRun
  subst actual
  have ourOrigin : MatchArena.Origin j c z u x (g, raw) := ⟨ready, workerRun, rfl⟩
  obtain ⟨_, _, identifies⟩ := MatchArena.direct_origin size parse analyze
  obtain ⟨tg, tr, td, originT, decisionT, _, _, _, _, _, _, text⟩ :=
    MatchRelF3.process_matches_report size parse start selection measurements analyze
  obtain ⟨jg, jr, jd, originJ, decisionJ, _, json⟩ :=
    MatchRelF3.configured_json_process size parse start selection measurements analyze
  have tSame : (tg, tr) = (g, raw) := (identifies _ originT).trans (identifies _ ourOrigin).symm
  have jSame : (jg, jr) = (g, raw) := (identifies _ originJ).trans (identifies _ ourOrigin).symm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj tSame
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj jSame
  have sameText : td = d := Option.some.inj (decisionT.symm.trans decision)
  have sameJson : jd = d := Option.some.inj (decisionJ.symm.trans decision)
  subst td
  subst jd
  exact ⟨analyze, by simpa only [ByteArray.empty_append] using text,
    by simpa only [ByteArray.empty_append] using json⟩

private theorem worker_refuses (refusal : LiteralRefusal) (alphabet : Alphabet)
    (rule : Rule) (selection : RegexConfig.Selection) :
    MatchArena.runWorker (refusal.job alphabet rule) (refusal.config alphabet)
      (MatchRelB4TypedLiteral.tree alphabet) (MatchRelM3Coverage.graph alphabet)
      (selectedRun selection refusal.measurements) = some (refusal.raw alphabet) := by
  have h := MatchRelM3Coverage.five_outcomes alphabet selection.backend (mode selection.orientation)
  change MatchArena.invoke MatchRelM3Coverage.resources (MatchRelM3Coverage.graph alphabet)
    (RustParserAnchors.eraseAnchors (MatchRelB4TypedLiteral.tree alphabet).expr)
    (MatchOrient.worker selection.backend) (mode selection.orientation)
    (MatchSource.limits refusal.cap 1 refusal.samples) (MatchRelM3Coverage.pattern alphabet)
    (MatchSource.clock refusal.samples 1) = _
  have erase : RustParserAnchors.eraseAnchors (MatchRelB4TypedLiteral.tree alphabet).expr =
      MatchRelM3Coverage.literal alphabet := by
    simp [MatchRelB4TypedLiteral.tree, MatchRelM3Coverage.literal, RustParserAnchors.eraseAnchors]
  rw [erase, ← MatchRelM3Coverage.source_invocation_eq]
  change MatchRelM3Coverage.sampledInvocation alphabet selection.backend (mode selection.orientation)
    refusal.cap 1 refusal.samples true = _
  cases refusal
  · exact h.2.2.2.1
  · exact h.2.2.2.2

private theorem terminal_for_invocation {rs : RustNfaArena.Resources} {g : RustNfaArena.Nfa}
    (wf : RustNfaArena.NfaWF rs g) (expr : RustAstAdapter.Expr)
    (impl : RustPublicMembership.Implementation) (orientation : MatchOrient.Mode)
    (input : String) (cap deadline : Nat) (samples : MatchSource.Samples)
    (ms : Nat) {raw : RawResult}
    (workerRun : MatchArena.invoke rs g expr impl orientation (MatchSource.limits cap deadline samples) input ms =
      some raw) :
    MatchRelG1.terminalPoll impl rs g expr orientation input cap deadline samples =
      some (MatchRelD4FirstStop.terminalIndex raw) := by
  by_cases nfa : impl = .nfa
  · subst impl
    rw [MatchArena.invoke] at workerRun
    obtain ⟨report, scan, result⟩ := Option.map_eq_some_iff.mp workerRun
    rw [MatchRelC4.raw_witness_restored] at result
    subst raw
    have routed := (MatchRelG1Nfa.oriented_run_is_configured wf orientation cap deadline samples input).trans scan
    have ran : MatchPolledLoop.backend (MatchArena.routedGraph g orientation)
        rs.stateSlots cap deadline (MatchSource.clock samples) (MatchOrient.send orientation input) =
        some report := by
      simpa [MatchRelC4.orientedRun, MatchRelG1Nfa.oriented_graph_is_routed wf orientation] using routed
    have charges := MatchExactAdmission.exact_charges ran
    simp only [MatchRelG1.terminalPoll, routed, Option.map_some, Option.some.injEq]
    cases stop : report.stop with
    | decided answer =>
      simp only [MatchExactAdmission.Charges, stop] at charges
      cases answer <;> simp [MatchRelD4FirstStop.terminalIndex, MatchOrient.nfaRaw,
        MatchOrient.nfaCode, MatchOrient.decision, MatchOrient.emit, stop, charges.2.1, charges.2.2]
    | timeout =>
      simp only [MatchExactAdmission.Charges, stop] at charges
      simp [MatchRelD4FirstStop.terminalIndex, MatchOrient.nfaRaw, MatchOrient.nfaCode,
        MatchOrient.emit, stop, charges.2.1, charges.2.2]
    | stateLimit key =>
      simp only [MatchExactAdmission.Charges, stop] at charges
      simp [MatchRelD4FirstStop.terminalIndex, MatchOrient.nfaRaw, MatchOrient.nfaCode,
        MatchOrient.emit, stop, charges.2.2.2]
  · rw [MatchRelG1.poll_for_residual nfa]
    exact congrArg some (MatchRelD4Terminal.invoke_terminal nfa workerRun).1.symm

theorem typed_refusal_terminal_poll (refusal : LiteralRefusal) (alphabet : Alphabet) (rule : Rule)
    (selection : RegexConfig.Selection) :
    let job := refusal.job alphabet rule
    let cfg := refusal.config alphabet
    let u := selectedRun selection refusal.measurements
    MatchRelG1.terminalPoll (MatchOrient.worker u.backend) job.rs (MatchRelM3Coverage.graph alphabet)
      (RustParserAnchors.eraseAnchors (MatchRelB4TypedLiteral.tree alphabet).expr)
      u.orientation job.subject (request job cfg).cap (request job cfg).deadline refusal.samples = some 1 := by
  have terminal := terminal_for_invocation (MatchRelB4TypedLiteral.graph_exact alphabet).2.1
    (RustParserAnchors.eraseAnchors (MatchRelB4TypedLiteral.tree alphabet).expr)
    (MatchOrient.worker selection.backend) (mode selection.orientation)
    (refusal.job alphabet rule).subject refusal.cap 1 refusal.samples
    (MatchSource.clock refusal.samples 1) (worker_refuses refusal alphabet rule selection)
  have index : MatchRelD4FirstStop.terminalIndex (refusal.raw alphabet) = 1 := by
    cases refusal <;> rfl
  rw [index] at terminal
  exact terminal

/-- The admitted M3 literal produces the exact typed refusal and publishes it
through both configured output formats under every CI rule. -/
theorem typed_literal_refusal (refusal : LiteralRefusal) (alphabet : Alphabet) (rule : Rule)
    (selection : RegexConfig.Selection) (ext : RegexConfig.Error → String) :
    let job := refusal.job alphabet rule
    let doc := refusal.document alphabet rule
    let u := selectedRun selection refusal.measurements
    ∃ x : Observation,
      MatchArena.directAnalyze job.rs (request job (refusal.config alphabet)) u = some (.inr x) ∧
      x.labels = MatchOrient.metadata selection.backend (mode selection.orientation) ∧
      x.data.verdict = .unknown ∧ x.data.id = refusal.diagnostic ∧
      x.data.counters = ⟨2, 1, refusal.generated⟩ ∧
      x.data.witness = none ∧ x.data.input = none ∧
      x.data.phases = ⟨1, 2, refusal.backendMs, 0, 0⟩ ∧
      doc.pre.d = refusal.decision ∧ doc.pre.counters = x.data.counters ∧
      doc.pre.phases = x.data.phases ∧ doc.renderingMs = 4 ∧
      MatchArena.runDirect ext job u =
        some ⟨literalRefusalExit rule, MatchText.bytes job.stats (.normal doc), ByteArray.empty⟩ ∧
      runConfiguredJson ext job selection refusal.measurements =
        .ok ⟨literalRefusalExit rule, jsonBytes selection.backend (mode selection.orientation) (.normal doc),
          ByteArray.empty⟩ := by
  let job := refusal.job alphabet rule
  let cfg := refusal.config alphabet
  let g := MatchRelM3Coverage.graph alphabet
  let u := selectedRun selection refusal.measurements
  let x := observed u.backend u.orientation (request job cfg) g u.t (refusal.raw alphabet)
  let doc := refusal.document alphabet rule
  have sized : MatchConfig.Sized job.rs.wordMax cfg.val := by
    change refusal.cap ≤ 2 ^ 64 - 1 ∧ 1000 ≤ 2 ^ 64 - 1 ∧ 1 < 2 ^ 64 ∧
      -(2 ^ 31 : Int) ≤ 10 ∧ (10 : Int) < 2 ^ 31
    cases refusal <;> decide +kernel
  have started : startup ext job = .ok (cfg, ByteArray.empty) :=
    MatchRelB4TypedLiteral.startup_exact alphabet refusal.cap 1 1000 false 10 rule true
      (refusal.valid alphabet) ext
  have parsed : ParserSites.parse (request job cfg).policy job.pattern =
      .ok (MatchRelB4TypedLiteral.tree alphabet) :=
    MatchRelB4TypedLiteral.parse_exact alphabet refusal.cap 1 1000 false 10 rule true
      (refusal.valid alphabet)
  have ready : MatchArena.Ready job.rs (MatchRelB4TypedLiteral.tree alphabet).expr g :=
    MatchRelB4TypedLiteral.graph_exact alphabet
  have decision : asDecision job.subject (refusal.raw alphabet).code = some refusal.decision := by
    cases refusal <;> rfl
  obtain ⟨analyze, text, json⟩ := fixed_publication sized started parsed ready selection
    (worker_refuses refusal alphabet rule selection) decision
  change MatchArena.directAnalyze job.rs (request job cfg) u = some (.inr x) at analyze
  have verdict : x.data.verdict = .unknown := by cases refusal <;> rfl
  have exit : exitCode (MatchConfig.policy cfg job.rule) x.data.verdict = literalRefusalExit rule := by
    rw [verdict]
    cases rule <;> rfl
  have timeFits : elapsed (.result (.normal doc)) < 2 ^ 128 := by
    cases refusal
    · change 8 < 2 ^ 128
      decide +kernel
    · change 9 < 2 ^ 128
      decide +kernel
  change MatchArena.runDirect ext job u =
    (if elapsed (.result (.normal doc)) < 2 ^ 128 then _ else none) at text
  change runConfiguredJson ext job selection refusal.measurements =
    (if elapsed (.result (.normal doc)) < 2 ^ 128 then _
      else .error (.rendering .timingOverflow)) at json
  rw [ite_eq_left timeFits, exit] at text json
  refine ⟨x, analyze, rfl, verdict, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, rfl, text, json⟩
  all_goals cases refusal <;> rfl

/-- Every listed alphabet/selection has two refusal cases, each executed with
four CI policies and two formats. -/
def literalRefusalCalls : List (((Alphabet × RegexConfig.Selection) × LiteralRefusal) × Rule × Bool) :=
  ((routes.product [.stateLimit, .timeout]).product (ciRules.product [false, true]))

set_option maxRecDepth 4000 in
theorem literal_refusal_call_count : literalRefusalCalls.length = 1344 := by decide +kernel

def runLiteralRefusal (ext : RegexConfig.Error → String) (refusal : LiteralRefusal) (alphabet : Alphabet)
    (rule : Rule) (selection : RegexConfig.Selection) (json : Bool) : Option Process :=
  let job := refusal.job alphabet rule
  if json then (runConfiguredJson ext job selection refusal.measurements).toOption
  else MatchArena.runDirect ext job (selectedRun selection refusal.measurements)

theorem literal_refusal_cross_product (ext : RegexConfig.Error → String) :
    ∀ row ∈ literalRefusalCalls,
      let ((alphabet, selection), refusal) := row.1
      let (rule, json) := row.2
      let doc := refusal.document alphabet rule
      runLiteralRefusal ext refusal alphabet rule selection json =
        some ⟨literalRefusalExit rule,
          if json then jsonBytes selection.backend (mode selection.orientation) (.normal doc)
          else MatchText.bytes (refusal.job alphabet rule).stats (.normal doc),
          ByteArray.empty⟩ := by
  rintro ⟨⟨⟨alphabet, selection⟩, refusal⟩, rule, format⟩ _
  have publication := typed_literal_refusal refusal alphabet rule selection ext
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, text, json⟩ := publication
  cases format <;> simp [runLiteralRefusal, text, json, Except.toOption]

end RegexRel.MatchRelG3
