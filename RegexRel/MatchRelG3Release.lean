module

public import RegexRel.MatchRelG2Complete
public import RegexRel.MatchRelG1Replay
public import RegexRel.MatchRelB1Request

@[expose] public section
namespace RegexRel.MatchRelG3

open RustNfaArena (Nfa)
open RustParserRecursive (Parsed)
open RustPublicMembership (Implementation)
open RustPublicParsedMatch (sourceWord)
open MatchConfig (Job Checked request input)
open MatchOrient (Mode Run Observation worker mode parameters)
open MatchReport (RawResult asDecision normalized claim)
open MatchJSON (Decision Document)
open MatchSource (Samples)
open MatchRelF3 (selectedRun)
open MatchRelG1 (RouteCertificate)
open MatchRelE3 (Profile)
open MatchRelG2 (Publication)

structure RouteIndex where
  implementation : Implementation
  orientation : Mode

def selectedIndex (selection : RegexConfig.Selection) : RouteIndex :=
  ⟨worker selection.backend, mode selection.orientation⟩

/-- The returned data identifies a single parse, compiled graph and worker
result, and determines both modeled process formats. -/
structure ReleaseReceipt where
  tree : Parsed
  graph : Nfa
  profile : Profile
  tests : List AnalysisFirstStop.Test
  terminal : Nat
  raw : RawResult
  observation : Observation
  decision : Decision

def ReleaseReceipt.document (r : ReleaseReceipt) (j : Job) (c : Checked)
    (measurements : Run) : Document :=
  normalized (parameters (request j c) r.graph measurements.t) r.raw
    measurements.t.validationMs measurements.t.renderingMs r.decision

/-- A release assertion about the executable Lean model of the typed
request. Publication includes the timing-overflow outcome. -/
structure ModelRelease (index : RouteIndex) (ext : RegexConfig.Error → String) (j : Job) (c : Checked)
    (configBytes : ByteArray) (selection : RegexConfig.Selection) (measurements : Run)
    (samples : Samples) (r : ReleaseReceipt) : Prop where
  routeIndex : selectedIndex selection = index
  worker : RustPublicMembership.implementation (MatchOrient.select selection.backend selection.inner) =
    index.implementation
  effective : RegexConfig.invocation j.rs.wordMax (input j.files) j.flags selection =
    .ok ⟨c.val, selection, j.rs.wordMax⟩
  requestIdentity : MatchRelB1.bindRequest ⟨c.val, selection, j.rs.wordMax⟩ j.pattern j.subject =
    (request j c, selection)
  parsed : ParserSites.parse (request j c).policy j.pattern = .ok r.tree
  compiled : MatchRelB4.CompiledGraph j c r.tree r.graph
  route : RouteCertificate j c (selectedRun selection measurements) samples r.tree r.graph
    r.profile r.tests r.terminal r.raw r.observation
  decision : asDecision j.subject r.raw.code = some r.decision
  publication : Publication ext j c configBytes selection measurements samples r.terminal
    r.raw r.observation (r.document j c measurements)
  replay : ∃! observed, MatchRelA4.validate r.graph j.rs.stateSlots (sourceWord j.subject) = some observed ∧
    (observed.exit.bit = true ↔ sourceWord j.subject ∈ MatchArena.source j c) ∧
    ∀ answer, claim r.raw.code = some answer → observed.exit.bit = answer

theorem match_release_contract {ext : RegexConfig.Error → String} {j : Job} {c : Checked}
    {configBytes : ByteArray} (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (startup : MatchConfig.startup ext j = .ok (c, configBytes))
    (admitted : MatchRelB4.TextAdmitted j c) (selection : RegexConfig.Selection)
    (measurements : Run) (samples : Samples) :
    ∃! r, ModelRelease (selectedIndex selection) ext j c configBytes selection measurements samples r := by
  obtain ⟨tree, parsed, graph, ⟨compiled, p, tests, terminal, raw, x, cert, decision, decided, output⟩, _⟩ :=
    MatchRelG2.match_process_complete platform typed startup admitted selection measurements samples
  have size := MatchArena.startup_size platform typed startup
  have validation := MatchRelG1.route_replays_original size parsed compiled cert
  obtain ⟨invocation, bound, chosen, _⟩ :=
    MatchRelB1.request_bound j selection ext c configBytes platform typed startup
  refine ⟨⟨tree, graph, p, tests, terminal, raw, x, decision⟩,
    ⟨rfl, chosen, invocation, bound, parsed, compiled, cert, decided, output, validation⟩, ?_⟩
  rintro ⟨otherTree, otherGraph, otherProfile, otherTests, otherTerminal, otherRaw,
    otherObservation, otherDecision⟩ other
  have treeEq : otherTree = tree := Except.ok.inj (other.parsed.symm.trans parsed)
  subst otherTree
  have built := compiled
  obtain ⟨ready, _⟩ := built
  have otherBuilt := other.compiled
  obtain ⟨otherReady, _⟩ := otherBuilt
  have graphEq : otherGraph = graph := Option.some.inj (otherReady.1.symm.trans ready.1)
  subst otherGraph
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := MatchRelG1.route_certificate_unique other.route cert
  have decisionEq : otherDecision = decision := Option.some.inj (other.decision.symm.trans decided)
  subst otherDecision
  rfl

end RegexRel.MatchRelG3
