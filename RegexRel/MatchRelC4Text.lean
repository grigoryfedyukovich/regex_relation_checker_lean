module

public import RegexRel.MatchRelB4G1Admission
public import RegexRel.MatchRelB4Coherence
public import RegexRel.MatchRelG1NfaConsequences
public import RegexRel.MatchRelE3Profile
public import RegexRel.MatchRelA4Wired

@[expose] public section
namespace RegexRel.MatchRelC4Text

open RustNfaArena RustNfaMatch
open MatchConfig (Job Checked request)
open MatchOrient (Mode send Run worker result Observation)
open MatchSource (Samples clock)
open RustPublicParsedMatch (sourceWord)
open MatchRelC4 (orientedGraph orientedRun)
open MatchRelE3 (Profile leastDeadline)
open MatchRelB4 (TextAdmitted)

/-- The planner takes only setup resources, pattern policy, mode and text.
The timed worker, clock, deadline, cap and reported verdict are absent. -/
def plan (rs : Resources) (p : RegexSourceLanguage.Policy) (mode : Mode)
    (pattern subject : String) : Option (List Key) := do
  let tree ← (ParserSites.parse p pattern).toOption
  let g ← RustNfaCompile.fromExpr rs (RustParserAnchors.eraseAnchors tree.expr)
  let active ← orientedGraph mode g
  let first ← RustNfaStep.startSubset active rs.stateSlots
  prefixStates active rs.stateSlots (sourceWord (send mode subject)) first

theorem plan_exact {j : Job} {c : Checked} {tree g active first keys} {mode : Mode}
    (parsed : ParserSites.parse (request j c).policy j.pattern = .ok tree)
    (ready : MatchArena.Ready j.rs tree.expr g)
    (prepared : orientedGraph mode g = some active)
    (installed : RustNfaStep.startSubset active j.rs.stateSlots = some first)
    (path : Route active j.rs.stateSlots first (sourceWord (send mode j.subject)) keys) :
    plan j.rs (request j c).policy mode j.pattern j.subject = some keys ∧
    keys.length = j.subject.length + 1 ∧ 0 < keys.toFinset.card := by
  refine ⟨?_, ?_, Finset.card_pos.mpr ⟨first, List.mem_toFinset.mpr (route_starts path)⟩⟩
  · simp only [plan, parsed, Except.toOption, Option.bind_eq_bind, Option.bind_some,
      ready.1, prepared, installed, MatchExactAdmission.route_function path]
  · simpa only [MatchSubjectIdentity.source_length,
      MatchRelC4.mode_preserves_scalar_length] using route_count path

/-- M2. The cap-free planner and the original pattern language determine
every definitive result. A text-admitted job supplies no graph, parse
witness, timing success or precomputed answer. -/
theorem configured_text_exact {ext : RegexConfig.Error → String} {j : Job} {c : Checked}
    {bytes : ByteArray} (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (startup : MatchConfig.startup ext j = .ok (c, bytes)) (admitted : TextAdmitted j c)
    (u : Run) (selected : worker u.backend = .nfa) (samples : Samples) :
    let q := request j c
    let timed := {u with clock := clock samples}
    ∃ (tree : RustParserRecursive.Parsed) (g : Nfa) (first : Key) (keys : List Key)
        (r : Report) (x : Observation),
      ParserSites.parse q.policy j.pattern = .ok tree ∧
      MatchRelB4.CompiledGraph j c tree g ∧
      plan j.rs q.policy u.orientation j.pattern j.subject = some keys ∧
      keys.head? = some first ∧ keys.length = j.subject.length + 1 ∧
      0 < keys.toFinset.card ∧
      orientedRun u.orientation g j.rs.stateSlots q.cap q.deadline samples j.subject = some r ∧
      (∀ y, result j c timed = some (.inr y) ↔ y = x) ∧
      AnalysisFirstStop.Earliest q.cap q.deadline 0
        (AnalysisFirstStop.tests (clock samples) 0 {first} keys.tail)
        r.position.cursor (AnalysisExecute.reason r.stop) ∧
      MatchExactAdmission.Charges j.subject.length r ∧
      (∀ b, r.stop = .decided b → ∃ o,
        MatchRelA4.replayImage MatchRelA1Lookup.lookupImage g j.rs.stateSlots
          (sourceWord j.subject) = some o ∧ o.exit.bit = b ∧ o.visits ≤ r.transitions) ∧
      let fit := keys.toFinset.card ≤ q.cap ∧ leastDeadline samples j.subject.length ≤ q.deadline
      let member := sourceWord j.subject ∈ RegexSourceLanguage.PatternLanguage q.policy j.pattern.toList
      ((x.data.verdict = .yes ∨ x.data.verdict = .no) ↔ fit) ∧
      (x.data.verdict = .yes ↔ fit ∧ member) ∧
      (x.data.verdict = .no ↔ fit ∧ ¬ member) ∧
      (x.data.verdict = .unknown ↔ ¬ fit) ∧
      (x.data.verdict = .unknown ↔ r.stop = .timeout ∨ ∃ k, r.stop = .stateLimit k) ∧
      x.data.witness = (if x.data.verdict = .yes then
        some ⟨j.subject, "in_language", j.subject.length⟩ else none) ∧
      x.data.input = (if x.data.verdict = .no then some j.subject else none) := by
  have core := MatchRelG1Nfa.configured_nfa_exact platform typed startup
    ((MatchRelB4.g1_admitted_iff j c).mp admitted) u selected samples
  obtain ⟨tree, g, active, first, keys, r, x, parsed, ready, prep, seed, path, _, ran, _,
    unique, charges, earliest, replay, fields⟩ := core
  obtain ⟨planned, count, pos⟩ := plan_exact (j := j) (c := c) parsed ready prep seed path
  have compiled : MatchRelB4.CompiledGraph j c tree g := by
    obtain ⟨t, ok, _, _, _, h, okGraph, _⟩ :=
      MatchRelB4.compiled_request_coherent platform typed startup admitted
    obtain rfl := Except.ok.inj (ok.symm.trans parsed)
    have eq := Option.some.inj (okGraph.choose.1.symm.trans ready.1)
    exact eq ▸ okGraph
  have head : keys.head? = some first := by
    generalize sourceWord (send u.orientation j.subject) = w at path
    cases path <;> rfl
  refine ⟨tree,g,first,keys,r,x,parsed,compiled,planned,head,count,pos,ran,unique,
    earliest,charges,?_,?_⟩
  · intro b h
    rw [MatchRelA4.replayImage_eq]
    exact replay b h
  · let profile : Profile := ⟨keys.toFinset.card, j.subject.length⟩
    have bound := profile.fits_iff_bounds samples (MatchConfig.request_limits j c
      (MatchArena.startup_size platform typed startup)).2.2.1 (cap := (request j c).cap)
    have iff : MatchRelC4.Fits (request j c).cap (request j c).deadline samples j.subject keys ↔
        keys.toFinset.card ≤ (request j c).cap ∧
        leastDeadline samples j.subject.length ≤ (request j c).deadline := bound
    simpa only [iff, MatchArena.source] using fields

end RegexRel.MatchRelC4Text
