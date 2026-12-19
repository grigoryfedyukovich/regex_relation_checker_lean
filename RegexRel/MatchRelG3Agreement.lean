module

public import RegexRel.MatchRelG3Release

@[expose] public section
namespace RegexRel.MatchRelG3

open MatchConfig (Job Checked request)
open MatchOrient (Run)
open MatchSource (Samples)

def selectionFor (route : RouteIndex) : RegexConfig.Selection :=
  ⟨MatchRelG1.builtinBackend route.implementation, .automata,
    match route.orientation with
    | .forward => .forward
    | .reversed => .reversed
    | .auto => .auto⟩

theorem route_selection_exact (index : RouteIndex) : selectedIndex (selectionFor index) = index := by
  rcases index with ⟨implementation, direction⟩
  cases implementation <;> cases direction <;> rfl

/-- Every route index can be supplied by a typed selection with the
corresponding built-in backend, including automatic orientation. -/
theorem release_for_route {ext : RegexConfig.Error → String} {j : Job} {c : Checked}
    {bytes : ByteArray} (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (startup : MatchConfig.startup ext j = .ok (c, bytes))
    (admitted : MatchRelB4.TextAdmitted j c) (index : RouteIndex)
    (measurements : Run) (samples : Samples) :
    ∃! r, ModelRelease index ext j c bytes (selectionFor index) measurements samples r := by
  simpa only [route_selection_exact] using
    match_release_contract platform typed startup admitted (selectionFor index) measurements samples

/-- The two typed invocations independently derive their receipts. Equal
language policy and original input suffice for agreement when both decide. -/
theorem released_definitive_pair {j k : Job} {c d : Checked} {textJ textK : ByteArray}
    {extJ extK : RegexConfig.Error → String}
    (platformJ : 100000 ≤ j.rs.wordMax) (platformK : 100000 ≤ k.rs.wordMax)
    (typedJ : MatchConfig.Typed j.rs.wordMax j.flags)
    (typedK : MatchConfig.Typed k.rs.wordMax k.flags)
    (startupJ : MatchConfig.startup extJ j = .ok (c, textJ))
    (startupK : MatchConfig.startup extK k = .ok (d, textK))
    (admittedJ : MatchRelB4.TextAdmitted j c) (admittedK : MatchRelB4.TextAdmitted k d)
    (samePattern : j.pattern = k.pattern) (sameSubject : j.subject = k.subject)
    (samePolicy : (request j c).policy = (request k d).policy)
    (a b : RegexConfig.Selection) (u v : Run) (s t : Samples) :
    ∃ l r,
      ModelRelease (selectedIndex a) extJ j c textJ a u s l ∧
      ModelRelease (selectedIndex b) extK k d textK b v t r ∧
      ((l.observation.data.verdict = .yes ∨ l.observation.data.verdict = .no) →
        (r.observation.data.verdict = .yes ∨ r.observation.data.verdict = .no) →
        l.observation.data.verdict = r.observation.data.verdict ∧
        l.observation.data.witness = r.observation.data.witness ∧
        l.observation.data.input = r.observation.data.input ∧
        MatchCLI.status (.normal (l.document j c u)) = MatchCLI.status (.normal (r.document k d v))) := by
  obtain ⟨l, releasedJ, _⟩ := match_release_contract platformJ typedJ startupJ admittedJ a u s
  obtain ⟨r, releasedK, _⟩ := match_release_contract platformK typedK startupK admittedK b v t
  refine ⟨l, r, releasedJ, releasedK, ?_⟩
  intro definitiveJ definitiveK
  obtain ⟨same, witness, input⟩ := MatchRelG1Nfa.configured_definitive_pair
    (MatchArena.startup_size platformJ typedJ startupJ)
    (MatchArena.startup_size platformK typedK startupK)
    releasedJ.parsed releasedK.parsed samePattern sameSubject samePolicy
    releasedJ.route.analysis releasedK.route.analysis definitiveJ definitiveK
  exact ⟨same, witness, input, releasedJ.publication.verdict.trans
    (same.trans releasedK.publication.verdict.symm)⟩

end RegexRel.MatchRelG3
