module

public import RegexRel.MatchRelG1NfaOutcome
public import RegexRel.MatchArena

@[expose] public section
namespace RegexRel.MatchRelG1Nfa

open RustNfaArena
open MatchConfig (Job Checked Sized request)
open MatchOrient MatchReport
open MatchArena (Ready nfaScan runWorker directAnalyze)
open RustParserRecursive (Parsed)
open RustPublicParsedMatch (sourceWord)

theorem configured_nfa_observation {j : Job} {c : Checked} {z : Parsed}
    (size : Sized j.rs.wordMax c.val)
    (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z)
    {g : Nfa} (ready : Ready j.rs z.expr g) {u : Run}
    (selected : worker u.backend = .nfa)
    {report : RustNfaMatch.Report}
    (ran : nfaScan j.rs g u.orientation (limits (request j c) u.clock) j.subject = some report) :
    let q := request j c
    let raw := receive u.orientation (nfaRaw (send u.orientation q.subject) u.ms report)
    let x := observed u.backend u.orientation q g u.t raw
    result j c u = some (.inr x) ∧
    directAnalyze j.rs q u = some (.inr x) ∧
    runWorker j c z g u = some raw := by
  dsimp only
  let raw := receive u.orientation (nfaRaw (send u.orientation (request j c).subject) u.ms report)
  have ranRaw : runWorker j c z g u = some raw := by
    rw [runWorker, selected, MatchArena.invoke, ran]
    rfl
  obtain ⟨r, unique, _, _, out⟩ := MatchArena.raw_exact size parsed ready u
  rw [← (unique raw).mp ranRaw] at out
  exact ⟨(MatchArena.analysis_eq ..).symm.trans out, out, ranRaw⟩

/-- Requiring setup room for the configured model's parser result does
not fix a parsed AST in the public invocation. -/
def Admitted (j : Job) (c : Checked) : Prop :=
  ∃ z, ParserSites.parse (request j c).policy j.pattern = .ok z ∧ MatchArena.Room j.rs z.expr

theorem admitted_startup_graph {ext : RegexConfig.Error → String} {j : Job}
    {c : Checked} {bytes : ByteArray} (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (start : MatchConfig.startup ext j = .ok (c, bytes))
    (admitted : Admitted j c) :
    Sized j.rs.wordMax c.val ∧
    ∃ z, ParserSites.parse (request j c).policy j.pattern = .ok z ∧
      ∃! g, Ready j.rs z.expr g := by
  have size := MatchArena.startup_size platform typed start
  obtain ⟨z, parsed, room⟩ := admitted
  exact ⟨size, z, parsed, (MatchArena.allocated_iff size parsed).mpr room⟩

end RegexRel.MatchRelG1Nfa
