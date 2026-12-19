module

public import RegexRel.MatchRelG3FixtureResources
public import RegexRel.MatchRelG2MeteredReport

@[expose] public section
namespace RegexRel.MatchRelG3

open MatchConfig (request)
open MatchOrient (parameters)
open MatchRelG1 (RouteCertificate)
open MatchRelG1Resources (flatSamples)

theorem raw_match_extraction_zero {rs g e impl mode lim subject ms raw}
    (ran : MatchArena.invoke rs g e impl mode lim subject ms = some raw) :
    raw.extraction = 0 := by
  cases impl with
  | nfa =>
    obtain ⟨r,_,eq⟩ := Option.map_eq_some_iff.mp ran
    rw [← eq,MatchOrient.receive_payload]
    rfl
  | derivative | antimirov =>
    rw [← Option.some.inj ran,MatchOrient.receive_payload]
    rfl

/-- Distinct domain observations exercise independent integer flooring for
parsing, graph construction, validation and rendering. -/
def fixtureMeasurements : MatchJSON.Measured :=
  MatchRelG2MeteredReport.domainMeasurements 1000001 2000002 3000003 4000004

theorem fixture_publication_numbers {j c u z g p tests terminal raw x} (anchor : Nat)
    (cert : RouteCertificate j c u (flatSamples anchor) z g p tests terminal raw x)
    (ready : MatchArena.Ready j.rs z.expr g)
    (sized : MatchConfig.Sized j.rs.wordMax c.val)
    (parsed : ParserSites.parse (request j c).policy j.pattern = .ok z)
    (fits : p.Fits (flatSamples anchor) (request j c).cap (request j c).deadline)
    (measured : u.t = fixtureMeasurements) (d : MatchJSON.Decision) :
    let doc := MatchReport.normalized (parameters (request j c) g u.t) raw
      u.t.validationMs u.t.renderingMs d
    let outcome := MatchCLI.Outcome.result (.normal doc)
    x.data.phases = ⟨1,2,0,0,3⟩ ∧ x.data.total = 6 ∧
      doc.pre.phases = x.data.phases ∧ doc.pre.counters = x.data.counters ∧
      doc.renderingMs = 4 ∧ MatchCLI.elapsed outcome = 10 ∧ MatchCLI.FitsTime outcome := by
  let meter : MatchRelG2MeteredReport.Meter := ⟨raw.visited,raw.generated,0⟩
  have rawZero := cert.terminalElapsed.trans (flat_clock_zero anchor terminal)
  have exact : meter.Matches raw := ⟨rfl,rfl,rawZero,raw_match_extraction_zero cert.rawRun⟩
  let doc := MatchReport.normalized (parameters (request j c) g u.t) raw
      u.t.validationMs u.t.renderingMs d
  let timed := {u with
    clock := MatchSource.clock (flatSamples anchor)
    ms := MatchSource.clock (flatSamples anchor) terminal}
  obtain ⟨known,unique,_,_,observed⟩ := MatchArena.raw_exact sized parsed ready timed
  have eq := (unique raw).mp cert.rawRun
  rw [← eq, MatchArena.analysis_eq] at observed
  have same : x = MatchOrient.observed u.backend u.orientation (request j c) g u.t raw :=
    Sum.inr.inj (Option.some.inj (cert.analysis.symm.trans observed))
  have decisive := cert.exactVerdicts.definite.mpr fits
  have recorded : x.data.verdict = MatchReport.verdictOf raw.code :=
    (congrArg (fun x => x.data.verdict) same).trans (MatchReport.kept ..).2.2
  have check : (MatchReport.claim raw.code).isSome = true := by
    rw [recorded] at decisive
    rcases decisive with yes | no
    · rw [(MatchReport.classifies raw.code).1.mp yes]
      rfl
    · rw [(MatchReport.classifies raw.code).2.1.mp no]
      rfl
  have charged : MatchReport.charge raw.code u.t.validationMs = 3 := by
    simp only [MatchReport.charge,check,ite_true,measured]
    rfl
  have metrics := MatchRelG2MeteredReport.observed_worker_meter exact
    u.backend u.orientation (request j c) g u.t
  have normalized := MatchRelG2MeteredReport.normalized_worker_meter exact
    u.backend u.orientation (request j c) g u.t d
  have phases : x.data.phases = ⟨1,2,0,0,3⟩ := by
    rw [same,metrics.2.2.2.1,charged,measured]
    rfl
  have total : x.data.total = 6 := by
    rw [same,metrics.2.2.2.2,charged,measured]
    rfl
  have elapsed : MatchCLI.elapsed (.result (.normal doc)) = 10 := by
    rw [normalized.2.2.1,charged,measured]
    rfl
  refine ⟨phases,total,?_,?_,?_,elapsed,?_⟩
  · exact normalized.2.1.trans (congrArg (fun x => x.data.phases) same).symm
  · exact normalized.1.trans (congrArg (fun x => x.data.counters) same).symm
  · change u.t.renderingMs = 4
    rw [measured]; rfl
  · change MatchCLI.elapsed (.result (.normal doc)) < 2^128
    rw [elapsed]; decide

end RegexRel.MatchRelG3
