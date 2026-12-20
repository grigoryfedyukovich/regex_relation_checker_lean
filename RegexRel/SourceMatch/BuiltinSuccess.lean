module

public import RegexRel.SourceMatch.BuiltinWorkers

/-! The graph used by the check is the compilation result. Its bit is
derived independently of the selected worker, including on resource exits. -/

@[expose] public section
namespace RegexRel.SourceMatch.Builtin

open RustNfaArena (Resources Nfa NfaWF)
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3Analyze (captured contract captured_analyzer_refines)
open MatchRelG3Lift (Out Wire checked)
open MatchRelG3Measured (Hashes)
open MatchReport (RawResult Record)
open MatchCLI (Request)
open MatchSource (Samples)
open RegexConfig (Selection)
open Public (Time Domain)
open MatchRelG3Domain (Certified Receipt)
open MatchConfig (Job request)
open MatchRelG3Pipeline (params record_identified)
open RustPublicParsedMatch (sourceWord)

variable {files : BuiltinPin.Files} {p : MatchRelA1MirDecode.Lookup}
  {ext : RegexConfig.Error → String} {j : Job} {sel : Selection} {r : Receipt}
  {rs : Resources} {t : Time} {cfg : NativeConfig} {pattern subject : String}

theorem replay (pin : BuiltinPin.load files = some p)
    (cert : Certified ext j sel (session t sel) t.worker r) :
    Report.replay Public.methods j.rs.stateSlots r.analysis.graph j.subject =
      some r.validator.exit.bit := by
  have wf := cert.2.1.compiled.1.2.1
  have bound := BuiltinPin.nfa_bound pin
  obtain ⟨o,⟨played,_,meaning,_⟩,_⟩ :=
    matches_source_trace bound binary_valid (Edges.packed_valid wf false) wf wf.stateSlots j.subject
  simp only [NfaPin.validate, NfaPin.link, bound, Option.map_some, Option.bind_some] at played
  have lang := cert.2.1.compiled.2.2.2.1
  rw [lang] at meaning
  have bit : o.exit.bit = r.validator.exit.bit := by
    exact Bool.eq_iff_iff.mpr (meaning.trans cert.2.2.member.symm)
  rw [Report.replay, Public.methods, played, ← bit]
  rfl

theorem validate (pin : BuiltinPin.load files = some p)
    (platform : 100000 ≤ j.rs.wordMax) (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (cert : Certified ext j sel (session t sel) t.worker r)
    (total : r.analysis.observation.data.total < 2^128) :
    Report.validate Public.methods t.measured r.analysis.graph j.rs.stateSlots j.subject
      (MatchReport.fromOutcome (params j (session t sel) r) j.subject r.analysis.raw) =
      some (r.analysis.observation.data,.ok ()) := by
  rw [record_identified platform typed cert] at total ⊢
  exact MatchRelA4ValidateRefine.checkRecordWithDebug_success _ _ _ _ _ _ _ _
    (replay pin cert) (MatchRelG3Pipeline.validator_agrees cert) total

def result (r : Receipt) : Wire :=
  some (.ok (.inl r.analysis.observation.data),[.graph,.expression])

theorem success (pin : BuiltinPin.load files = some p)
    (platform : 100000 ≤ j.rs.wordMax) (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (cert : Certified ext j sel (session t sel) t.worker r)
    (args : request j r.config = cfg.request j.pattern j.subject)
    (h : Domain j.rs t cfg j.pattern j.subject) :
    analyze files j.rs t cfg sel j.pattern j.subject = result r := by
  have total := (times platform typed cert h.time).2
  have base := (MatchRelG3Assemble.base_bound platform typed cert).trans_lt total
  have width := h.scalarWidth
  rw [MatchSubjectIdentity.source_length] at width
  have target : j.rs.wordMax < 2^64 := by rw [h.machine]; decide
  have ready := MatchRelG3Assemble.request_width platform typed target width cert
  have parse := cert.2.1.parsed
  rw [args] at parse
  change ParserSites.parse cfg.policy j.pattern = .ok r.analysis.tree at parse
  have entry := Parse.entry_exact MatchRelB2MirEndpoint.defaultAddress cfg j.pattern h.parser
  rw [Parse.run_exact,parse] at entry
  have build := (Build.run_eq j.rs r.analysis.tree).trans cert.2.1.compiled.1.1
  have worker := fired pin cert ready
  have made := MatchRelA4BaseReport.captured_report_with_base_refines
    (Orient.runtime sel (request j r.config)) r.analysis.graph j.subject r.analysis.raw
    (params j (session t sel) r).cfg t.measured.parsingMs t.measured.buildMs sel
  change t.measured.parsingMs + t.measured.buildMs + r.analysis.raw.analysis +
    r.analysis.raw.extraction < 2^128 at base
  rw [ite_eq_left base] at made
  have check := validate pin platform typed cert total
  rw [program pin,run,captured_analyzer_refines,← args]
  simp only [contract,services,entry,Option.bind_eq_bind,Option.bind_some,build,worker]
  change ((MatchRelA4BaseReport.executeWithBase _ _ _ _ _ _ _ _ _).map Sum.inl).bind _ = _
  erw [made]
  simp only [Option.map_some,Option.bind_some]
  erw [check]
  rfl

end RegexRel.SourceMatch.Builtin
