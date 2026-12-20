module

public import RegexRel.SourceMatch.BuiltinEarly
public import RegexRel.SourceMatch.BuiltinTrace
public import RegexRel.SourceMatch.Orient

/-! Transfer the actual typed analysis. The receipt and validation trace are
constructed outputs. The only resource premise concerns input sizes,
allocation space, and the shape and widths of the time supply. -/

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

structure Detail (files : BuiltinPin.Files) (ext : RegexConfig.Error → String) (j : Job)
    (t : Time) (cfg : NativeConfig) (sel : Selection) (r : Receipt) : Prop where
  model : Certified ext j sel (session t sel) t.worker r
  args : request j r.config = cfg.request j.pattern j.subject
  accepted : Parse.Accepted cfg j.pattern r.analysis.tree
  ideal : Ideal j.rs cfg sel j.pattern j.subject r.analysis.tree r.analysis.graph r.analysis.profile
  oriented : Orient.Evidence files.publicFiles.nfa j.rs cfg j.pattern j.subject sel
    r.analysis.tree r.analysis.graph (workers hashes j.rs t.worker)
  worker : Orient.dispatch (workers hashes j.rs t.worker) sel r.analysis.tree r.analysis.graph
    j.subject (cfg.request j.pattern j.subject) = some r.analysis.raw
  metadata : Orient.runtime sel (cfg.request j.pattern j.subject) =
    MatchRelG3Measured.metadata sel (cfg.request j.pattern j.subject)
  timing : r.analysis.terminal ≤ j.subject.length ∧ r.analysis.observation.data.total < 2^128
  elapsed : r.analysis.raw.analysis = MatchSource.clock t.worker r.analysis.terminal
  validation : CheckedTrace j t sel r
  independent : r.validator.exit.bit = true ↔ Public.Member cfg j.pattern j.subject
  exactFields : MatchRelG1.PublicExact j.subject (Public.Member cfg j.pattern j.subject)
    (Fit j.rs t cfg sel j.pattern j.subject) r.analysis.observation.data r.analysis.raw
  counts : Fit j.rs t cfg sel j.pattern j.subject →
    r.analysis.observation.data.counters.visited = r.analysis.profile.need ∧
    r.analysis.observation.data.counters.generated = r.analysis.profile.attempts

theorem detail (pin : BuiltinPin.load files = some p)
    (platform : 100000 ≤ j.rs.wordMax) (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (cert : Certified ext j sel (session t sel) t.worker r)
    (args : request j r.config = cfg.request j.pattern j.subject)
    (h : Domain j.rs t cfg j.pattern j.subject) : Detail files ext j t cfg sel r := by
  have parsed := (ideal cert args).1
  have accepted := Parse.on_success _ _ _ ((Parse.run_ok ..).mpr parsed)
  obtain ⟨g,built,oriented⟩ := oriented_dispatch_preserves_input (cfg := cfg)
    (BuiltinPin.nfa_bound pin) h.machine parsed (h.room _ parsed) h.subjectBytes sel
    (workers hashes j.rs t.worker)
  rw [Build.run_eq,cert.2.1.compiled.1.1] at built
  obtain rfl := Option.some.inj built
  have len := h.scalarWidth
  rw [MatchSubjectIdentity.source_length] at len
  have target : j.rs.wordMax < 2^64 := by rw [h.machine]; decide
  have ran := fired pin cert (MatchRelG3Assemble.request_width platform typed target len cert)
  rw [args] at ran
  have valid := times platform typed cert h.time
  have member := cert.2.2.member
  rw [MatchArena.source,args] at member
  exact ⟨cert,args,accepted,ideal cert args,oriented,ran,Orient.runtime_eq _ _,valid,
    cert.2.1.route.terminalElapsed,checked_trace pin platform typed cert valid.2,member,
    exact_record cert args,counters cert args⟩

structure Result (files : BuiltinPin.Files) (ext : RegexConfig.Error → String) (j : Job)
    (t : Time) (cfg : NativeConfig) (sel : Selection) (wire : Wire) : Prop where
  reference_eq : wire = reference j.rs t cfg sel j.pattern j.subject
  returned : wire.isSome = true
  branches : (∃ reads, Early cfg t sel j.pattern j.subject wire reads) ∨
    ∃! r, Detail files ext j t cfg sel r ∧ wire = result r

theorem complete (pin : BuiltinPin.load files = some p)
    (platform : 100000 ≤ j.rs.wordMax) (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    {c : MatchConfig.Checked} {header : ByteArray}
    (start : MatchConfig.startup ext j = .ok (c,header))
    (args : request j c = cfg.request j.pattern j.subject)
    (h : Domain j.rs t cfg j.pattern j.subject) :
    Result files ext j t cfg sel (analyze files j.rs t cfg sel j.pattern j.subject) := by
  cases seen : Parse.run cfg j.pattern with
  | error e =>
    have first := early (sel := sel) pin h seen
    refine ⟨(program pin).trans (reference_early h.parser seen),?_,Or.inl first⟩
    obtain ⟨_,branch⟩ := first
    generalize analyze files j.rs t cfg sel j.pattern j.subject = w at branch ⊢
    cases branch <;> rfl
  | ok tree =>
    have parsed := (Parse.run_ok ..).mp seen
    have admitted : MatchRelG3Domain.Admissible ext j := by
      refine ⟨c,header,start,(MatchRelB4.text_admitted_iff ..).mpr ⟨tree,?_,(h.room _ parsed).1⟩⟩
      rw [args]
      exact parsed
    obtain ⟨r,cert,one⟩ := (MatchRelG3Domain.certified_domain platform typed ext sel
      (session t sel) t.worker).mp admitted
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (start.symm.trans cert.1))
    have got := success pin platform typed cert args h
    refine ⟨got.trans (reference_success platform typed cert args h).symm,?_,
      Or.inr ⟨r,⟨detail pin platform typed cert args h,got⟩,fun _ d => one _ d.1.model⟩⟩
    rw [got]
    rfl

variable {wire : Wire}

theorem Result.accepted (h : Result files ext j t cfg sel wire) :
    RegexSourceLanguage.TextAdmission cfg.policy j.pattern.toList ↔
      ∃ r, Detail files ext j t cfg sel r ∧ wire = result r := by
  constructor
  · intro ok
    rcases h.branches with ⟨_,bad⟩ | done
    · obtain ⟨tree,seen⟩ := (Parse.admitted ..).mp ok
      cases bad with
      | «syntax» _ wrong _ | rejected _ wrong _ => rw [seen] at wrong; contradiction
    · exact done.exists
  · rintro ⟨_,d,_⟩
    exact d.accepted.grammar

theorem Result.verdict (h : Result files ext j t cfg sel wire)
    (grammar : RegexSourceLanguage.TextAdmission cfg.policy j.pattern.toList) :
    ∃ y, wire = some (.ok (.inl y), [.graph,.expression]) ∧
      Public.Answer (Fit j.rs t cfg sel j.pattern j.subject)
        (Public.Member cfg j.pattern j.subject) y := by
  obtain ⟨r,d,got⟩ := h.accepted.mp grammar
  exact ⟨_,got,answer d.model d.args⟩

end RegexRel.SourceMatch.Builtin
