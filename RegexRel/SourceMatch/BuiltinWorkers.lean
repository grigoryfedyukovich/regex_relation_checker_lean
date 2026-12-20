module

public import RegexRel.SourceMatch.BuiltinRun
public import RegexRel.SourceMatch.BuiltinPin
public import RegexRel.SourceMatch.PublicProof
public import RegexRel.MatchRelG3TimeEnvelope

/-! The NFA arm uses the graph passed to the dynamic method. This
can be the reversed graph. The validator always takes the original. -/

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

def analyze (files : BuiltinPin.Files) (rs : Resources) (t : Time)
    (cfg : NativeConfig) (sel : Selection) (pattern subject : String) : Wire := do
  let _ ← BuiltinPin.load files
  let code ← Public.program files.publicFiles
  MatchRelG3Analyze.run code (services rs t cfg)
    ⟨pattern, subject, cfg.request pattern subject, sel⟩

theorem program (pin : BuiltinPin.load files = some p) :
    analyze files rs t cfg sel pattern subject = run rs t cfg sel pattern subject := by
  rw [analyze,pin,Public.program_exact (BuiltinPin.public_bound pin)]
  rfl

theorem refuses (bad : BuiltinPin.load files = none) :
    analyze files rs t cfg sel pattern subject = none := by simp [analyze,bad]

theorem nfa_eq (pin : BuiltinPin.load files = some p) (h : Hashes) (samples : Samples)
    (g : Nfa) (wf : NfaWF rs g) (s : String) (len : s.length < 2^64) (q : Request) :
    nfa rs samples g s q = (MatchRelG3Execution.methods h rs samples).nfa g s q := by
  let x : MatchRelC3Timed.Invocation := ⟨g,rs.stateSlots,q.cap,q.deadline,s,samples⟩
  have agree := (NfaPin.methods_linked (BuiltinPin.nfa_bound pin) binary_valid
    (Edges.packed_valid wf false) rs.stateSlots).2
  have size : (sourceWord x.subject).length < 2^64 := by
    rw [MatchSubjectIdentity.source_length]; exact len
  obtain ⟨report,out,model,ran,good⟩ :=
    Timed.run_total _ (Seen.laws Public.collisions) Public.methods x wf wf.stateSlots agree size
  change (Timed.run _ _ x).toOption.map (·.live.report.raw) = MatchRelC3Timed.defaultRaw x
  rw [MatchRelC3Timed.default_raw_exact x wf wf.stateSlots size,model,ran]
  simp only [Except.toOption,Option.map_some,good.observations.1,MatchRelC3Timed.project_raw]

theorem dispatch_eq (pin : BuiltinPin.load files = some p) (h : Hashes) (samples : Samples)
    (tree : Parsed) (g : Nfa) (wf : NfaWF rs g) (len : subject.length < 2^64) (q : Request) :
    Orient.dispatch (workers h rs samples) sel tree g subject q =
      MatchRelG3Wrapped.wrapped (MatchRelG3Recursive.methods h rs samples).invoke sel
        (RustParserAnchors.eraseAnchors tree.expr) g subject q := by
  rw [Orient.dispatch_congr _ (MatchRelG3Execution.methods h rs samples) rs sel tree g subject q wf len
    (fun k ok _ s size => nfa_eq pin h samples k ok s size q)
    (funext fun e => funext fun s => funext (Brzo.run_eq h rs samples e s))
    (funext fun e => funext fun s => funext (Anti.run_eq h rs samples e s)),
    Orient.dispatch_eq h rs samples sel tree g subject q wf,
    MatchRelG3Measured.choose, MatchRelG3Workers.factory_composition, MatchRelG3Execution.methods_eq]

theorem fired (pin : BuiltinPin.load files = some p)
    (cert : Certified ext j sel (session t sel) t.worker r)
    (width : MatchRelG3Wrapped.Width j r.config) :
    Orient.dispatch (workers hashes j.rs t.worker) sel r.analysis.tree r.analysis.graph
      j.subject (request j r.config) = some r.analysis.raw := by
  rw [dispatch_eq pin hashes t.worker _ _ cert.2.1.compiled.1.2.1 width.length]
  exact MatchRelG3Wrapped.certified_dispatch cert width (MatchRelG3Recursive.methods_exact hashes j.rs t.worker)

theorem times (platform : 100000 ≤ j.rs.wordMax) (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (cert : Certified ext j sel (session t sel) t.worker r) (valid : t.Valid j.subject.length) :
    r.analysis.terminal ≤ j.subject.length ∧ r.analysis.observation.data.total < 2^128 := by
  have env : MatchRelG3TimeEnvelope.Within j.subject (session t sel) t.worker :=
    ⟨MatchRelG3MeterWidths.millis_fits74 valid.parse,MatchRelG3MeterWidths.millis_fits74 valid.build,
      MatchRelG3MeterWidths.millis_fits74 valid.validation,by change 0 < 2^74; decide,valid.duration _ le_rfl⟩
  obtain ⟨index,room⟩ := MatchRelG3TimeEnvelope.certified_times cert env
  unfold MatchCLI.FitsTime at room
  rw [MatchRelG3Reply.total_decomposition platform typed cert] at room
  exact ⟨index, (Nat.le_add_right _ _).trans_lt room⟩

end RegexRel.SourceMatch.Builtin
