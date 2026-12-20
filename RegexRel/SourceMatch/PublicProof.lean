module

public import RegexRel.SourceMatch.PublicEarly
public import RegexRel.SourceMatch.PublicAnswer
public import RegexRel.SourceMatch.ReportTrace
public import RegexRel.SourceMatch.ReportMetadata
public import RegexRel.SourceMatch.ParseSafety

/-!
# Raw analysis from original inputs

The size guard can be discharged by an input-only estimate. The sharper
version checks the cost of a successful independent parse, without asking
for a tree, a successful parse or any execution result.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Public

open RustNfaArena (Resources Nfa NfaWF interpret)
open RustParserRecursive (Parsed)
open RustPublicParsedMatch (sourceWord)
open MatchRelG3RawNfa (NativeConfig resultRecord api)
open MatchRelG3Lift (Wire)
open MatchRelA4BaseReport (invocationRuntime pinnedBase runBase)

structure Domain (rs : Resources) (t : Time) (cfg : NativeConfig) (pattern subject : String) : Prop where
  machine : rs.wordMax = MatchRelG3CliEndpoint.wordMax
  parser : Parse.Ready pattern
  subjectBytes : subject.utf8ByteSize < 2^63
  capacity : 32 * max 4 (2 * min (max 1 cfg.cap.toNat) (subject.length + 1)) < 2^63
  time : t.Valid subject.length
  room : ∀ tree, ParserSites.parse cfg.policy pattern = .ok tree → Build.Space rs tree

variable {rs : Resources} {cfg : NativeConfig} {t : Time} {pattern subject : String}
  {tree : Parsed} {g : Nfa} {files : NfaPin.Files} {p : MatchRelA1MirDecode.Lookup}

theorem input_domain (machine : rs.wordMax = MatchRelG3CliEndpoint.wordMax)
    (parser : Parse.Ready pattern) (short : subject.utf8ByteSize + 1 < 2^57)
    (time : t.Valid subject.length) (bounds : Build.InputSpace rs cfg pattern) :
    Domain rs t cfg pattern subject := by
  have bytes : subject.length ≤ subject.utf8ByteSize :=
    (MatchSubjectIdentity.source_length subject).symm.le.trans
      (MatchRelA3Counters.scalar_count_le_utf8_bytes subject)
  exact ⟨machine,parser,by omega,by omega,time,fun _ h => bounds.space h⟩

theorem Domain.platform (h : Domain rs t cfg pattern subject) (wf : NfaWF rs g)
    (layout : MatchRelC1NfaResource.PlanLayouts g.states.length (RustNfaArena.edgeCount g.states)) :
    Platform rs (invocation rs t.worker cfg g subject) 32 :=
  ⟨wf,wf.stateSlots,layout,h.subjectBytes,⟨by decide,h.capacity⟩,
    cfg.cap.toNat_lt,cfg.deadline.toNat_lt,h.time.duration⟩

theorem Domain.scalarWidth (h : Domain rs t cfg pattern subject) :
    (sourceWord subject).length < 2^64 := by
  rw [MatchSubjectIdentity.source_length]
  exact (MatchSubjectIdentity.source_length _).symm.le.trans_lt
    ((MatchRelA3Counters.scalar_count_le_utf8_bytes subject).trans_lt
      (h.subjectBytes.trans (by decide : 2^63 < 2^64)))

structure Detail (files : NfaPin.Files) (rs : Resources) (t : Time) (cfg : NativeConfig)
    (pattern subject : String) (tree : Parsed) (g : Nfa) (r : RustNfaMatch.Report)
    (out : Timed.Output Seen.Table) (o : MatchRelA4.Observation) : Prop where
  parsed : Parse.run cfg pattern = .ok tree
  grammar : Parse.Accepted cfg pattern tree
  built : Build.run rs tree = some g
  writes : Build.Evidence rs pattern tree g
  layout : Platform rs (invocation rs t.worker cfg g subject) 32
  language : (interpret g layout.wf).toMathlib.accepts =
    RegexSourceLanguage.PatternLanguage cfg.policy pattern.toList
  worker : NfaEvidence files binary (Edges.packed false) collisions
    (invocation rs t.worker cfg g subject) 32 r out o
  base : runBase pinnedBase (invocationRuntime cfg.settings .automata .forward)
    (Report.baseArgs cfg t.measured g out.live.report) =
    some (Report.baseRow cfg t.measured g out.live.report)
  checked : (Report.draft cfg t.measured g subject out.live.report).bind
    (Report.traced methods t.measured g rs.stateSlots subject) =
    some (Report.expectedEvents (invocation rs t.worker cfg g subject) t.measured o r.stop,
      resultRecord cfg t.measured g t.worker subject r, .ok ())
  ordered : (instants t r.polls r.stop).Pairwise (· ≤ ·)
  phases : (resultRecord cfg t.measured g t.worker subject r).phases =
    ⟨t.measured.parsingMs,t.measured.buildMs,MatchSource.clock t.worker r.polls,0,
      MatchJSON.validationCost t.measured r.stop⟩
  counters : (resultRecord cfg t.measured g t.worker subject r).counters =
    ⟨g.states.length, 1 + (out.trace.filterMap Timed.Action.installed).length,
      (out.trace.filterMap Timed.Action.stepped).length⟩
  width : (resultRecord cfg t.measured g t.worker subject r).total < 2^128
  ideal : ∃ profile, Ideal rs cfg pattern subject tree g profile
  fit : Fit rs t cfg pattern subject ↔ NfaProfile.Fit (invocation rs t.worker cfg g subject)

def Completed (files : NfaPin.Files) (rs : Resources) (t : Time) (cfg : NativeConfig)
    (pattern subject : String) (wire : Wire) : Prop :=
  ∃ tree g r out o, Detail files rs t cfg pattern subject tree g r out o ∧
    let y := resultRecord cfg t.measured g t.worker subject r
    wire = some (.ok (.inl y), [.graph,.expression]) ∧
      Answer (Fit rs t cfg pattern subject) (Member cfg pattern subject) y

theorem worker_call {x : MatchRelC3Timed.Invocation} {r out o}
    (pin : NfaPin.load files = some p)
    (e : NfaEvidence files binary (Edges.packed false) collisions x 32 r out o) :
    Timed.run (Seen.calls collisions) methods x = .ok out := by
  have got := e.executed
  simp only [NfaPin.sourceWorker,NfaPin.link,pin,Option.map_some,Option.some.injEq] at got
  exact got

theorem completed (pin : NfaPin.load files = some p)
    (h : Domain rs t cfg pattern subject) (parsed : Parse.run cfg pattern = .ok tree) :
    run rs t.worker t.measured cfg pattern subject = api rs t.worker t.measured cfg pattern subject ∧
    Completed files rs t cfg pattern subject (run rs t.worker t.measured cfg pattern subject) := by
  have parse := (Parse.run_ok ..).mp parsed
  obtain ⟨graph,built,wf,layouts,language,writes⟩ :=
    from_expr_source_graph (cfg := cfg) h.machine parse (h.room tree parse)
  have platform := h.platform wf layouts
  have compiled := (Build.run_eq rs tree).symm.trans built
  obtain ⟨r,out,o,e,_⟩ := timed_nfa_concrete pin platform collisions false
  have width := Time.width h.time
  have worker := worker_call pin e
  have finish := source_report_validation pin cfg t.measured width e
  have raw := run_success (samples := t.worker) (subject := subject) (timing := t.measured) parsed built worker finish
  have total := Report.total_fits cfg t.measured width e
  have backend := (MatchPolledLoop.backend_eq graph rs.stateSlots cfg.cap.toNat cfg.deadline.toNat
    (MatchSource.clock t.worker) subject).trans e.model
  have old := MatchRelG3RawNfa.api_on_compiled_route t.worker t.measured cfg pattern subject
    parse compiled wf h.scalarWidth backend
  have bound : (resultRecord cfg t.measured graph t.worker subject r).total < 2^128 := total
  rw [ite_eq_left bound] at old
  obtain ⟨ideal,fit,answer⟩ := ideal_answer (t := t) (subject := subject) parse compiled wf
    language e.model e.exactStop
  refine ⟨raw.trans old.symm,tree,graph,r,out,o,?_,raw,answer⟩
  have base := Report.base_executes cfg t.measured width e
  have trace := Report.source_trace pin cfg t.measured width e
  have phases := (Report.timing_fields cfg t.measured (invocation rs t.worker cfg graph subject) r).1
  have counters := Report.trace_counters cfg t.measured e
  simp only [invocation] at base trace phases counters
  exact ⟨parsed,Parse.on_success _ _ _ parsed,built,writes,platform,language,e,
    base,trace,read_order t h.time r.polls r.stop,phases,counters,bound,ideal,fit⟩

structure Result (files : NfaPin.Files) (rs : Resources) (t : Time) (cfg : NativeConfig)
    (pattern subject : String) (wire : Wire) : Prop where
  agrees : wire = api rs t.worker t.measured cfg pattern subject
  returned : ∃ v, wire = some v
  classified : (∃ reads, Early cfg t pattern subject wire reads) ∨
    Completed files rs t cfg pattern subject wire

theorem classify (pin : NfaPin.load files = some p) (h : Domain rs t cfg pattern subject) :
    Result files rs t cfg pattern subject (run rs t.worker t.measured cfg pattern subject) := by
  cases seen : Parse.run cfg pattern with
  | error e =>
    have casesEarly := early_cases (rs := rs) seen h.time
    refine ⟨run_early seen, ?_, Or.inl casesEarly⟩
    obtain ⟨events,outcome⟩ := casesEarly
    generalize run rs t.worker t.measured cfg pattern subject = wire at *
    cases outcome <;> exact ⟨_, rfl⟩
  | ok tree =>
    obtain ⟨eq,success⟩ := completed pin h seen
    refine ⟨eq, ?_, Or.inr success⟩
    obtain ⟨_,_,_,_,_,_,eq',_⟩ := success
    exact ⟨_,eq'⟩

theorem Result.admitted {wire : Wire} (h : Result files rs t cfg pattern subject wire) :
    RegexSourceLanguage.TextAdmission cfg.policy pattern.toList ↔
      Completed files rs t cfg pattern subject wire := by
  constructor
  · intro grammar
    rcases h.classified with ⟨_,early⟩ | done
    · cases early with
      | invalid _ _ e | unsupported _ _ e => exact (e.grammar grammar).elim
    · exact done
  · rintro ⟨_,_,_,_,_,info,_⟩
    exact info.grammar.grammar

theorem Result.verdict {wire : Wire} (h : Result files rs t cfg pattern subject wire)
    (grammar : RegexSourceLanguage.TextAdmission cfg.policy pattern.toList) :
    ∃ y, wire = some (.ok (.inl y), [.graph,.expression]) ∧
      Answer (Fit rs t cfg pattern subject) (Member cfg pattern subject) y := by
  obtain ⟨_,_,_,_,_,_,eq,answer⟩ := h.admitted.mp grammar
  exact ⟨_,eq,answer⟩

end RegexRel.SourceMatch.Public
