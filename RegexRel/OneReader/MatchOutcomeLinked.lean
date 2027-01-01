import RegexRel.OneReader.MatchOutcomeCaller
import RegexRel.OneReader.MatchOutcomeNested

/-! Success of the actual checked nested report service follows from the
same existing model as the older typed report constructor. The capture
executes its checked BaseReport and the latter's checked assumptions call.
No report value or successful invocation is a premise. -/
namespace RegexRel.OneReader.MatchOutcomeCaller
open MatchOutcomeNested
open MatchSizeBuilderCalls ReportDropJournal
open MatchRelA4BaseReport (Runtime Value)
open RustNfaArena (Nfa NfaWF)
open MatchReport (RawResult)
open MatchRelG3RawNfa (NativeConfig)
open ParserOuter (ConfigForm)
set_option maxRecDepth 16000
set_option maxHeartbeats 500000
set_option profiler true
set_option linter.unusedSimpArgs false

theorem native_fit (cfg : NativeConfig) : ReportAssumptions.WordFit cfg.settings :=
  ⟨cfg.cap.toNat_lt,cfg.deadline.toNat_lt,cfg.repeatLimit.toNat_lt⟩

/-- The nested runtime executes the actual original BaseReport call, whose
first-party assumptions call is also replaced by its checked capture. -/
theorem nested_value {img : Array String} (gate : MatchOutcome.admitted img = true)
    (assumptions : ReportAssumptions.gate img = true) (r : Runtime) (enc : Value → Val)
    (q : MatchOutcome.Request) (fit : ReportAssumptions.WordFit q.config)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc q.config) :
    (invokeWorld img (nestedWorld img r enc) q BaseReport.scratch).map Prod.fst =
      MatchOutcome.invoke img r enc q BaseReport.scratch := by
  obtain ⟨bodyOk,baseOk,_,_,_⟩ := MatchOutcome.admitted_parts gate
  have same (promoted : Val) :
      run (nestedWorld img r enc) MatchOutcome.body.code MatchOutcome.body.code.length 0
        (MatchOutcome.entered q BaseReport.scratch promoted) =
      run (MatchOutcome.world img r enc) MatchOutcome.body.code MatchOutcome.body.code.length 0
        (MatchOutcome.entered q BaseReport.scratch promoted) :=
    MatchOutcomeNested.run_same (img := img) (r := r) (enc := enc) (cfg := q.config)
      (g := MatchOutcome.body.code) (s := MatchOutcome.entered q BaseReport.scratch promoted)
      baseOk assumptions fit runtime codes (entered_kept q BaseReport.scratch promoted)
      MatchOutcome.body.code.length 0
  rw [invokeWorld_value]
  simp only [MatchOutcome.invoke,gate,ite_true,MatchOutcome.body.compiled bodyOk,Option.bind_some,same]

theorem nested_model {img : Array String} (gate : MatchOutcome.admitted img = true)
    (assumptions : ReportAssumptions.gate img = true) (r : Runtime) (enc : Value → Val)
    (q : MatchOutcome.Request) (fit : ReportAssumptions.WordFit q.config)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc q.config)
    (widths : BaseReport.WordInputs q.base) :
    (invokeWorld img (nestedWorld img r enc) q BaseReport.scratch).map Prod.fst =
      (if q.parseElapsed + q.buildElapsed + q.outcome.analysis + q.outcome.extraction < 2 ^ 128 then
        some (MatchReport.fromOutcome
          ⟨q.config,q.graph.states.length,q.parseElapsed,q.buildElapsed⟩ q.subject q.outcome)
      else none).map (BaseReport.encodeRecord r enc .«match» none) := by
  rw [nested_value gate assumptions r enc q fit runtime,
    MatchOutcome.exactFromOutcome gate r enc q BaseReport.scratch widths]

/-- This is derived success, not a callback or a premise giving the
successful report. The actual local journal accompanies the result. -/
theorem resultService_exact_exists {img : Array String} (gate : MatchOutcome.admitted img = true)
    (assumptions : ReportAssumptions.gate img = true) (r : Runtime) (enc : Value → Val)
    (g : Nfa) (subject : String) (raw : RawResult) (cfg : NativeConfig) (form : ConfigForm)
    (p b : Nat) (wf : NfaWF (TimedWorker.graphReserve g) g)
    (total : p + b + raw.analysis + raw.extraction < 2 ^ 128)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings) :
    ∃ out : Val × Journal,
      resultService img (nestedWorld img r enc) (BuilderEntry.encodeNfa g) (.str subject)
        (BaseReport.outcomeValue raw) (form.packet cfg) (.nat p) (.nat b) = some out ∧
      out.1 = BaseReport.encodeRecord r enc .«match» none
        (MatchReport.fromOutcome ⟨cfg.settings,g.states.length,p,b⟩ subject raw) := by
  let q : MatchOutcome.Request := ⟨g,subject,raw,cfg.settings,p,b⟩
  have widths : p < 2^128 ∧ b < 2^128 ∧ raw.analysis < 2^128 ∧ raw.extraction < 2^128 := by omega
  have read := readPacket_exact g subject raw cfg form p b wf widths
  have qwidths : BaseReport.WordInputs q.base := widths
  have result := nested_model gate assumptions r enc q (native_fit cfg) runtime qwidths
  change (invokeWorld img (nestedWorld img r enc) q BaseReport.scratch).map Prod.fst =
    (if p + b + raw.analysis + raw.extraction < 2 ^ 128 then
      some (MatchReport.fromOutcome ⟨cfg.settings,g.states.length,p,b⟩ subject raw)
      else none).map (BaseReport.encodeRecord r enc .«match» none) at result
  simp only [total,ite_true,Option.map_some] at result
  obtain ⟨out,run,report⟩ := Option.map_eq_some_iff.mp result
  refine ⟨out,?_,report⟩
  simp only [resultService,bind,read,Option.bind_some]
  exact run

/-- On success, the actual caller bb24→25 obtains its report by evaluating
the pinned capture on the data already present in the original caller;
the worker journal and original configuration are not overwritten. -/
theorem outcome_edge_exists {w : World} {img : Array String} {s : Store}
    (gate : MatchOutcome.admitted img = true) (assumptions : ReportAssumptions.gate img = true)
    (r : Runtime) (enc : Value → Val) (g : Nfa) (subject : String) (raw : RawResult)
    (cfg : NativeConfig) (form : ConfigForm) (p b : Nat)
    (wf : NfaWF (TimedWorker.graphReserve g) g)
    (total : p + b + raw.analysis + raw.extraction < 2 ^ 128)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (configRef : s 3 = .ref 70 []) (receiver : s 4 = graphWorkerReceiver)
    (owner : s 71 = graphWorkerBackend) (graph : s 37 = BuilderEntry.encodeNfa g)
    (input : s 2 = .str subject) (outcome : s 51 = BaseReport.outcomeValue raw)
    (config : s 70 = form.packet cfg) (parse : s 22 = .nat p) (build : s 39 = .nat b) :
    ∃ out : Val × Journal,
      advance (installOutcome w img (nestedWorld img r enc)) MatchRoute.coreCode[24] s =
        some (25,outcomeAfter s out) ∧
      out.1 = BaseReport.encodeRecord r enc .«match» none
        (MatchReport.fromOutcome ⟨cfg.settings,g.states.length,p,b⟩ subject raw) := by
  obtain ⟨out,run,report⟩ :=
    resultService_exact_exists gate assumptions r enc g subject raw cfg form p b wf total runtime
  refine ⟨out,?_,report⟩
  rw [outcome_edge configRef receiver owner,graph,input,outcome,config,parse,build,run]
  rfl

end RegexRel.OneReader.MatchOutcomeCaller
