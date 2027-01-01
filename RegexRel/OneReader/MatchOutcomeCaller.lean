import RegexRel.OneReader.MatchOutcomePacket
import RegexRel.OneReader.MatchOutcome
import RegexRel.OneReader.ReportDropJournal

/-! The exact Match caller edge bb24 → bb25. It consumes the actual raw
builder graph, worker outcome, original configuration and accumulated times.
Only the pinned dynamic receiver is admitted. The report's own drops are
retained separately from the caller's worker journal. -/
namespace RegexRel.OneReader.MatchOutcomeCaller
open MatchSizeBuilderCalls MatchOutcomePacket ReportDropJournal
open MatchRelA4BaseReport (Runtime Value)
open RustNfaArena (Nfa NfaWF)
open MatchJSON (Settings)
open MatchReport (RawResult)
open MatchRelG3RawNfa (NativeConfig)
open ParserOuter (ConfigForm)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
@[local simp] private theorem ss (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
@[local simp] private theorem so (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) :
    s.set k v j = s j := by simp [Store.set,ne]

def readPacket (graph subject outcome config parse build : Val) : Option MatchOutcome.Request := do
  let .str input := subject | none
  let .nat p := parse | none
  let .nat b := build | none
  let g ← readGraph graph
  let raw ← readResult outcome
  let cfg ← workerSettings config
  guard (decide (p < 2 ^ 128 ∧ b < 2 ^ 128 ∧ raw.analysis < 2 ^ 128 ∧ raw.extraction < 2 ^ 128))
  return ⟨g,input,raw,cfg,p,b⟩

theorem readPacket_exact (g : Nfa) (subject : String) (raw : RawResult) (cfg : NativeConfig)
    (form : ConfigForm) (p b : Nat) (wf : NfaWF (TimedWorker.graphReserve g) g)
    (widths : p < 2^128 ∧ b < 2^128 ∧ raw.analysis < 2^128 ∧ raw.extraction < 2^128) :
    readPacket (BuilderEntry.encodeNfa g) (.str subject) (BaseReport.outcomeValue raw)
      (form.packet cfg) (.nat p) (.nat b) = some ⟨g,subject,raw,cfg.settings,p,b⟩ := by
  change p < 340282366920938463463374607431768211456 ∧ b < 340282366920938463463374607431768211456 ∧ raw.analysis < 340282366920938463463374607431768211456 ∧ raw.extraction < 340282366920938463463374607431768211456 at widths
  simp [readPacket,readGraph_exact g wf,workerSettings_exact cfg form,guard,widths]

/-- The same checked capture executes with the report-local journal. The
provided world determines the nested services, not any supplied result. -/
def invokeWorld (img : Array String) (w : World) (q : MatchOutcome.Request) (scratch : Store) :
    Option (Val × Journal) := do
  guard (MatchOutcome.admitted img)
  let code ← compile MatchOutcome.body.capture.text
  let promoted ← MatchOutcome.promotedVerdict img
  let (final,journal) ← runLogged w code code.length 0 (MatchOutcome.entered q scratch promoted)
  return (final 0,journal)

/-- In any world, the journal is conservative with respect to the original
interpreter; it cannot create a successful report or change the result. -/
theorem invokeWorld_value (img : Array String) (w : World) (q : MatchOutcome.Request)
    (scratch : Store) : (invokeWorld img w q scratch).map Prod.fst =
      if MatchOutcome.admitted img then
        (compile MatchOutcome.body.capture.text).bind fun code =>
          (MatchOutcome.promotedVerdict img).bind fun promoted =>
            (run w code code.length 0 (MatchOutcome.entered q scratch promoted)).map (· 0)
      else none := by
  by_cases gate : MatchOutcome.admitted img = true
  · simp only [invokeWorld,gate,guard,if_true,bind,Option.bind_some]
    cases hc : compile MatchOutcome.body.capture.text with
    | none => rfl
    | some code =>
      cases hp : MatchOutcome.promotedVerdict img with
      | none => rfl
      | some promoted =>
        have projection := run_value w code code.length 0 (MatchOutcome.entered q scratch promoted)
        simp only [pure,Option.bind_some]
        rw [← projection]
        cases runLogged w code code.length 0 (MatchOutcome.entered q scratch promoted) <;> rfl
  · simp [invokeWorld,gate,guard]

def invoke (img : Array String) (r : Runtime) (enc : Value → Val)
    (q : MatchOutcome.Request) : Option (Val × Journal) :=
  invokeWorld img (MatchOutcome.world img r enc) q BaseReport.scratch

theorem invoke_value (img : Array String) (r : Runtime) (enc : Value → Val)
    (q : MatchOutcome.Request) :
    (invoke img r enc q).map Prod.fst = MatchOutcome.invoke img r enc q BaseReport.scratch :=
  invokeWorld_value _ _ _ _

def resultService (img : Array String) (w : World) (graph subject outcome config parse build : Val) :
    Option (Val × Journal) := do
  let q ← readPacket graph subject outcome config parse build
  invokeWorld img w q BaseReport.scratch

def installOutcome (w : World) (img : Array String) (nested : World) : World :=
  {w with call := fun name args s =>
    if name == "report_from_match_outcome" then
      match args with
      | [.ref 37 [],subject,outcome,.ref 70 [],parse,build,receiver] => do
        guard (ValueEquality.same receiver graphWorkerReceiver && ValueEquality.same (s 71) graphWorkerBackend)
        let (report,journal) ← resultService img nested (s 37) subject outcome (s 70) parse build
        return (report,s.set 74 (asValue journal))
      | _ => none
    else w.call name args s}

def outcomeFrame (s : Store) : Store := s.set 56 (.ref 37 [])
def outcomeAfter (s : Store) (out : Val × Journal) : Store :=
  ((outcomeFrame s).set 74 (asValue out.2)).set 55 out.1

/-- Actual bb24 assignment of the graph reference and the report call,
with its native configuration at 70 (not narrowed 48). -/
theorem outcome_edge {w nested : World} {img : Array String} {s : Store}
    (config : s 3 = .ref 70 []) (receiver : s 4 = graphWorkerReceiver)
    (owner : s 71 = graphWorkerBackend) :
    advance (installOutcome w img nested) MatchRoute.coreCode[24] s =
      (resultService img nested (s 37) (s 2) (s 51) (s 70) (s 22) (s 39)).map
        (fun out => (25,outcomeAfter s out)) := by
  simp [advance,MatchRoute.coreCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    installOutcome,config,receiver,owner,outcomeFrame,outcomeAfter,guard,ValueEquality.same_iff]
  cases resultService img nested (s 37) (s 2) (s 51) (s 70) (s 22) (s 39) <;> rfl

theorem outcome_keeps (s : Store) (out : Val × Journal) :
    outcomeAfter s out 37 = s 37 ∧ outcomeAfter s out 70 = s 70 ∧
    outcomeAfter s out 51 = s 51 ∧ outcomeAfter s out 94 = s 94 ∧
    outcomeAfter s out 74 = asValue out.2 ∧ outcomeAfter s out 55 = out.1 := by
  simp [outcomeAfter,outcomeFrame]

theorem old_model {img : Array String} (gate : MatchOutcome.admitted img = true)
    (r : Runtime) (enc : Value → Val) (q : MatchOutcome.Request) (widths : BaseReport.WordInputs q.base) :
    (invoke img r enc q).map Prod.fst =
      (if q.parseElapsed + q.buildElapsed + q.outcome.analysis + q.outcome.extraction < 2 ^ 128 then
        some (MatchReport.fromOutcome
          ⟨q.config,q.graph.states.length,q.parseElapsed,q.buildElapsed⟩ q.subject q.outcome)
      else none).map (BaseReport.encodeRecord r enc .«match» none) := by
  rw [invoke_value,MatchOutcome.exactFromOutcome gate r enc q BaseReport.scratch widths]

end RegexRel.OneReader.MatchOutcomeCaller
