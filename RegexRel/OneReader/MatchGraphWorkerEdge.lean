import RegexRel.OneReader.MatchBudgetEdges

/-! Actual Match caller bb22 consumes the real returned Some(Config),
reads its live graph and subject, checks the pinned dynamic backend, and
uses the checked compiled-Nfa-method worker. The journal has the same
wire format as WorkerDefault; this adapter does not claim full worker MIR
execution or revalidation of the downstream report. -/
namespace RegexRel.OneReader.MatchSizeBuilderCalls
open ParserOuter TimedWorker
open MatchRelG3RawNfa (NativeConfig)
open MatchSource (Samples)
open SourceMatch
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
@[local simp] private theorem setSame (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
@[local simp] private theorem setOther (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) :
    s.set k v j = s j := by simp [Store.set,ne]

def graphWorkerReceiver : Val := .dynRef "analysis::RelationBackend" 71 []
def graphWorkerBackend : Val := .node "AutomataBackend" []
def graphWorkerJournal (o : Output) : Val := .node "Timed" [.nat o.reads,.node "Trace" o.trace]

/-- Decode the live narrowed config independently of the original typed
config, accepting only the old native and reporting layouts with word-width
fields. In particular neither cap nor deadline comes from an outside model. -/
def workerSettings (config : Val) : Option MatchJSON.Settings := do
  let settings ← ParserGroup.settingsOfParserConfig config
  guard (decide (settings.cap < 2^64 ∧ settings.timeout < 2^64 ∧ settings.repeatBound < 2^64))
  return settings

theorem workerSettings_exact (cfg : NativeConfig) (form : ConfigForm) :
    workerSettings (form.packet cfg) = some cfg.settings := by
  have widths : cfg.settings.cap < 18446744073709551616 ∧ cfg.settings.timeout < 18446744073709551616 ∧ cfg.settings.repeatBound < 18446744073709551616 :=
    ⟨cfg.cap.toNat_lt,cfg.deadline.toNat_lt,cfg.repeatLimit.toNat_lt⟩
  cases form <;> simp [workerSettings,ConfigForm.packet,ParserGroup.settingsOf_public,ParserGroup.settingsOf_full,guard,widths]

def graphWorkerService (img : Array String) (samples : Samples) (graph subject config : Val) : Option Output := do
  let .str input := subject | none
  let settings ← workerSettings config
  executeTightBuilderGraph img graph settings.cap settings.timeout input samples

theorem graphWorkerService_exact (img : Array String) (samples : Samples) (graph : Val)
    (subject : String) (cfg : NativeConfig) (form : ConfigForm) :
    graphWorkerService img samples graph (.str subject) (form.packet cfg) =
      executeTightBuilderGraph img graph cfg.cap.toNat cfg.deadline.toNat subject samples := by
  simp only [graphWorkerService,workerSettings_exact,bind,Option.bind_some]
  rfl

/-- Only the precise receiver/ref6/ref37/subject/ref48 signature can enter
worker execution. The graph and narrowed config are fetched from the live
caller frame. The result and complete worker journal are both preserved. -/
def installGraphWorker (w : World) (img : Array String) (samples : Samples) : World :=
  {w with call := fun name args s =>
    if name == "<dyn RelationBackend as RelationBackend>::match_input" then
      match args with
      | [receiver,.ref 6 [],.ref 37 [],subject,.ref 48 []] => do
        guard (ValueEquality.same receiver graphWorkerReceiver && ValueEquality.same (s 71) graphWorkerBackend)
        let out ← graphWorkerService img samples (s 37) subject (s 48)
        return (BaseReport.outcomeValue out.report,s.set 94 (graphWorkerJournal out))
      | _ => none
    else w.call name args s}

def graphWorkerFrame (s : Store) (funded : Val) : Store :=
  (((s.set 48 funded).set 52 (.ref 6 [])).set 53 (.ref 37 [])).set 54 (.ref 48 [])
def graphWorkerAfter (s : Store) (funded : Val) (out : Output) : Store :=
  ((graphWorkerFrame s funded).set 94 (graphWorkerJournal out)).set 51 (BaseReport.outcomeValue out.report)

/-- Actual caller bb22, including the moved Some payload and three live
references. Its result depends on the checked packet worker execution;
no successful model outcome is supplied to the interpreter. -/
theorem graphWorker_edge {w : World} {img : Array String} {s : Store}
    (samples : Samples) (funded : Val) (answer : s 49 = MatchRoute.packRemaining (some funded))
    (receiver : s 4 = graphWorkerReceiver) (owner : s 71 = graphWorkerBackend) :
    advance (installGraphWorker w img samples) MatchRoute.coreCode[22] s =
      (graphWorkerService img samples (s 37) (s 2) funded).map (fun out => (24,graphWorkerAfter s funded out)) := by
  simp [advance,MatchRoute.coreCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    installGraphWorker,answer,MatchRoute.packRemaining,receiver,owner,graphWorkerFrame,graphWorkerAfter,
    guard,ValueEquality.same_iff]
  cases graphWorkerService img samples (s 37) (s 2) funded <;> rfl

theorem graphWorker_edge_exact {w : World} {img : Array String} {s : Store}
    (samples : Samples) (cfg : NativeConfig) (form : ConfigForm) (subject : String)
    (answer : s 49 = MatchRoute.packRemaining (some (form.packet cfg)))
    (receiver : s 4 = graphWorkerReceiver) (owner : s 71 = graphWorkerBackend) (input : s 2 = .str subject) :
    advance (installGraphWorker w img samples) MatchRoute.coreCode[22] s =
      (executeTightBuilderGraph img (s 37) cfg.cap.toNat cfg.deadline.toNat subject samples).map
        (fun out => (24,graphWorkerAfter s (form.packet cfg) out)) := by
  rw [graphWorker_edge samples (form.packet cfg) answer receiver owner,input,graphWorkerService_exact]

theorem graphWorker_keeps_config (s : Store) (funded : Val) (out : Output) :
    graphWorkerAfter s funded out 70 = s 70 ∧ graphWorkerAfter s funded out 37 = s 37 ∧
    graphWorkerAfter s funded out 48 = funded ∧ graphWorkerAfter s funded out 94 = graphWorkerJournal out ∧
    graphWorkerAfter s funded out 51 = BaseReport.outcomeValue out.report := by
  simp [graphWorkerAfter,graphWorkerFrame]

end RegexRel.OneReader.MatchSizeBuilderCalls
