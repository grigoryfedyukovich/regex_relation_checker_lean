import RegexRel.OneReader.WorkerBuilderMIR
import RegexRel.OneReader.ReportHelpers

/-! The actual pinned two-block default method is a separate executable
hop from the public caller to the typed 50-block worker. The caller
moves the real funded config and lends the live graph, expression and
configuration; neither the worker's result nor its trace is supplied.
The default method does not inspect its expression argument. -/
namespace RegexRel.OneReader.BuilderDefault
open ReportHelpers (CheckedBody)

def body : CheckedBody where
  capture := ⟨6592,6600,
    "fn RelationBackend::match_input(_1: &Self, _2: &Expr, _3: &Nfa, _4: &str, _5: &Config) -> BackendResult {",
    [([], "_0 = nfa_match_input(copy _3, copy _4, copy _5) -> [return: bb1, unwind unreachable];"),
     ([], "return;")]⟩
  code := [⟨[], .call ⟨0,[]⟩ "nfa_match_input" [.at ⟨3,[]⟩,.at ⟨4,[]⟩,.at ⟨5,[]⟩] 1⟩,⟨[],.ret⟩]

abbrev Service := Val → Val → Val → Option (Val × Val)

def frame (receiver expr graph subject cfg : Val) : Store
  | 1 => receiver
  | 2 => expr
  | 3 => graph
  | 4 => subject
  | 5 => cfg
  | _ => .released

def world (service : Service) : World :=
  ⟨fun _ => 0, fun _ => none, fun name args s => match name,args with
    | "nfa_match_input",[g,subject,cfg] => (service g subject cfg).map fun (v,events) => (v,s.set 94 events)
    | _,_ => none⟩

def forward (img : Array String) (service : Service) (receiver expr graph subject cfg : Val) : Option (Val × Val) := do
  guard (body.check img)
  let lowered ← compile body.capture.text
  let out ← run (world service) lowered lowered.length 0 (frame receiver expr graph subject cfg)
  return (out 0,out 94)

theorem forward_exact {img : Array String} (ok : body.check img = true)
    (service : Service) (receiver expr graph subject cfg : Val) :
    forward img service receiver expr graph subject cfg = service graph subject cfg := by
  simp only [forward, guard, ok, ite_true, body.compiled ok]
  cases h : service graph subject cfg <;>
    simp [body, run, assignAll, End.next, world, frame, Arg.eval, load, locate,
      sub, store, put, Store.set, h]

theorem forward_refused {img : Array String} (bad : body.check img = false)
    (service : Service) (receiver expr graph subject cfg : Val) :
    forward img service receiver expr graph subject cfg = none := by
  simp [forward,guard,bad]

end RegexRel.OneReader.BuilderDefault

namespace RegexRel.OneReader.MatchSizeBuilderCalls
open TimedWorker BuilderDefault ParserOuter
open MatchRelG3RawNfa (NativeConfig)
open MatchSource (Samples clock)
open RustPublicParsedMatch (sourceWord)
open RustNfaArena (Nfa Resources)
open SourceMatch
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
@[local simp] private theorem setSame (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
@[local simp] private theorem setOther (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) :
    s.set k v j = s j := by simp [Store.set,ne]

/-- Exact value-level wire format of the old checked observation. -/
def packMIR (r : Val × Nat × List Val) : Val × Val :=
  (r.1, .node "Timed" [.nat r.2.1,.node "Trace" r.2.2])

theorem packMIR_expected (o : Output) :
    packMIR (expected o) = (BaseReport.outcomeValue o.report,graphWorkerJournal o) := rfl

/-- Fetch all config fields from the very same moved Config passed by the
public caller. No worker option or typed config is supplied to this service. -/
def graphWorkerMIRService (img : Array String) (samples : Samples) (graph subject config : Val) : Option (Val × Val) := do
  let .str input := subject | none
  let settings ← workerSettings config
  let result ← invokeTightBuilderGraph img graph settings.cap settings.timeout input samples
    (BaseReport.alphabetValue settings.ascii) (.nat settings.repeatBound) (.bool settings.dotNewline)
  return packMIR result

theorem graphWorkerMIRService_exact {img : Array String} (ok : TimedWorker.check img = true)
    (samples : Samples) (graph subject config : Val) :
    graphWorkerMIRService img samples graph subject config =
      (graphWorkerService img samples graph subject config).map (fun out => (BaseReport.outcomeValue out.report,graphWorkerJournal out)) := by
  cases subject <;> simp only [graphWorkerMIRService,graphWorkerService]
  case str input =>
    cases h : workerSettings config with
    | none => simp [h]
    | some settings =>
      simp only [h,bind,Option.bind_some,invokeTightBuilderGraph_exact ok]
      cases executeTightBuilderGraph img graph settings.cap settings.timeout input samples <;> simp [packMIR_expected]
  all_goals rfl

theorem graphWorkerMIRService_bad_capture {img : Array String} (bad : TimedWorker.check img = false)
    (samples : Samples) (graph subject config : Val) : graphWorkerMIRService img samples graph subject config = none := by
  cases subject <;> simp only [graphWorkerMIRService]
  case str input =>
    cases h : workerSettings config <;> simp [h,invokeTightBuilderGraph_bad_capture bad]

/-- Actual bb22 dynamic dispatch delegates to the executable two-block
method. Inside that method the service runs the checked typed MIR of
the worker, not the 14ix high-level worker evaluator. -/
def installGraphWorkerMIR (w : World) (img : Array String) (samples : Samples) : World :=
  {w with call := fun name args s =>
    if name == "<dyn RelationBackend as RelationBackend>::match_input" then
      match args with
      | [receiver,.ref 6 [],.ref 37 [],subject,.ref 48 []] => do
        guard (ValueEquality.same receiver graphWorkerReceiver && ValueEquality.same (s 71) graphWorkerBackend)
        let (result,journal) ← BuilderDefault.forward img (graphWorkerMIRService img samples) receiver (s 6) (s 37) subject (s 48)
        return (result,s.set 94 journal)
      | _ => none
    else w.call name args s}

/-- Replacing the old worker service by the executable default and full
MIR does not change the installed world under the two capture gates,
including refusal of malformed arguments and forwarding of unrelated calls. -/
theorem installGraphWorkerMIR_exact {img : Array String}
    (hop : BuilderDefault.body.check img = true) (worker : TimedWorker.check img = true)
    (w : World) (samples : Samples) :
    installGraphWorkerMIR w img samples = installGraphWorker w img samples := by
  unfold installGraphWorkerMIR installGraphWorker
  congr 1
  funext name args s
  split
  · split
    · rename_i _ receiver subject
      change (do
        guard (ValueEquality.same receiver graphWorkerReceiver && ValueEquality.same (s 71) graphWorkerBackend)
        let (result,journal) ← BuilderDefault.forward img (graphWorkerMIRService img samples) receiver (s 6) (s 37) subject (s 48)
        return (result,s.set 94 journal)) = (do
        guard (ValueEquality.same receiver graphWorkerReceiver && ValueEquality.same (s 71) graphWorkerBackend)
        let out ← graphWorkerService img samples (s 37) subject (s 48)
        return (BaseReport.outcomeValue out.report,s.set 94 (graphWorkerJournal out)) : Option (Val × Store))
      rw [BuilderDefault.forward_exact hop,graphWorkerMIRService_exact worker]
      cases graphWorkerService img samples (s 37) subject (s 48) <;> rfl
    · split
      · rename_i recv subj impossible
        exact False.elim (impossible recv subj rfl)
      · rfl
  · rfl

def graphWorkerMIRAfter (s : Store) (funded : Val) (r : Val × Val) : Store :=
  ((graphWorkerFrame s funded).set 94 r.2).set 51 r.1

theorem graphWorkerMIR_edge {w : World} {img : Array String} {s : Store}
    (samples : Samples) (funded : Val) (answer : s 49 = MatchRoute.packRemaining (some funded))
    (receiver : s 4 = graphWorkerReceiver) (owner : s 71 = graphWorkerBackend) :
    advance (installGraphWorkerMIR w img samples) MatchRoute.coreCode[22] s =
      (BuilderDefault.forward img (graphWorkerMIRService img samples) graphWorkerReceiver (s 6) (s 37) (s 2) funded).map
        (fun r => (24,graphWorkerMIRAfter s funded r)) := by
  simp [advance,MatchRoute.coreCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    installGraphWorkerMIR,answer,MatchRoute.packRemaining,receiver,owner,graphWorkerFrame,graphWorkerMIRAfter,
    guard,ValueEquality.same_iff]
  cases BuilderDefault.forward img (graphWorkerMIRService img samples) graphWorkerReceiver (s 6) (s 37) (s 2) funded with
  | none => rfl
  | some r => cases r; rfl

/-- Store equality, not merely an agreement of the projected result: all
caller locals and the full worker journal agree with the previously
verified 14ix edge, once both additional full-body gates hold. -/
theorem graphWorkerMIR_edge_exact {w : World} {img : Array String} {s : Store}
    (hop : BuilderDefault.body.check img = true) (worker : TimedWorker.check img = true)
    (samples : Samples) (funded : Val) (answer : s 49 = MatchRoute.packRemaining (some funded))
    (receiver : s 4 = graphWorkerReceiver) (owner : s 71 = graphWorkerBackend) :
    advance (installGraphWorkerMIR w img samples) MatchRoute.coreCode[22] s =
      advance (installGraphWorker w img samples) MatchRoute.coreCode[22] s := by
  rw [graphWorkerMIR_edge samples funded answer receiver owner,BuilderDefault.forward_exact hop,
    graphWorkerMIRService_exact worker,graphWorker_edge samples funded answer receiver owner]
  cases graphWorkerService img samples (s 37) (s 2) funded <;> rfl

/-- The actual caller, default body, and full typed worker produce the
independent worker result and audit from the same checked builder packet.
No presumed report, elapsed cursor, typed graph substitution, or callback
result enters the theorem. The resource gate is a value-domain check;
actual allocation success is not proved by this statement. -/
theorem graphWorkerMIR_edge_audited {w : World} {img : Array String} {s : Store} {g : Nfa}
    (hop : BuilderDefault.body.check img = true) (body : TimedWorker.check img = true)
    (methods : TimedWorker.checkNfa img = true)
    (samples : Samples) (cfg : NativeConfig) (form : ConfigForm) (subject : String)
    (answer : s 49 = MatchRoute.packRemaining (some (form.packet cfg)))
    (receiver : s 4 = graphWorkerReceiver) (owner : s 71 = graphWorkerBackend)
    (input : s 2 = .str subject)
    (accepted : checkedBuilderGraph (graphReserve g) g.states.length (s 37) = some g)
    (width : (sourceWord subject).length < 2^64) :
    ∃ logical out,
      s 37 = BuilderEntry.encodeNfa g ∧
      RustNfaMatch.run g g.states.length cfg.cap.toNat cfg.deadline.toNat (clock samples) (sourceWord subject) = some logical ∧
      advance (installGraphWorkerMIR w img samples) MatchRoute.coreCode[22] s =
        some (24,graphWorkerAfter s (form.packet cfg) out) ∧
      Audit (ofInvocation (builderInvocation g g.states.length cfg.cap.toNat cfg.deadline.toNat subject samples)) out ∧
      out.report = MatchRelG3RawNfa.observedRaw samples subject logical ∧ out.reads = logical.polls+1 := by
  have decoded := (checkedBuilderGraph_sound _ _ _ _ accepted).2.2.2
  obtain ⟨logical,out,packet,ran,actual,audit,fields,count⟩ :=
    invokeBuilderGraph_audited methods body (graphReserve g) g.states.length (s 37) g accepted
      cfg.cap.toNat cfg.deadline.toNat subject samples (BaseReport.alphabetValue cfg.settings.ascii)
      (.nat cfg.repeatLimit.toNat) (.bool cfg.settings.dotNewline) width
  refine ⟨logical,out,packet,ran,?_,audit,fields,count⟩
  rw [graphWorkerMIR_edge samples (form.packet cfg) answer receiver owner,BuilderDefault.forward_exact hop,input]
  unfold graphWorkerMIRService invokeTightBuilderGraph
  simp only [workerSettings_exact,bind,Option.bind_some,decoded]
  change ((_ : Option (Val × Nat × List Val)).bind fun r => some (packMIR r)).map _ = _
  change invokeBuilderGraph img (graphReserve g) g.states.length (s 37) cfg.settings.cap cfg.settings.timeout
    subject samples (BaseReport.alphabetValue cfg.settings.ascii) (.nat cfg.settings.repeatBound)
    (.bool cfg.settings.dotNewline) = some (expected out) at actual
  rw [actual]
  rfl

theorem graphWorkerMIR_bad_default {w : World} {img : Array String} {s : Store}
    (bad : BuilderDefault.body.check img = false) (samples : Samples) (funded : Val)
    (answer : s 49 = MatchRoute.packRemaining (some funded))
    (receiver : s 4 = graphWorkerReceiver) (owner : s 71 = graphWorkerBackend) :
    advance (installGraphWorkerMIR w img samples) MatchRoute.coreCode[22] s = none := by
  rw [graphWorkerMIR_edge samples funded answer receiver owner,BuilderDefault.forward_refused bad]
  rfl

theorem graphWorkerMIR_bad_worker {w : World} {img : Array String} {s : Store}
    (hop : BuilderDefault.body.check img = true) (bad : TimedWorker.check img = false) (samples : Samples) (funded : Val)
    (answer : s 49 = MatchRoute.packRemaining (some funded))
    (receiver : s 4 = graphWorkerReceiver) (owner : s 71 = graphWorkerBackend) :
    advance (installGraphWorkerMIR w img samples) MatchRoute.coreCode[22] s = none := by
  rw [graphWorkerMIR_edge samples funded answer receiver owner,BuilderDefault.forward_exact hop,
    graphWorkerMIRService_bad_capture bad]
  rfl

end RegexRel.OneReader.MatchSizeBuilderCalls
