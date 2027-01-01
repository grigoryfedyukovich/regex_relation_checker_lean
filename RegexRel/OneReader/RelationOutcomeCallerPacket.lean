import RegexRel.OneReader.RelationOutcomeModel
import RegexRel.OneReader.RelationFrontendWorld
import RegexRel.OneReader.ReportDropJournal

/-! Decode live caller arguments. The two graph values and backend result
are independently checked; only the pinned Automata receiver is admitted. -/
namespace RegexRel.OneReader.RelationOutcomeCaller
open RelationOutcome MatchOutcomePacket MatchSizeBuilderCalls
open RustNfaArena (Nfa NfaWF)
open RustSearchMachine (ProductQuery)
open MatchReport (RawResult)
open MatchRelA4BaseReport (Runtime Value)
open MatchRelG3RawNfa (NativeConfig)
open ParserOuter (ConfigForm)
open ReportDropJournal (Journal runLogged)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

def backendOwner : Nat := 995
def backendReceiver : Val := .dynRef "analysis::RelationBackend" backendOwner []
def backendValue : Val := .node "AutomataBackend" []

def readEmpty (graph outcome config parse build : Val) : Option Request := do
  let .nat p := parse | none
  let .nat b := build | none
  let g ← readGraph graph
  let raw ← readResult outcome
  let cfg ← workerSettings config
  guard (decide (p < 2^128 ∧ b < 2^128 ∧ raw.analysis < 2^128 ∧ raw.extraction < 2^128))
  return ⟨.single g,raw,cfg,p,b⟩

def readBinary (query left right outcome config parse build : Val) : Option Request := do
  let .nat p := parse | none
  let .nat b := build | none
  let kind ← RelationValidator.queryModel query
  let l ← readGraph left
  let r ← readGraph right
  let raw ← readResult outcome
  let cfg ← workerSettings config
  guard (decide (p < 2^128 ∧ b < 2^128 ∧ raw.analysis < 2^128 ∧ raw.extraction < 2^128))
  return ⟨.product kind l r,raw,cfg,p,b⟩

def Widths (raw : RawResult) (p b : Nat) : Prop :=
  p < 2^128 ∧ b < 2^128 ∧ raw.analysis < 2^128 ∧ raw.extraction < 2^128

theorem readEmpty_exact (g : Nfa) (raw : RawResult) (cfg : NativeConfig)
    (form : ConfigForm) (p b : Nat) (wf : NfaWF (TimedWorker.graphReserve g) g) (widths : Widths raw p b) :
    readEmpty (BuilderEntry.encodeNfa g) (BaseReport.outcomeValue raw) (form.packet cfg) (.nat p) (.nat b) =
      some ⟨.single g,raw,cfg.settings,p,b⟩ := by
  change p < 340282366920938463463374607431768211456 ∧ b < 340282366920938463463374607431768211456 ∧
    raw.analysis < 340282366920938463463374607431768211456 ∧ raw.extraction < 340282366920938463463374607431768211456 at widths
  simp [readEmpty,readGraph_exact g wf,workerSettings_exact cfg form,guard,widths]

theorem readBinary_exact (kind : ProductQuery) (l r : Nfa) (raw : RawResult) (cfg : NativeConfig)
    (form : ConfigForm) (p b : Nat) (lw : NfaWF (TimedWorker.graphReserve l) l)
    (rw : NfaWF (TimedWorker.graphReserve r) r) (widths : Widths raw p b) :
    readBinary (RelationValidator.queryValue kind) (BuilderEntry.encodeNfa l) (BuilderEntry.encodeNfa r)
      (BaseReport.outcomeValue raw) (form.packet cfg) (.nat p) (.nat b) =
      some ⟨.product kind l r,raw,cfg.settings,p,b⟩ := by
  change p < 340282366920938463463374607431768211456 ∧ b < 340282366920938463463374607431768211456 ∧
    raw.analysis < 340282366920938463463374607431768211456 ∧ raw.extraction < 340282366920938463463374607431768211456 at widths
  simp [readBinary,RelationValidator.queryModel_exact,readGraph_exact l lw,readGraph_exact r rw,workerSettings_exact cfg form,guard,widths]

/-- Exact same checked constructors, with invocation-local direct drop
journal. This journal does not claim transitive nested releases. -/
def invokeLogged (img : Array String) (r : Runtime) (enc : Value → Val) (q : Request) :
    Option (Val × Journal) := do
  guard (admitted img q.task)
  let code ← compile (selectedBody q.task).capture.text
  let (t,j) ← runLogged (world img r enc) code code.length 0 (frame q BaseReport.scratch)
  return (t 0,j)

theorem invokeLogged_value (img : Array String) (r : Runtime) (enc : Value → Val) (q : Request) :
    (invokeLogged img r enc q).map Prod.fst = invoke img r enc q := by
  by_cases gate : admitted img q.task = true
  · simp only [invokeLogged,invoke,gate,guard,ite_true,bind,Option.bind_some]
    cases h : compile (selectedBody q.task).capture.text
    · rfl
    · rename_i code
      have proj := ReportDropJournal.run_value (world img r enc) code code.length 0 (frame q BaseReport.scratch)
      simp only [pure,bind,Option.bind_some]
      rw [← proj]
      cases runLogged (world img r enc) code code.length 0 (frame q BaseReport.scratch) <;> rfl
  · simp [invokeLogged,invoke,gate,guard]

def emptyService (img : Array String) (r : Runtime) (enc : Value → Val)
    (graph outcome config parse build : Val) : Option (Val × Journal) := do
  invokeLogged img r enc (← readEmpty graph outcome config parse build)

def binaryService (img : Array String) (r : Runtime) (enc : Value → Val)
    (query left right outcome config parse build : Val) : Option (Val × Journal) := do
  invokeLogged img r enc (← readBinary query left right outcome config parse build)

end RegexRel.OneReader.RelationOutcomeCaller
