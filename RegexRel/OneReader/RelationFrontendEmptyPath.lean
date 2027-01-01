import RegexRel.OneReader.RelationFrontendPath

/-! The real analyze_empty_with_backend funded prefix through bb22.
All original caller locals are retained, and no worker result is supplied
or executed in this prefix. -/
namespace RegexRel.OneReader.RelationFrontend

open ParserOuter
open MatchRelG3RawNfa (NativeConfig)
open MatchSizeBuilderCalls (requiredRaw builderRaw checkedBudgetRaw)
open RelationValidatorCaller (emptyCode callerJournal validationJournal reportJournal workerJournal)
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
attribute [local simp] setSame setOther

def emptyPCs : List Nat := [0,1,2,5,12,13,15,17,18,19,21,22]

structure EmptyReady (s t : Store) (pattern : String) (cfg : NativeConfig) (form : ConfigForm)
    (backend expr graph budget : Val) (n parse build : Nat) : Prop where
  pattern : t 1 = .str pattern
  configRef : t 2 = .ref configOwner []
  backend : t 3 = backend
  cfg : t configOwner = form.packet cfg
  expr : t 5 = expr
  graph : t 36 = graph
  size : t 27 = .nat n
  parseTime : t 21 = .nat parse
  buildTime : t 38 = .nat build
  remaining : t 48 = .node "Some" [budget]
  callerLog : t callerJournal = s callerJournal
  validatorLog : t validationJournal = s validationJournal
  reportLog : t reportJournal = s reportJournal
  workerLog : t workerJournal = s workerJournal
  backendOwner : t 995 = s 995

theorem config_cap (cfg : NativeConfig) (form : ConfigForm) :
    sub (form.packet cfg) [1] = some (.nat cfg.cap.toNat) := by
  obtain ⟨a,rest,shape⟩ := MatchSizeBuilderCalls.configShape cfg form
  rw [shape]
  rfl

/-- Pure caller control proof. The four reached child-call equations are
established from their pinned interpreters by the source theorem below. -/
theorem empty_path (base : World) (image : Array String) (cfg : NativeConfig) (form : ConfigForm)
    (s : Store) (pattern : String) (backend expr graph budget : Val) (n parse build : Nat)
    (pb : PublicParserBudget) (fuel : OperandFuel)
    (parsed : checkedReportParse image pb cfg form (.str pattern) (form.packet cfg) =
      some (.node "Ok" [expr]))
    (sized : requiredRaw image expr cfg.cap.toNat fuel.size = some (.node "Ok" [.nat n]))
    (built : builderRaw image expr fuel.body fuel.repeatFuel fuel.depth fuel.entry = some graph)
    (remaining : checkedBudgetRaw image cfg form (form.packet cfg) (.nat build) = some (some budget)) :
    Reaches (world base image cfg form (emptyPlan pattern pb fuel) parse build)
      emptyCode emptyPCs (initialEmpty s cfg form pattern backend)
      (fun t => EmptyReady s t pattern cfg form backend expr graph budget n parse build) := by
  unfold emptyPCs
  frontBlock []
  frontBlock [parsed]
  frontBlock []
  frontBlock []
  frontBlock [config_cap,sized]
  frontBlock []
  frontBlock []
  frontBlock [built]
  frontBlock []
  frontBlock [remaining,MatchRoute.packRemaining]
  frontBlock [MatchRoute.packRemaining]
  apply Reaches.stop
  constructor <;> simp [initialEmpty,configOwner,callerJournal,validationJournal,reportJournal,workerJournal]

/-- The actual body of bb22 extracts the live remaining Config and
borrows the same expression and graph for the worker. -/
def emptyWorkerBorrowed (s : Store) (budget : Val) : Store :=
  (((s.set 47 budget).set 51 (.ref 5 [])).set 52 (.ref 36 [])).set 53 (.ref 47 [])

theorem emptyWorkerBorrowed_exact (w : World) (s : Store) (budget : Val)
    (held : s 48 = .node "Some" [budget]) :
    assignAll w s emptyCode[22].body = some (emptyWorkerBorrowed s budget) := by
  simp [emptyCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,held,emptyWorkerBorrowed]

end RegexRel.OneReader.RelationFrontend
