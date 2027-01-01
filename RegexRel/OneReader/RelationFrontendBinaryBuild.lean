import RegexRel.OneReader.RelationFrontendBinaryBase
import RegexRel.OneReader.RelationFrontendEmptyPath

/-! Original binary caller sizes both original expressions before building
either, then builds left and right, samples the shared build elapsed time
and executes the actual budget subtraction/Option switch. -/
namespace RegexRel.OneReader.RelationFrontend

open ParserOuter
open MatchRelG3RawNfa (NativeConfig)
open RustSearchMachine (ProductQuery)
open MatchSizeBuilderCalls (requiredRaw builderRaw checkedBudgetRaw)
open RelationValidatorCaller (binaryCode callerJournal validationJournal reportJournal workerJournal)
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
attribute [local simp] setSame setOther

theorem binary_build_path (base : World) (image : Array String) (cfg : NativeConfig) (form : ConfigForm)
    (s start : Store) (q : ProductQuery) (left right : String)
    (backend leftExpr rightExpr leftGraph rightGraph budget : Val)
    (lp rp : PublicParserBudget) (lf rf : OperandFuel) (ln rn parse build : Nat)
    (kept : BinaryParsed s start q left right cfg form backend leftExpr rightExpr parse)
    (sl : requiredRaw image leftExpr cfg.cap.toNat lf.size = some (.node "Ok" [.nat ln]))
    (sr : requiredRaw image rightExpr cfg.cap.toNat rf.size = some (.node "Ok" [.nat rn]))
    (bl : builderRaw image leftExpr lf.body lf.repeatFuel lf.depth lf.entry = some leftGraph)
    (br : builderRaw image rightExpr rf.body rf.repeatFuel rf.depth rf.entry = some rightGraph)
    (remaining : checkedBudgetRaw image cfg form (form.packet cfg) (.nat build) = some (some budget)) :
    Reaches (world base image cfg form (binaryPlan left right lp rp lf rf) parse build)
      binaryCode [30,31,33,35,37,39,40,41,42,44,45] start
      (fun t => BinaryReady s t q left right cfg form backend leftExpr rightExpr leftGraph rightGraph budget
        ln rn parse build) := by
  have keep := kept.toBinaryKeep
  have configAt : start 994 = form.packet cfg := keep.config
  binaryBlock [configAt,keep.configRef,keep.config,config_cap,kept.exprLeft,sl]
  binaryBlock []
  binaryBlock [configAt,keep.configRef,keep.config,config_cap,kept.exprRight,sr]
  binaryBlock []
  binaryBlock []
  binaryBlock [kept.exprLeft,bl]
  binaryBlock [kept.exprRight,br]
  binaryBlock []
  binaryBlock [configAt,keep.configRef,keep.config,remaining,MatchRoute.packRemaining]
  binaryBlock [MatchRoute.packRemaining]
  apply Reaches.stop
  constructor
  · constructor
    · constructor <;> simp [keep.query,keep.left,keep.right,keep.configRef,keep.backend,keep.config,
        keep.callerLog,keep.validationLog,keep.reportLog,keep.workerLog,keep.backendOwner,
        configOwner,callerJournal,validationJournal,reportJournal,workerJournal] <;>
        first | exact keep.config | exact keep.callerLog | exact keep.validationLog | exact keep.reportLog | exact keep.workerLog
    · simp [kept.exprLeft]
    · simp [kept.exprRight]
    · simp [kept.parseTime]
  all_goals rfl

/-- The actual bb45 body prepares the dynamic binary worker call with
both original expressions, forward graphs and the remaining config. -/
def binaryWorkerBorrowed (s : Store) (budget : Val) : Store :=
  let t := (s.set 86 budget).set 90 (.ref 19 [])
  let u := (t.set 91 (.ref 34 [])).set 92 (.ref 74 [])
  (u.set 93 (.ref 76 [])).set 94 (.ref 86 [])

theorem binaryWorkerBorrowed_exact (w : World) (s : Store) (budget : Val)
    (held : s 87 = .node "Some" [budget]) :
    assignAll w s binaryCode[45].body = some (binaryWorkerBorrowed s budget) := by
  simp [binaryCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,held,binaryWorkerBorrowed]

end RegexRel.OneReader.RelationFrontend
