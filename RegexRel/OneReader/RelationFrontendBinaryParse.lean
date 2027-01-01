import RegexRel.OneReader.RelationFrontendBinaryBase

/-! Actual binary successful parse blocks bb9 through bb23: one parse
timer, the first original expression held while the second parser runs,
then the one elapsed sample. No result or diagnostic callback is used. -/
namespace RegexRel.OneReader.RelationFrontend

open ParserOuter
open MatchRelG3RawNfa (NativeConfig)
open RustSearchMachine (ProductQuery)
open RelationValidatorCaller (binaryCode callerJournal validationJournal reportJournal workerJournal)
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
attribute [local simp] setSame setOther

theorem binary_parse_path (base : World) (image : Array String) (cfg : NativeConfig) (form : ConfigForm)
    (s start : Store) (q : ProductQuery) (left right : String)
    (backend leftExpr rightExpr : Val) (lp rp : PublicParserBudget) (lf rf : OperandFuel)
    (parse build : Nat) (keep : BinaryKeep s start q left right cfg form backend)
    (parsedLeft : checkedReportParse image lp cfg form (.str left) (form.packet cfg) = some (.node "Ok" [leftExpr]))
    (parsedRight : checkedReportParse image (rightParser left right lp rp) cfg form (.str right) (form.packet cfg) =
      some (.node "Ok" [rightExpr])) :
    Reaches (world base image cfg form (binaryPlan left right lp rp lf rf) parse build)
      binaryCode [9,10,11,14,21,23,30] start
      (fun t => BinaryParsed s t q left right cfg form backend leftExpr rightExpr parse) := by
  have configAt : start 994 = form.packet cfg := keep.config
  binaryBlock []
  binaryBlock [configAt,keep.left,keep.configRef,keep.config,parsedLeft]
  binaryBlock []
  binaryBlock [configAt,keep.right,keep.configRef,keep.config,parsedRight]
  binaryBlock []
  binaryBlock []
  apply Reaches.stop
  constructor
  · constructor <;> simp [keep.query,keep.left,keep.right,keep.configRef,keep.backend,keep.config,
      keep.callerLog,keep.validationLog,keep.reportLog,keep.workerLog,keep.backendOwner,
      configOwner,callerJournal,validationJournal,reportJournal,workerJournal] <;>
      first | exact keep.config | exact keep.callerLog | exact keep.validationLog | exact keep.reportLog | exact keep.workerLog
  all_goals rfl

/-- The actual selected right parser budget always suffices when the two
source parses are known. Identical text uses the already checked left
parser result, not an externally asserted second result. -/
theorem rightParser_accepts {image : Array String} {cfg : NativeConfig} {left right : String}
    {lt rt : RustParserRecursive.Parsed} {lp rp : PublicParserBudget} (form : ConfigForm)
    (l : SourceMatch.Guarded.parse cfg left = .ok lt) (r : SourceMatch.Guarded.parse cfg right = .ok rt)
    (pl : checkedReportParse image lp cfg form (.str left) (form.packet cfg) =
      some (.node "Ok" [ParserGroup.modelValue lt.expr]))
    (pr : checkedReportParse image rp cfg form (.str right) (form.packet cfg) =
      some (.node "Ok" [ParserGroup.modelValue rt.expr])) :
    checkedReportParse image (rightParser left right lp rp) cfg form (.str right) (form.packet cfg) =
      some (.node "Ok" [ParserGroup.modelValue rt.expr]) := by
  by_cases same : right = left
  · subst right
    have eq : lt = rt := Except.ok.inj (l.symm.trans r)
    subst rt
    simpa [rightParser] using pl
  · simpa [rightParser,same] using pr

end RegexRel.OneReader.RelationFrontend
