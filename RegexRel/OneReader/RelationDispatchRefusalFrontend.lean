import RegexRel.OneReader.RelationDispatchBinaryRightParseRefusal
import RegexRel.OneReader.RelationDispatchBuildRefusalServices
import RegexRel.OneReader.RelationFrontendBinary

namespace RegexRel.OneReader.RelationDispatch
open ParserOuter
open MatchRelG3RawNfa (NativeConfig)
open RustSearchMachine (ProductQuery)
open RustParserRecursive (Parsed)
open SourceMatch.Size (required Refusal)
open RelationFrontend (Reaches EmptyReady BinaryReady BinaryParsed BinaryKeep emptyPlan binaryPlan OperandFuel operandFuel)
open MatchSizeBuilderCalls (requiredRaw follow returns_after_path run_resume)
open RelationOutcomeCaller (backendOwner backendReceiver backendValue)
open RelationValidatorCaller (TailE3 emptyCode binaryCode callerJournal validationJournal reportJournal workerJournal record)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
attribute [local simp] RelationFrontend.setSame RelationFrontend.setOther

structure EmptyParsed (s t : Store) (pattern : String) (cfg : NativeConfig) (form : ConfigForm)
    (backend expr : Val) (parse : Nat) : Prop where
  pattern : t 1 = .str pattern
  configRef : t 2 = .ref RelationFrontend.configOwner []
  backend : t 3 = backend
  config : t RelationFrontend.configOwner = form.packet cfg
  expr : t 5 = expr
  parseTime : t 21 = .nat parse
  callerLog : t callerJournal = s callerJournal
  validatorLog : t validationJournal = s validationJournal
  reportLog : t reportJournal = s reportJournal
  workerLog : t workerJournal = s workerJournal
  backendOwner : t 995 = s 995

/-- Prefix the original Empty body up to its size gate. -/
theorem empty_build_parsed (base : World) (img : Array String) (cfg : NativeConfig) (form : ConfigForm)
    (s : Store) (pattern : String) (backend expr : Val) (pb : PublicParserBudget) (f : OperandFuel)
    (parse build : Nat)
    (ran : checkedReportParse img pb cfg form (.str pattern) (form.packet cfg) = some (.node "Ok" [expr])) :
    Reaches (RelationFrontend.world base img cfg form (emptyPlan pattern pb f) parse build) emptyCode [0,1,2,5,12]
      (RelationFrontend.initialEmpty s cfg form pattern backend)
      (fun t => EmptyParsed s t pattern cfg form backend expr parse) := by
  frontBlock []
  frontBlock [ran]
  frontBlock []
  frontBlock []
  apply Reaches.stop
  constructor <;> simp [RelationFrontend.initialEmpty,RelationFrontend.configOwner,callerJournal,validationJournal,reportJournal,workerJournal]

/-- Product prefix before size gates; both original parsed expressions
are live. This is the same actual path used by the funded body. -/
theorem binary_build_parsed (base : World) (img : Array String) (cfg : NativeConfig) (form : ConfigForm)
    (s : Store) (q : ProductQuery) (left right : String) (backend le re : Val)
    (lp rp : PublicParserBudget) (lf rf : OperandFuel) (parse build : Nat)
    (ranL : checkedReportParse img lp cfg form (.str left) (form.packet cfg) = some (.node "Ok" [le]))
    (ranR : checkedReportParse img (RelationFrontend.rightParser left right lp rp) cfg form (.str right) (form.packet cfg) =
      some (.node "Ok" [re])) :
    Reaches (RelationFrontend.world base img cfg form (binaryPlan left right lp rp lf rf) parse build)
      binaryCode [0,2,3,9,10,11,14,21,23,30]
      (RelationFrontend.initialBinary s cfg form q left right backend)
      (fun t => BinaryParsed s t q left right cfg form backend le re parse) := by
  change Reaches _ _ ([0,2,3] ++ 9::[10,11,14,21,23,30]) _ _
  apply RelationFrontend.Reaches.splice (RelationFrontend.binary_start base img cfg form s q left right backend lp rp lf rf parse build)
  intro t kept
  exact RelationFrontend.binary_parse_path base img cfg form s t q left right backend le re lp rp lf rf parse build kept ranL ranR

theorem operand_required_refused {img} (gate : SizeRec.check img = true)
    (cfg : NativeConfig) (tree : Parsed) (extra : Nat) (why : Refusal)
    (refused : required tree.expr cfg.cap.toNat = .error why) :
    requiredRaw img (ParserGroup.modelValue tree.expr) cfg.cap.toNat (operandFuel tree extra).size =
      some (.node "Err" [BuilderErrorMessage.tag (MatchSizeRefusal.kindOf why)]) := by
  change requiredRaw img (ParserGroup.modelValue tree.expr) cfg.cap.toNat ((2*sizeOf tree.expr+1)+1) = _
  rw [MatchSizeBuilderCalls.requiredRaw_exact img tree.expr cfg.cap.toNat _ gate cfg.cap.toNat_lt (Nat.le_refl _),refused]
  cases why <;> rfl

def BuildRefusalPost (s : Store) (result drops report : Val) (t : Store) : Prop :=
  t 0 = .node "Ok" [result] ∧ t callerJournal = drops ∧ t validationJournal = s validationJournal ∧
    t reportJournal = report ∧ t workerJournal = s workerJournal

end RegexRel.OneReader.RelationDispatch
