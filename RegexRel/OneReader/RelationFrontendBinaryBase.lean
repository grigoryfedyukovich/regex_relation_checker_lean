import RegexRel.OneReader.RelationFrontendPath

/-! Binary frontend path projections. The parser budget is keyed by
the actual text: if both operands are text-equal, the same checked
parser budget is selected. Different expression-owner roots retain
independent size and builder budgets even for equal text. -/
namespace RegexRel.OneReader.RelationFrontend

open ParserOuter
open MatchRelG3RawNfa (NativeConfig)
open RustSearchMachine (ProductQuery)
open MatchSizeBuilderCalls (follow follow_splice)
open RelationValidatorCaller (binaryCode callerJournal validationJournal reportJournal workerJournal)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
attribute [local simp] setSame setOther

def rightParser (left right : String) (lp rp : PublicParserBudget) : PublicParserBudget :=
  if right = left then lp else rp

theorem binaryParserLeft (left right : String) (lp rp : PublicParserBudget) (lf rf : OperandFuel) :
    (binaryPlan left right lp rp lf rf).parser left = some lp := by simp [binaryPlan]

theorem binaryParserRight (left right : String) (lp rp : PublicParserBudget) (lf rf : OperandFuel) :
    (binaryPlan left right lp rp lf rf).parser right = some (rightParser left right lp rp) := by
  by_cases same : right = left <;> simp [binaryPlan,rightParser,same]

theorem binaryOperandLeft (left right : String) (lp rp : PublicParserBudget) (lf rf : OperandFuel) :
    (binaryPlan left right lp rp lf rf).operand 19 = some lf := rfl

theorem binaryOperandRight (left right : String) (lp rp : PublicParserBudget) (lf rf : OperandFuel) :
    (binaryPlan left right lp rp lf rf).operand 34 = some rf := rfl

theorem binaryParseTimer (left right : String) (lp rp : PublicParserBudget) (lf rf : OperandFuel) :
    (binaryPlan left right lp rp lf rf).parseTimer = 18 := rfl

theorem binaryBuildTimer (left right : String) (lp rp : PublicParserBudget) (lf rf : OperandFuel) :
    (binaryPlan left right lp rp lf rf).buildTimer = 73 := rfl

structure BinaryKeep (s t : Store) (q : ProductQuery) (left right : String)
    (cfg : NativeConfig) (form : ConfigForm) (backend : Val) : Prop where
  query : t 1 = RelationValidator.queryValue q
  left : t 2 = .str left
  right : t 3 = .str right
  configRef : t 4 = .ref configOwner []
  backend : t 5 = backend
  config : t configOwner = form.packet cfg
  callerLog : t callerJournal = s callerJournal
  validationLog : t validationJournal = s validationJournal
  reportLog : t reportJournal = s reportJournal
  workerLog : t workerJournal = s workerJournal
  backendOwner : t 995 = s 995

structure BinaryParsed (s t : Store) (q : ProductQuery) (left right : String)
    (cfg : NativeConfig) (form : ConfigForm) (backend leftExpr rightExpr : Val) (parse : Nat)
    extends BinaryKeep s t q left right cfg form backend : Prop where
  exprLeft : t 19 = leftExpr
  exprRight : t 34 = rightExpr
  parseTime : t 49 = .nat parse

structure BinaryReady (s t : Store) (q : ProductQuery) (left right : String)
    (cfg : NativeConfig) (form : ConfigForm) (backend leftExpr rightExpr leftGraph rightGraph budget : Val)
    (ln rn parse build : Nat)
    extends BinaryParsed s t q left right cfg form backend leftExpr rightExpr parse : Prop where
  graphLeft : t 74 = leftGraph
  graphRight : t 76 = rightGraph
  sizeLeft : t 55 = .nat ln
  sizeRight : t 66 = .nat rn
  buildTime : t 78 = .nat build
  remaining : t 87 = .node "Some" [budget]

theorem Reaches.splice {w code first q rest s P Q}
    (head : Reaches w code (first ++ [q]) s P)
    (tail : ∀ t, P t → Reaches w code (q::rest) t Q) :
    Reaches w code (first ++ q::rest) s Q := by
  obtain ⟨u,reached,kept⟩ := head
  obtain ⟨t,last,done⟩ := tail u kept
  refine ⟨t,?_,done⟩
  rw [follow_splice,reached,Option.bind_some]
  exact last

macro "binaryBlock" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Reaches.step rfl (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
      truth,world,tagNumber,initialBinary,configOwner,binaryParserLeft,binaryParserRight,
      binaryOperandLeft,binaryOperandRight,binaryParseTimer,binaryBuildTimer,setSame,setOther,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | with_reducible rfl) ?_))

/-- Only the three actual binary Query discriminants enter the funded
binary control flow. These are the real bb0, bb2 and bb3. -/
theorem binary_start (base : World) (image : Array String) (cfg : NativeConfig) (form : ConfigForm)
    (s : Store) (q : ProductQuery) (left right : String) (backend : Val)
    (lp rp : PublicParserBudget) (lf rf : OperandFuel) (parse build : Nat) :
    Reaches (world base image cfg form (binaryPlan left right lp rp lf rf) parse build)
      binaryCode [0,2,3,9] (initialBinary s cfg form q left right backend)
      (fun t => BinaryKeep s t q left right cfg form backend) := by
  cases q <;>
    (binaryBlock [RelationValidator.queryValue,RelationClassifier.queryTag]
     binaryBlock []
     binaryBlock []
     apply Reaches.stop
     constructor <;> simp [initialBinary,configOwner,callerJournal,validationJournal,reportJournal,workerJournal,RelationValidator.queryValue,RelationClassifier.queryTag])

end RegexRel.OneReader.RelationFrontend
