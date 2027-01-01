import RegexRel.OneReader.RelationValidatorCallerWorld
import RegexRel.OneReader.MatchFrontendBudgetJoined
import RegexRel.OneReader.WorkerGraphFrontend

/-! Shared actual relation frontend service wiring. Parser budgets select
only the actual text; size/build budgets select the exact live expression
owner. The services call the already proved recursive MIR interpreters.
No parser, size, builder or remaining-budget result is taken from a model
callback. Unknown or malformed reached first-party call forms refuse. -/
namespace RegexRel.OneReader.RelationFrontend

open ParserOuter
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig)
open MatchSizeBuilderCalls (requiredRaw builderRaw checkedBudgetRaw)
open BuilderRecRepeat (bodyFuel)
open RustNfaCompile (plan)
open RelationValidatorCaller (TailE3)

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def configOwner : Nat := 994

structure OperandFuel where
  size : Nat
  body : Nat
  repeatFuel : Nat
  depth : Nat
  entry : Nat

noncomputable def operandFuel (tree : Parsed) (extra : Nat) : OperandFuel :=
  ⟨2*sizeOf tree.expr+2,(bodyFuel tree.expr).1,(bodyFuel tree.expr).2,
    (plan (SourceMatch.Trust.ArenaPlan.reserve tree).wordMax tree.expr).depth,3+extra⟩

structure FrontendPlan where
  parser : String → Option PublicParserBudget
  operand : Nat → Option OperandFuel
  parseTimer : Nat
  buildTimer : Nat

def emptyPlan (text : String) (pb : PublicParserBudget) (fuel : OperandFuel) : FrontendPlan where
  parser t := if t = text then some pb else none
  operand r := if r = 5 then some fuel else none
  parseTimer := 4
  buildTimer := 35

def binaryPlan (left right : String) (lp rp : PublicParserBudget)
    (lf rf : OperandFuel) : FrontendPlan where
  parser t := if t = left then some lp else if t = right then some rp else none
  operand r := if r = 19 then some lf
               else if r = 34 then some rf else none
  parseTimer := 18
  buildTimer := 73

def tagNumber : String → Nat
  | "Err" | "Some" | "Break" | "Overlap" => 1
  | "Includes" => 2
  | "Equivalent" => 3
  | _ => 0

def world (base : World) (image : Array String) (cfg : NativeConfig) (form : ConfigForm)
    (p : FrontendPlan) (parse build : Nat) : World :=
  { base with
    tagNumber := tagNumber
    call := fun name args s =>
      match name,args with
      | "parse",[.str text,.ref 994 []] => do
        let pb ← p.parser text
        let value ← checkedReportParse image pb cfg form (.str text) (s configOwner)
        return (value,s)
      | "required_states",[.ref owner [],.nat cap] => do
        let budget ← p.operand owner
        let value ← requiredRaw image (s owner) cap budget.size
        return (value,s)
      | "Nfa::from_expr",[.ref owner []] => do
        let budget ← p.operand owner
        let value ← builderRaw image (s owner) budget.body budget.repeatFuel budget.depth budget.entry
        return (value,s)
      | "remaining_budget",[.ref 994 [],elapsed] =>
        (checkedBudgetRaw image cfg form (s configOwner) elapsed).map
          (fun result => (MatchRoute.packRemaining result,s))
      | "Instant::now",[] => some (.node "Instant" [],s)
      | "Instant::elapsed",[.ref owner []] =>
        if owner = p.parseTimer then some (.nat parse,s)
        else if owner = p.buildTimer then some (.nat build,s) else none
      | "parse",_ | "required_states",_ | "Nfa::from_expr",_ | "remaining_budget",_ |
        "Instant::now",_ | "Instant::elapsed",_ => none
      | _,_ => base.call name args s }

theorem tailE3 {base : World} (e3 : TailE3 base) (image : Array String)
    (cfg : NativeConfig) (form : ConfigForm) (p : FrontendPlan) (parse build : Nat) :
    TailE3 (world base image cfg form p parse build) :=
  ⟨rfl,rfl,e3.tryOk,e3.tryErr,e3.fromResidual,e3.dropOwner⟩

def initialEmpty (s : Store) (cfg : NativeConfig) (form : ConfigForm)
    (pattern : String) (backend : Val) : Store :=
  (((s.set 1 (.str pattern)).set 2 (.ref configOwner [])).set 3 backend).set configOwner (form.packet cfg)

def initialBinary (s : Store) (cfg : NativeConfig) (form : ConfigForm)
    (q : RustSearchMachine.ProductQuery) (left right : String) (backend : Val) : Store :=
  let first := (s.set 1 (RelationValidator.queryValue q)).set 2 (.str left)
  let second := (first.set 3 (.str right)).set 4 (.ref configOwner [])
  (second.set 5 backend).set configOwner (form.packet cfg)

/-- Every called shared child has its own exact capture check. This gate
does not assume either operand parses or can be built. -/
def childCheck (image : Array String) : Bool :=
  parserPublicGate image && SizeRec.check image && BuilderEntry.check image &&
  BuilderRecRepeat.repeatGate image && RemainingBudget.admitted image

structure ChildChecks (image : Array String) : Prop where
  parser : parserPublicGate image = true
  size : SizeRec.check image = true
  builderEntry : BuilderEntry.check image = true
  builderBody : BuilderRecRepeat.repeatGate image = true
  budget : RemainingBudget.admitted image = true

theorem childChecks_of_check {image} (ok : childCheck image = true) : ChildChecks image := by
  simp only [childCheck,Bool.and_eq_true] at ok
  exact ⟨ok.1.1.1.1,ok.1.1.1.2,ok.1.1.2,ok.1.2,ok.2⟩

end RegexRel.OneReader.RelationFrontend
