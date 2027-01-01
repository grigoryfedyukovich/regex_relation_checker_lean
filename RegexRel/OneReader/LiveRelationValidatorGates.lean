import RegexRel.OneReader.LiveRelationAbsentReference
import RegexRel.OneReader.LiveRelationRetire

/-! Discharge the no-witness call's selector and service obligations
from the checked body gates and the external Option borrow contract. -/
namespace RegexRel.OneReader.LiveRelation
open ClosedRegistry ClosedImage ValueMemory
open LiveRelationJournal

set_option maxRecDepth 22000
set_option maxHeartbeats 5500000
set_option linter.unusedSimpArgs false

def Validator.caller : Validator → ClosedRegistry.Place
  | .empty => .emptyCore
  | .binary => .binaryCore

theorem Validator.select (v : Validator) (cfg : Setup) (body : Body) (args : List Val) (s : Store)
    (found : directBody cfg.pin cfg.img v.name = some body)
    (lowered : ClosedStack.selectedCode body = some v.code)
    (gate : parserTypedAuditGate body.capture cfg.img v.code = true)
    (arity : ClosedStack.arguments body args = true) :
    cfg.machine.pick v.caller v.name args s =
      some (ClosedStack.makeFrame body v.code cfg.fuel args s,.direct v.name) := by
  have picked := ClosedStack.select_present found lowered gate arity cfg.fuel s
  cases v
  case empty =>
    change cfg.standardPick .emptyCore "validate_empty_witness" args s = _
    have child : ClosedCallbacks.isChildName "validate_empty_witness" = false := rfl
    change ClosedStack.select cfg.pin cfg.img cfg.fuel "validate_empty_witness" args s = _ at picked
    simp only [Setup.standardPick,child,Bool.false_eq_true,ite_false,picked,Option.bind_some]
    rfl
  case binary =>
    change cfg.standardPick .binaryCore "validate_binary_witness" args s = _
    have child : ClosedCallbacks.isChildName "validate_binary_witness" = false := rfl
    change ClosedStack.select cfg.pin cfg.img cfg.fuel "validate_binary_witness" args s = _ at picked
    simp only [Setup.standardPick,child,Bool.false_eq_true,ite_false,picked,Option.bind_some]
    rfl

abbrev witnessBorrowName := "std::option::Option::<Witness>::as_mut"

theorem witness_borrow_listed : witnessBorrowName ∈ ClosedRegistry.externalNames := by decide

private theorem witness_borrow_external : ClosedRegistry.nested.outside witnessBorrowName = true := rfl
private theorem witness_borrow_plain : ClosedRegistry.nested.wrapper witnessBorrowName = false := rfl

private theorem map_same (value : Option (Val × Store)) : value.map (fun (v,s) => (v,s)) = value := by
  cases value <;> rfl

theorem Validator.witness_borrow_service (v : Validator) (cfg : Setup) (depth : Nat)
    (args : List Val) (s : Store) :
    ((machine cfg).eval depth (.direct v.name)).call witnessBorrowName args s =
      cfg.services.external (.direct v.name) ⟨witnessBorrowName,witness_borrow_listed⟩ args s := by
  have positive : ((machine cfg).policy (.direct v.name)).outside witnessBorrowName = true := witness_borrow_external
  have ordinary : ((machine cfg).policy (.direct v.name)).wrapper witnessBorrowName = false := witness_borrow_plain
  have dispatched : ((machine cfg).base (.direct v.name)).call witnessBorrowName args s =
      (cfg.services.world (.direct v.name)).call witnessBorrowName args s := by
    cases v <;> apply map_same
  have supplied : (cfg.services.world (.direct v.name)).call witnessBorrowName args s =
      cfg.services.external (.direct v.name) ⟨witnessBorrowName,witness_borrow_listed⟩ args s := by
    change ClosedRegistry.callService (cfg.services.external (.direct v.name)) witnessBorrowName args s = _
    simp only [ClosedRegistry.callService,witness_borrow_listed,↓reduceDIte]
  cases depth <;> simp only [Machine.eval,positive,ordinary,Bool.false_eq_true,ite_false,ite_true,dispatched,supplied]

theorem Validator.witness_borrow_contract (v : Validator) (cfg : Setup) (depth : Nat)
    (borrow : ∀ args s, cfg.services.external (.direct v.name) ⟨witnessBorrowName,witness_borrow_listed⟩ args s =
      optionWitnessAsMut args s) : AsMutNone ((machine cfg).eval depth (.direct v.name)) := by
  intro s root absent
  exact (v.witness_borrow_service cfg depth [.ref root [5]] s).trans
    ((borrow [.ref root [5]] s).trans (option_witness_none s root [5] absent))

theorem Validator.none_tag (v : Validator) (cfg : Setup) (depth : Nat) :
    ((machine cfg).eval depth (.direct v.name)).tagNumber "None" = cfg.services.tag (.direct v.name) "None" := by
  cases v <;> cases depth <;> rfl

def Validator.arguments : Validator → RustSearchMachine.ProductQuery → List Val
  | .empty,_ => [.ref 54 [],.ref 36 []]
  | .binary,q => [.ref 95 [],RelationValidator.queryValue q,.ref 74 [],.ref 76 []]

def Validator.reportOwner : Validator → Nat
  | .empty => 54
  | .binary => 95

def Validator.historicalCheck (v : Validator) (img : Array String) : Bool :=
  match v with
  | .empty => RelationValidator.emptyCheck img
  | .binary => RelationValidator.binaryCheck img

theorem Validator.checked_absent_agrees (v : Validator) (cfg : Setup) (body : Body) (s : Store)
    (base : World) (q : RustSearchMachine.ProductQuery) (elapsed depth : Nat)
    (found : directBody cfg.pin cfg.img v.name = some body)
    (lowered : ClosedStack.selectedCode body = some v.code)
    (typed : parserTypedAuditGate body.capture cfg.img v.code = true)
    (arity : ClosedStack.arguments body (v.arguments q) = true)
    (slots : LiveRelationSelect.available cfg.pin cfg.img v.name = true)
    (gate : v.historicalCheck cfg.img = true) (funded : 4 ≤ cfg.fuel)
    (tag : cfg.services.tag (.direct v.name) "None" = 0)
    (borrow : ∀ args s,
      cfg.services.external (.direct v.name) ⟨witnessBorrowName,witness_borrow_listed⟩ args s =
        optionWitnessAsMut args s)
    (absent : sub (s v.reportOwner) [5] = some (.node "None" [])) :
    ((machine cfg).eval (depth+1) v.caller).call v.name (v.arguments q) s =
      (RelationValidatorCaller.install base cfg.img elapsed cfg.fuel cfg.fuel).call v.name (v.arguments q) s := by
  let gas := cfg.fuel-4
  have enough : gas+4 = cfg.fuel := Nat.sub_add_cancel funded
  have picked := v.select cfg body (v.arguments q) s found lowered typed arity
  have runtime := v.witness_borrow_contract cfg depth borrow
  have tagNo : ((machine cfg).eval depth (.direct v.name)).tagNumber "None" = 0 := (v.none_tag cfg depth).trans tag
  cases v
  case empty =>
    simpa only [enough,Validator.caller,Validator.name,Validator.code,Validator.arguments] using installed_empty_absent_agrees cfg s body base elapsed gas depth cfg.fuel
      (by simpa only [enough,Validator.caller,Validator.name,Validator.code,Validator.arguments] using picked) slots gate tagNo runtime absent
  case binary =>
    simpa only [enough,Validator.caller,Validator.name,Validator.code,Validator.arguments] using installed_binary_absent_agrees cfg s body base q elapsed gas depth cfg.fuel
      (by simpa only [enough,Validator.caller,Validator.name,Validator.code,Validator.arguments] using picked) slots gate tagNo runtime absent

end RegexRel.OneReader.LiveRelation
