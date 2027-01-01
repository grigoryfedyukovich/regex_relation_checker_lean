import RegexRel.OneReader.RelationValidatorCallerCode
import RegexRel.OneReader.RelationValidatorWorld
import RegexRel.OneReader.MatchValidatorTail

/-! The two actual relation callers install validation on their live
forward-graph and report owners. Slots above all caller locals retain
independent drop evidence; no model-provided validator status or report
is installed. -/
namespace RegexRel.OneReader.RelationValidatorCaller

open RelationValidator (invokeBinary invokeEmpty queryModel queryValue)
open RustSearchMachine (ProductQuery)

def callerJournal : Nat := 990
def validationJournal : Nat := 991
def reportJournal : Nat := 992
def workerJournal : Nat := 993

def record := MatchRoute.record

def appendRetirement := MatchValidatorTail.appendRetirement

/-- The distinct owner roots are the literal caller operands. The validator
cannot silently substitute reversed search graphs or another report. -/
def install (base : World) (image : Array String) (elapsed binaryFuel emptyFuel : Nat) : World :=
  {base with call := fun name args s =>
    match name,args with
    | "validate_binary_witness",[.ref 95 [],query,.ref 74 [],.ref 76 []] => do
      let q ← queryModel query
      let (status,updated,retired) ← invokeBinary image elapsed (s 95) (s 74) (s 76) q binaryFuel
      return (status,(s.set 95 updated).set validationJournal (appendRetirement (s validationJournal) retired))
    | "validate_empty_witness",[.ref 54 [],.ref 36 []] => do
      let (status,updated,retired) ← invokeEmpty image elapsed (s 54) (s 36) emptyFuel
      return (status,(s.set 54 updated).set validationJournal (appendRetirement (s validationJournal) retired))
    | "validate_binary_witness", _ | "validate_empty_witness", _ => none
    | _,_ => base.call name args s}

theorem reached_binary {base image elapsed binaryFuel emptyFuel q s status updated retired}
    (ran : invokeBinary image elapsed (s 95) (s 74) (s 76) q binaryFuel =
      some (status,updated,retired)) :
    (install base image elapsed binaryFuel emptyFuel).call "validate_binary_witness"
      [.ref 95 [],queryValue q,.ref 74 [],.ref 76 []] s =
      some (status,(s.set 95 updated).set validationJournal
        (appendRetirement (s validationJournal) retired)) := by
  simp [install,RelationValidator.queryModel_exact,ran]

theorem reached_empty {base image elapsed binaryFuel emptyFuel s status updated retired}
    (ran : invokeEmpty image elapsed (s 54) (s 36) emptyFuel =
      some (status,updated,retired)) :
    (install base image elapsed binaryFuel emptyFuel).call "validate_empty_witness"
      [.ref 54 [],.ref 36 []] s =
      some (status,(s.set 54 updated).set validationJournal
        (appendRetirement (s validationJournal) retired)) := by
  simp [install,ran]

/-- Only library-call and memory-allocation bookkeeping behavior is
supplied to the tail. The two first-party validator calls are installed
directly above. -/
structure TailE3 (base : World) : Prop where
  continueTag : base.tagNumber "Continue" = 0
  breakTag : base.tagNumber "Break" = 1
  tryOk : ∀ s v, base.call "<Result<(), AnalyzeError> as Try>::branch" [.node "Ok" [v]] s =
    some (.node "Continue" [v],s)
  tryErr : ∀ s v, base.call "<Result<(), AnalyzeError> as Try>::branch" [.node "Err" [v]] s =
    some (.node "Break" [.node "Err" [v]],s)
  fromResidual : ∀ s v, base.call
    "<Result<report::Report, AnalyzeError> as FromResidual<Result<!, AnalyzeError>>>::from_residual"
      [.node "Err" [v]] s = some (.node "Err" [v],s)
  dropOwner : ∀ s k v, base.call "@drop" [.ref k [],v] s =
    some (.node "()" [],s.set callerJournal (record (s callerJournal) k v))

theorem installE3 {base} (ok : TailE3 base) (image : Array String) (elapsed bf ef : Nat) :
    TailE3 (install base image elapsed bf ef) := by
  exact ⟨ok.continueTag,ok.breakTag,ok.tryOk,ok.tryErr,ok.fromResidual,ok.dropOwner⟩

def minimalBase : World :=
  ⟨fun | "Break" => 1 | _ => 0,fun _ => none,fun name args s =>
    match name,args with
    | "<Result<(), AnalyzeError> as Try>::branch",[.node "Ok" [v]] =>
      some (.node "Continue" [v],s)
    | "<Result<(), AnalyzeError> as Try>::branch",[.node "Err" [v]] =>
      some (.node "Break" [.node "Err" [v]],s)
    | "<Result<report::Report, AnalyzeError> as FromResidual<Result<!, AnalyzeError>>>::from_residual",
        [.node "Err" [v]] => some (.node "Err" [v],s)
    | "@drop",[.ref k [],v] => some (.node "()" [],s.set callerJournal (record (s callerJournal) k v))
    | _,_ => none⟩

theorem minimalBase_E3 : TailE3 minimalBase := by
  constructor <;> intros <;> rfl

def afterBinaryOwners (s : Store) (log : Val) : Val :=
  record (record (record (record log 76 (s 76)) 74 (s 74)) 34 (s 34)) 19 (s 19)

def afterEmptyOwners (s : Store) (log : Val) : Val :=
  record (record log 36 (s 36)) 5 (s 5)

def binaryTailCheck (image : Array String) : Bool :=
  binaryBody.check image && RelationValidator.binaryCheck image

def emptyTailCheck (image : Array String) : Bool :=
  emptyBody.check image && RelationValidator.emptyCheck image

end RegexRel.OneReader.RelationValidatorCaller
