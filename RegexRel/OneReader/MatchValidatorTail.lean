import RegexRel.OneReader.MatchValidatorService
import RegexRel.OneReader.MatchRouteCode

/-! The actual pinned Match caller, bb25 through return.  The validator reads
the caller's own _55 and _37 and returns its actual raw status, not an Except
supplied by the model.  Its report mutation and retirement journal are carried
back into the same caller frame before the compiler's Try/drop continuation. -/
namespace RegexRel.OneReader.MatchValidatorTail

open MatchValidatorService

/-- Slot 95 is reserved for the witness-string retirement chain. Slot 94 is
the pre-existing worker journal, and 73 is the caller's own drop journal. -/
def appendRetirement (log event : Val) : Val :=
  match event with
  | .node "retired" [old] => .node "retired" [old,log]
  | .released => log
  | _ => .node "invalid_retirement" [event,log]

def install (base : World) (image : Array String) (elapsed validationFuel : Nat) : World :=
  { base with call := fun name args s =>
    if name = "validate_match_witness" then match args with
      | [.ref 55 [],.ref 37 [],.str subject] => do
        let (status,updated,retired) ← invoke image elapsed (s 55) (s 37) subject validationFuel
        return (status,(s.set 55 updated).set 95 (appendRetirement (s 95) retired))
      | _ => none
    else base.call name args s }

theorem reached_call {base image elapsed validationFuel subject s status updated retired}
    (actual : invoke image elapsed (s 55) (s 37) subject validationFuel =
      some (status,updated,retired)) :
    (install base image elapsed validationFuel).call "validate_match_witness"
      [.ref 55 [],.ref 37 [],.str subject] s =
      some (status,(s.set 55 updated).set 95 (appendRetirement (s 95) retired)) := by
  simp [install,actual]

theorem denied_call {base image elapsed validationFuel subject s}
    (denied : invoke image elapsed (s 55) (s 37) subject validationFuel = none) :
    (install base image elapsed validationFuel).call "validate_match_witness"
      [.ref 55 [],.ref 37 [],.str subject] s = none := by
  simp [install,denied]

/-- These E3 operations describe the actual library contracts needed by
the caller tail, independently of validator success or failure. -/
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
    some (.node "()" [],s.set 73 (MatchRoute.record (s 73) k v))

theorem canonicalE3 (e : MatchRoute.Calls) : TailE3 (MatchRoute.world e) := by
  constructor <;> intros <;> rfl

theorem installE3 {base} (ok : TailE3 base) (image : Array String) (elapsed fuel : Nat) :
    TailE3 (install base image elapsed fuel) := by
  constructor
  · exact ok.continueTag
  · exact ok.breakTag
  · intro s v; exact ok.tryOk s v
  · intro s v; exact ok.tryErr s v
  · intro s v; exact ok.fromResidual s v
  · intro s k v; exact ok.dropOwner s k v

def afterOwners (log graph expr : Val) : Val :=
  MatchRoute.record (MatchRoute.record log 37 graph) 6 expr

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

@[local simp] private theorem setSame (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
@[local simp] private theorem setOther (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) :
    s.set k v j = s j := by simp [Store.set,ne]

local macro "go" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Returns.back rfl (by simp) (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
      dropArgs,finishDrop,truth,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_))

/-- Exact caller continuation on a successful *executed* validator result.
Report _55 is moved to the public result, and only graph then expr are
retired by the caller. The previous worker journal is untouched. -/
theorem success_returns (base : World) (image : Array String) (elapsed validationFuel : Nat)
    (ok : TailE3 base) (s : Store) (subject : String) (updated retirement : Val)
    (input : s 2 = .str subject)
    (actual : invoke image elapsed (s 55) (s 37) subject validationFuel =
      some (.node "Ok" [.node "()" []],updated,retirement)) :
    Returns (install base image elapsed validationFuel) MatchRoute.coreCode 25 s
      (fun t => t 0 = .node "Ok" [updated] ∧ t 37 = .released ∧ t 6 = .released ∧
        t 73 = afterOwners (s 73) (s 37) (s 6) ∧ t 94 = s 94 ∧
        t 95 = appendRetirement (s 95) retirement) := by
  have e3 := installE3 ok image elapsed validationFuel
  go [install,actual,input]
  go [e3.tryOk]
  go [e3.continueTag]
  go [e3.dropOwner]
  go [e3.dropOwner]
  refine Returns.done rfl rfl rfl ?_
  simp [afterOwners]

/-- Exact caller continuation on a genuine validator Err.  The mutated
report is dropped first, then graph, then expr.  The returned error payload
is the validator's, and both separate journals survive. -/
theorem error_returns (base : World) (image : Array String) (elapsed validationFuel : Nat)
    (ok : TailE3 base) (s : Store) (subject : String) (error updated retirement : Val)
    (input : s 2 = .str subject)
    (actual : invoke image elapsed (s 55) (s 37) subject validationFuel =
      some (.node "Err" [error],updated,retirement)) :
    Returns (install base image elapsed validationFuel) MatchRoute.coreCode 25 s
      (fun t => t 0 = .node "Err" [error] ∧ t 55 = .released ∧ t 37 = .released ∧ t 6 = .released ∧
        t 73 = afterOwners (MatchRoute.record (s 73) 55 updated) (s 37) (s 6) ∧
        t 94 = s 94 ∧ t 95 = appendRetirement (s 95) retirement) := by
  have e3 := installE3 ok image elapsed validationFuel
  go [install,actual,input]
  go [e3.tryErr]
  go [e3.breakTag]
  go [e3.fromResidual]
  go [e3.dropOwner]
  go [e3.dropOwner]
  go [e3.dropOwner]
  refine Returns.done rfl rfl rfl ?_
  simp [afterOwners]

/-- There is no successor at bb25 on an interpreter or capture failure.
No caller Try, residual conversion or drop is then executed. -/
theorem denied_tail (base : World) (image : Array String) (elapsed validationFuel : Nat)
    (s : Store) (subject : String) (input : s 2 = .str subject)
    (denied : invoke image elapsed (s 55) (s 37) subject validationFuel = none)
    (fuel : Nat) :
    run (install base image elapsed validationFuel) MatchRoute.coreCode (fuel+1) 25 s = none := by
  simp [run,MatchRoute.coreCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    install,input,denied]

end RegexRel.OneReader.MatchValidatorTail
