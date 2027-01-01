import RegexRel.OneReader.MatchValidatorTail
import RegexRel.OneReader.MatchValidatorLeaf
/-! Caller bb25 consumes the strict interpreter including the pinned
verdict leaf and its promoted Yes. Both success and error preserve the
full existing drop journals. -/
namespace RegexRel.OneReader.MatchValidatorTail
open MatchValidatorService
def installStrict (base : World) (image : Array String) (elapsed validationFuel : Nat) : World :=
  { base with call := fun name args s =>
    if name = "validate_match_witness" then match args with
      | [.ref 55 [],.ref 37 [],.str subject] => do
        let (status,updated,retired) ← invokeStrict image elapsed (s 55) (s 37) subject validationFuel
        return (status,(s.set 55 updated).set 95 (appendRetirement (s 95) retired))
      | _ => none
    else base.call name args s }

theorem strict_reached_call {base image elapsed validationFuel subject s status updated retired}
    (actual : invokeStrict image elapsed (s 55) (s 37) subject validationFuel =
      some (status,updated,retired)) :
    (installStrict base image elapsed validationFuel).call "validate_match_witness"
      [.ref 55 [],.ref 37 [],.str subject] s =
      some (status,(s.set 55 updated).set 95 (appendRetirement (s 95) retired)) := by
  simp [installStrict,actual]

theorem strict_denied_call {base image elapsed validationFuel subject s}
    (denied : invokeStrict image elapsed (s 55) (s 37) subject validationFuel = none) :
    (installStrict base image elapsed validationFuel).call "validate_match_witness"
      [.ref 55 [],.ref 37 [],.str subject] s = none := by
  simp [installStrict,denied]

theorem installStrictE3 {base} (ok : TailE3 base) (image : Array String) (elapsed fuel : Nat) :
    TailE3 (installStrict base image elapsed fuel) := by
  constructor
  · exact ok.continueTag
  · exact ok.breakTag
  · intro s v; exact ok.tryOk s v
  · intro s v; exact ok.tryErr s v
  · intro s v; exact ok.fromResidual s v
  · intro s k v; exact ok.dropOwner s k v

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
theorem strict_success_returns_reportJournal (base : World) (image : Array String) (elapsed validationFuel : Nat)
    (ok : TailE3 base) (s : Store) (subject : String) (updated retirement : Val)
    (input : s 2 = .str subject)
    (actual : invokeStrict image elapsed (s 55) (s 37) subject validationFuel =
      some (.node "Ok" [.node "()" []],updated,retirement)) :
    Returns (installStrict base image elapsed validationFuel) MatchRoute.coreCode 25 s
      (fun t => t 0 = .node "Ok" [updated] ∧ t 37 = .released ∧ t 6 = .released ∧
        t 73 = afterOwners (s 73) (s 37) (s 6) ∧ t 70 = s 70 ∧ t 74 = s 74 ∧ t 94 = s 94 ∧
        t 95 = appendRetirement (s 95) retirement) := by
  have e3 := installStrictE3 ok image elapsed validationFuel
  go [installStrict,actual,input]
  go [e3.tryOk]
  go [e3.continueTag]
  go [e3.dropOwner]
  go [e3.dropOwner]
  refine Returns.done rfl rfl rfl ?_
  simp [afterOwners]

/-- Exact caller continuation on a genuine validator Err.  The mutated
report is dropped first, then graph, then expr.  The returned error payload
is the validator's, and both separate journals survive. -/
theorem strict_error_returns_reportJournal (base : World) (image : Array String) (elapsed validationFuel : Nat)
    (ok : TailE3 base) (s : Store) (subject : String) (error updated retirement : Val)
    (input : s 2 = .str subject)
    (actual : invokeStrict image elapsed (s 55) (s 37) subject validationFuel =
      some (.node "Err" [error],updated,retirement)) :
    Returns (installStrict base image elapsed validationFuel) MatchRoute.coreCode 25 s
      (fun t => t 0 = .node "Err" [error] ∧ t 55 = .released ∧ t 37 = .released ∧ t 6 = .released ∧
        t 73 = afterOwners (MatchRoute.record (s 73) 55 updated) (s 37) (s 6) ∧
        t 70 = s 70 ∧ t 74 = s 74 ∧ t 94 = s 94 ∧ t 95 = appendRetirement (s 95) retirement) := by
  have e3 := installStrictE3 ok image elapsed validationFuel
  go [installStrict,actual,input]
  go [e3.tryErr]
  go [e3.breakTag]
  go [e3.fromResidual]
  go [e3.dropOwner]
  go [e3.dropOwner]
  go [e3.dropOwner]
  refine Returns.done rfl rfl rfl ?_
  simp [afterOwners]

end RegexRel.OneReader.MatchValidatorTail
