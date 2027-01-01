import RegexRel.OneReader.MatchValidatorTail

/-! Extend the caller-tail postcondition with the report constructor's
drop journal (74) and original Config owner (70), without changing the
previously replayed tail proof. -/
namespace RegexRel.OneReader.MatchValidatorTail
open MatchValidatorService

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
theorem success_returns_reportJournal (base : World) (image : Array String) (elapsed validationFuel : Nat)
    (ok : TailE3 base) (s : Store) (subject : String) (updated retirement : Val)
    (input : s 2 = .str subject)
    (actual : invoke image elapsed (s 55) (s 37) subject validationFuel =
      some (.node "Ok" [.node "()" []],updated,retirement)) :
    Returns (install base image elapsed validationFuel) MatchRoute.coreCode 25 s
      (fun t => t 0 = .node "Ok" [updated] ∧ t 37 = .released ∧ t 6 = .released ∧
        t 73 = afterOwners (s 73) (s 37) (s 6) ∧ t 70 = s 70 ∧ t 74 = s 74 ∧ t 94 = s 94 ∧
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
theorem error_returns_reportJournal (base : World) (image : Array String) (elapsed validationFuel : Nat)
    (ok : TailE3 base) (s : Store) (subject : String) (error updated retirement : Val)
    (input : s 2 = .str subject)
    (actual : invoke image elapsed (s 55) (s 37) subject validationFuel =
      some (.node "Err" [error],updated,retirement)) :
    Returns (install base image elapsed validationFuel) MatchRoute.coreCode 25 s
      (fun t => t 0 = .node "Err" [error] ∧ t 55 = .released ∧ t 37 = .released ∧ t 6 = .released ∧
        t 73 = afterOwners (MatchRoute.record (s 73) 55 updated) (s 37) (s 6) ∧
        t 70 = s 70 ∧ t 74 = s 74 ∧ t 94 = s 94 ∧ t 95 = appendRetirement (s 95) retirement) := by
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

end RegexRel.OneReader.MatchValidatorTail
