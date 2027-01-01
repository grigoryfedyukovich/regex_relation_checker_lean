import RegexRel.OneReader.RelationValidatorCallerWorld

/-! Exact continuation of the pinned unary caller from bb25, resolving the
actual report _54 and graph _36. Error drops report then graph and
expression; success drops just graph and expression. -/
namespace RegexRel.OneReader.RelationValidatorCaller

open RelationValidator (invokeEmpty okValue)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

@[local simp] private theorem setSame (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
@[local simp] private theorem setOther (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) :
    s.set k v j = s j := by simp [Store.set,ne]

local macro "go" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Returns.back rfl (by simp) (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
      dropArgs,finishDrop,truth,callerJournal,validationJournal,reportJournal,workerJournal,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_))

theorem empty_success_returns (base : World) (image : Array String) (elapsed bf ef : Nat)
    (ok : TailE3 base) (s : Store) (updated retired : Val)
    (actual : invokeEmpty image elapsed (s 54) (s 36) ef =
      some (okValue,updated,retired)) :
    Returns (install base image elapsed bf ef) emptyCode 25 s (fun t =>
      t 0 = .node "Ok" [updated] ∧ t 36 = .released ∧ t 5 = .released ∧
      t callerJournal = afterEmptyOwners s (s callerJournal) ∧
      t validationJournal = appendRetirement (s validationJournal) retired ∧
      t reportJournal = s reportJournal ∧ t workerJournal = s workerJournal ∧
      t 1 = s 1 ∧ t 2 = s 2) := by
  have e3 := installE3 ok image elapsed bf ef
  go [install,actual]
  go [e3.tryOk,okValue]
  go [e3.continueTag]
  go [e3.dropOwner]
  go [e3.dropOwner]
  refine Returns.done rfl rfl rfl ?_
  simp [afterEmptyOwners,callerJournal,validationJournal,reportJournal,workerJournal]

theorem empty_error_returns (base : World) (image : Array String) (elapsed bf ef : Nat)
    (ok : TailE3 base) (s : Store) (error updated retired : Val)
    (actual : invokeEmpty image elapsed (s 54) (s 36) ef =
      some (.node "Err" [error],updated,retired)) :
    Returns (install base image elapsed bf ef) emptyCode 25 s (fun t =>
      t 0 = .node "Err" [error] ∧ t 54 = .released ∧ t 36 = .released ∧ t 5 = .released ∧
      t callerJournal = afterEmptyOwners s (record (s callerJournal) 54 updated) ∧
      t validationJournal = appendRetirement (s validationJournal) retired ∧
      t reportJournal = s reportJournal ∧ t workerJournal = s workerJournal ∧
      t 1 = s 1 ∧ t 2 = s 2) := by
  have e3 := installE3 ok image elapsed bf ef
  go [install,actual]
  go [e3.tryErr]
  go [e3.breakTag]
  go [e3.fromResidual]
  go [e3.dropOwner]
  go [e3.dropOwner]
  go [e3.dropOwner]
  refine Returns.done rfl rfl rfl ?_
  simp [afterEmptyOwners,callerJournal,validationJournal,reportJournal,workerJournal]

theorem empty_denied_tail (base : World) (image : Array String) (elapsed bf ef : Nat)
    (s : Store) (denied : invokeEmpty image elapsed (s 54) (s 36) ef = none) (fuel : Nat) :
    run (install base image elapsed bf ef) emptyCode (fuel+1) 25 s = none := by
  simp [run,emptyCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,install,denied]

end RegexRel.OneReader.RelationValidatorCaller
