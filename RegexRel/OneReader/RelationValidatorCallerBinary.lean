import RegexRel.OneReader.RelationValidatorCallerWorld

/-! Exact continuation of the pinned binary caller from bb48, using its
original forward graphs _74/_76 and report _95. The success path releases
right graph, left graph, right expression, left expression in that order.
The error path releases the updated report before the same four owners. -/
namespace RegexRel.OneReader.RelationValidatorCaller

open RelationValidator (invokeBinary queryValue okValue)
open RustSearchMachine (ProductQuery)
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

theorem binary_success_returns (base : World) (image : Array String) (elapsed bf ef : Nat)
    (ok : TailE3 base) (s : Store) (q : ProductQuery) (updated retired : Val)
    (query : s 1 = queryValue q)
    (actual : invokeBinary image elapsed (s 95) (s 74) (s 76) q bf =
      some (okValue,updated,retired)) :
    Returns (install base image elapsed bf ef) binaryCode 48 s (fun t =>
      t 0 = .node "Ok" [updated] ∧ t 76 = .released ∧ t 74 = .released ∧
      t 34 = .released ∧ t 19 = .released ∧
      t callerJournal = afterBinaryOwners s (s callerJournal) ∧
      t validationJournal = appendRetirement (s validationJournal) retired ∧
      t reportJournal = s reportJournal ∧ t workerJournal = s workerJournal ∧
      t 1 = s 1 ∧ t 4 = s 4) := by
  have e3 := installE3 ok image elapsed bf ef
  go [install,RelationValidator.queryModel_exact,query,actual]
  go [e3.tryOk,okValue]
  go [e3.continueTag]
  go [e3.dropOwner]
  go [e3.dropOwner]
  go [e3.dropOwner]
  go [e3.dropOwner]
  refine Returns.done rfl rfl rfl ?_
  simp [afterBinaryOwners,callerJournal,validationJournal,reportJournal,workerJournal]

theorem binary_error_returns (base : World) (image : Array String) (elapsed bf ef : Nat)
    (ok : TailE3 base) (s : Store) (q : ProductQuery) (error updated retired : Val)
    (query : s 1 = queryValue q)
    (actual : invokeBinary image elapsed (s 95) (s 74) (s 76) q bf =
      some (.node "Err" [error],updated,retired)) :
    Returns (install base image elapsed bf ef) binaryCode 48 s (fun t =>
      t 0 = .node "Err" [error] ∧ t 95 = .released ∧ t 76 = .released ∧ t 74 = .released ∧
      t 34 = .released ∧ t 19 = .released ∧
      t callerJournal = afterBinaryOwners s (record (s callerJournal) 95 updated) ∧
      t validationJournal = appendRetirement (s validationJournal) retired ∧
      t reportJournal = s reportJournal ∧ t workerJournal = s workerJournal ∧
      t 1 = s 1 ∧ t 4 = s 4) := by
  have e3 := installE3 ok image elapsed bf ef
  go [install,RelationValidator.queryModel_exact,query,actual]
  go [e3.tryErr]
  go [e3.breakTag]
  go [e3.fromResidual]
  go [e3.dropOwner]
  go [e3.dropOwner]
  go [e3.dropOwner]
  go [e3.dropOwner]
  go [e3.dropOwner]
  refine Returns.done rfl rfl rfl ?_
  simp [afterBinaryOwners,callerJournal,validationJournal,reportJournal,workerJournal]

theorem binary_denied_tail (base : World) (image : Array String) (elapsed bf ef : Nat)
    (s : Store) (q : ProductQuery) (query : s 1 = queryValue q)
    (denied : invokeBinary image elapsed (s 95) (s 74) (s 76) q bf = none) (fuel : Nat) :
    run (install base image elapsed bf ef) binaryCode (fuel+1) 48 s = none := by
  simp [run,binaryCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    install,query,RelationValidator.queryModel_exact,denied]

end RegexRel.OneReader.RelationValidatorCaller
