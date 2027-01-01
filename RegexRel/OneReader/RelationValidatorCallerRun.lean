import RegexRel.OneReader.RelationValidatorCallerWorld

namespace RegexRel.OneReader.RelationValidatorCaller

/-- Invoke an actual captured caller at its validation boundary. These
are suffix runners, not claims that the outer frontend reached the
boundary. The whole caller body/lowering and validator gate are checked. -/
def runBinary (image : Array String) (base : World) (elapsed bf ef : Nat)
    (fuel : Nat) (s : Store) : Option Store := do
  guard (binaryTailCheck image)
  let code ← compile binaryCapture.text
  run (install base image elapsed bf ef) code fuel 48 s

def runEmpty (image : Array String) (base : World) (elapsed bf ef : Nat)
    (fuel : Nat) (s : Store) : Option Store := do
  guard (emptyTailCheck image)
  let code ← compile emptyCapture.text
  run (install base image elapsed bf ef) code fuel 25 s

theorem runBinary_returns {image base elapsed bf ef s P} (gate : binaryTailCheck image = true)
    (ret : Returns (install base image elapsed bf ef) binaryCode 48 s P) :
    ∃ fuel t, P t ∧ ∀ k, runBinary image base elapsed bf ef (fuel+k) s = some t := by
  obtain ⟨fuel,t,post,runs⟩ := ret
  have compiled : compile binaryCapture.text = some binaryCode :=
    ReportHelpers.CheckedBody.compiled (Bool.and_eq_true_iff.mp gate).1
  exact ⟨fuel,t,post,fun k => by simp [runBinary,guard,gate,compiled,runs k]⟩

theorem runEmpty_returns {image base elapsed bf ef s P} (gate : emptyTailCheck image = true)
    (ret : Returns (install base image elapsed bf ef) emptyCode 25 s P) :
    ∃ fuel t, P t ∧ ∀ k, runEmpty image base elapsed bf ef (fuel+k) s = some t := by
  obtain ⟨fuel,t,post,runs⟩ := ret
  have compiled : compile emptyCapture.text = some emptyCode :=
    ReportHelpers.CheckedBody.compiled (Bool.and_eq_true_iff.mp gate).1
  exact ⟨fuel,t,post,fun k => by simp [runEmpty,guard,gate,compiled,runs k]⟩

theorem binary_gate_denied {image base elapsed bf ef s fuel} (gate : binaryTailCheck image = false) :
    runBinary image base elapsed bf ef fuel s = none := by simp [runBinary,guard,gate]

theorem empty_gate_denied {image base elapsed bf ef s fuel} (gate : emptyTailCheck image = false) :
    runEmpty image base elapsed bf ef fuel s = none := by simp [runEmpty,guard,gate]

/-- Journal-complete observation predicate for the caller's actual return
state. Error's report drop is before all original owner drops. -/
def binaryPost (s t : Store) (ret : Val × Val × Val) : Prop :=
  let (status,updated,retired) := ret
  let common :=
    t 76 = .released ∧ t 74 = .released ∧ t 34 = .released ∧ t 19 = .released ∧
    t validationJournal = appendRetirement (s validationJournal) retired ∧
    t reportJournal = s reportJournal ∧ t workerJournal = s workerJournal ∧
    t 1 = s 1 ∧ t 4 = s 4
  match status with
  | .node "Ok" [.node "()" []] =>
    t 0 = .node "Ok" [updated] ∧ t callerJournal = afterBinaryOwners s (s callerJournal) ∧ common
  | .node "Err" [error] =>
    t 0 = .node "Err" [error] ∧ t 95 = .released ∧
      t callerJournal = afterBinaryOwners s (record (s callerJournal) 95 updated) ∧ common
  | _ => False

def emptyPost (s t : Store) (ret : Val × Val × Val) : Prop :=
  let (status,updated,retired) := ret
  let common :=
    t 36 = .released ∧ t 5 = .released ∧
    t validationJournal = appendRetirement (s validationJournal) retired ∧
    t reportJournal = s reportJournal ∧ t workerJournal = s workerJournal ∧
    t 1 = s 1 ∧ t 2 = s 2
  match status with
  | .node "Ok" [.node "()" []] =>
    t 0 = .node "Ok" [updated] ∧ t callerJournal = afterEmptyOwners s (s callerJournal) ∧ common
  | .node "Err" [error] =>
    t 0 = .node "Err" [error] ∧ t 54 = .released ∧
      t callerJournal = afterEmptyOwners s (record (s callerJournal) 54 updated) ∧ common
  | _ => False

end RegexRel.OneReader.RelationValidatorCaller
