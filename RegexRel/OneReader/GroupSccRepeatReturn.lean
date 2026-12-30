import RegexRel.OneReader.GroupSccRepeatFastSteps
import RegexRel.OneReader.GroupSccCompose

namespace RegexRel.OneReader.ParserGroup
open RustParserStream
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

/-- Atom failure propagates before any expression is acquired. -/
theorem repeatAtomError (img : Array String) (invoke : Invoke) (brace : BraceCall)
    (owner final error : Val)
    (call : invoke .atom owner = some (.node "Err" [error],final)) :
    Returns (repeatWorld img invoke brace) code54657 0 (frame owner)
      (fun t => t 0 = .node "Err" [error] ∧ t parserOwner = final ∧ t 88 = .bool false) := by
  rqFast rqAt0 [rqBb0,call]
  rqFast rqAt1 [rqBb1]
  rqFast rqAt2 [rqBb2]
  rqFast rqAt5 [rqBb5]
  rqFast rqAt58 [rqBb58]
  refine Returns.done rqAt59 rfl rfl ?_
  simp [Store.set,parserOwner,frame]

/-- Braced-parser failure is converted and the already-acquired expression
is explicitly dropped. -/
theorem repeatBraceError (img : Array String) (invoke : Invoke) (brace : BraceCall)
    (owner next final kind error : Val) (lo hi off : Nat)
    (atomCall : invoke .atom owner = some (.node "Ok" [expr kind lo hi],next))
    (peekCall : invoke .peek next = some (Cursor.result (some ⟨off,'{'⟩),next))
    (failed : brace next = some (.node "Err" [error],final)) :
    Returns (repeatWorld img invoke brace) code54657 0 (frame owner)
      (fun t => t 0 = .node "Err" [error] ∧ t parserOwner = final ∧ t 2 = .released ∧ t 88 = .bool false) := by
  rqFast rqAt0 [rqBb0,atomCall]
  rqFast rqAt1 [rqBb1]
  rqFast rqAt2 [rqBb2]
  rqFast rqAt4 [rqBb4,peekCall]
  rqFast rqAt6 [rqBb6]
  rqFast rqAt7 [rqBb7]
  rqFast rqAt10 [rqBb10,failed]
  rqFast rqAt20 [rqBb20]
  rqFast rqAt21 [rqBb21]
  rqFast rqAt23 [rqBb23]
  rqFast rqAt61 [rqBb61]
  rqFast rqAt60 [rqBb60,service]
  rqFast rqAt58 [rqBb58]
  refine Returns.done rqAt59 rfl rfl ?_
  simp [Store.set,parserOwner,frame]

/-- No-quantifier path in the same extended checked world (no assumption
about the unused braced callback). -/
theorem repeatPlainExtended (img : Array String) (invoke : Invoke) (brace : BraceCall)
    (owner next child : Val) (look : Option Entry) (plain : NoQuantifierLook look)
    (atomCall : invoke .atom owner = some (.node "Ok" [child],next))
    (peekCall : invoke .peek next = some (Cursor.result look,next)) :
    Returns (repeatWorld img invoke brace) code54657 0 (frame owner)
      (fun t => t 0 = .node "Ok" [child] ∧ t parserOwner = next ∧ t 88 = .bool false) := by
  rqFast rqAt0 [rqBb0,atomCall]
  rqFast rqAt1 [rqBb1]
  rqFast rqAt2 [rqBb2]
  rqFast rqAt4 [rqBb4,peekCall]
  cases look with
  | none =>
    rqFast rqAt6 [rqBb6]
    rqFast rqAt8 [rqBb8]
    rqFast rqAt61 [rqBb61]
    rqFast rqAt58 [rqBb58]
    refine Returns.done rqAt59 rfl rfl ?_
    simp [Store.set,parserOwner,frame]
  | some e =>
    obtain ⟨a,b,c,d⟩ := plain
    rqFast rqAt6 [rqBb6]
    rqFast rqAt7 [rqBb7,a,b,c,d]
    rqFast rqAt9 [rqBb9]
    rqFast rqAt61 [rqBb61]
    rqFast rqAt58 [rqBb58]
    refine Returns.done rqAt59 rfl rfl ?_
    simp [Store.set,parserOwner,frame]

theorem repeatCheckedRun {img invoke brace owner value final}
    (gate : repeatGate img = true)
    (proof : Returns (repeatWorld img invoke brace) code54657 0 (frame owner)
      (fun t => t 0 = value ∧ t parserOwner = final)) :
    ∃ n, ∀ extra, checkedRepeat img invoke brace (n+extra) owner = some (value,final) := by
  obtain ⟨fuel,t,h,run⟩ := proof
  refine ⟨fuel,fun extra => ?_⟩
  have ready := repeatReady gate
  have lowered := (Bool.and_eq_true_iff.mp ready.group).2
  simp only [exactLowering,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,
    decide_eq_true_eq] at lowered
  have lowering : ParserGroupCode.repeatBody.lower = some code54657 := lowered.2.2.1
  unfold checkedRepeat
  rw [gate,lowering]
  simp [run extra,h.1,h.2]

end RegexRel.OneReader.ParserGroup
