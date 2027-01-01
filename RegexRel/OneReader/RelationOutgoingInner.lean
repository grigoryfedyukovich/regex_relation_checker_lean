import RegexRel.OneReader.RelationOutgoing
import RegexRel.OneReader.MatchPathRun

namespace RegexRel.OneReader.RelationOutgoing
open RustNfaArena
open MatchSizeBuilderCalls (run_advance)
open BuilderLeaves (stateVal edgeVal)
set_option maxRecDepth 16000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false
def inner0 (g : Nfa) (id : Nat) : Store :=
  let s := innerFrame g id
  (((s.set 9 (.ref 20 [])).set 7 (.ref 20 [0])).set 8 (.nat id)).set 6 (.ref 20 [0,id])
def inner1 (g : Nfa) (id : Nat) : Store :=
  ((inner0 g id).set 5 (.ref 20 [0,id,1])).set 4 (.ref 20 [0,id,1])
def inner2 (g : Nfa) (id : Nat) : Store :=
  (inner1 g id).set 3 (.node "Iter" [.ref 20 [0,id,1]])
def inner3 (g : Nfa) (id : Nat) : Store :=
  (inner2 g id).set 0 (innerPlan id)

theorem inner0_step (g : Nfa) (id : Nat) (st : State) (found : g.states[id]? = some st) :
    advance world inner.code[0] (innerFrame g id) = some (1,inner0 g id) := by
  simp [advance,inner,innerFrame,inner0,base,BuilderEntry.encodeNfa,BuilderEntry.nfa,BuilderEntry.vec,
    BuilderLeaves.stateVal,BuilderLeaves.vec,found,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
    End.next,world,arg,assign,call,Store.set,closureName]

theorem inner1_step (g : Nfa) (id : Nat) :
    advance world inner.code[1] (inner0 g id) = some (2,inner1 g id) := rfl
theorem inner2_step (g : Nfa) (id : Nat) :
    advance world inner.code[2] (inner1 g id) = some (3,inner2 g id) := rfl
theorem inner3_step (g : Nfa) (id : Nat) :
    advance world inner.code[3] (inner2 g id) = some (4,inner3 g id) := rfl

theorem inner_exact {img : Array String} (ok : inner.check img = true) (g : Nfa) (id : Nat)
    (state : State) (found : g.states[id]? = some state) :
    inner.invoke img world (innerFrame g id) = some (innerPlan id) := by
  rw [inner.invoke_eq ok]
  change (run world inner.code 5 0 (innerFrame g id)).map (· 0) = _
  rw [run_advance (by rfl) (inner0_step g id state found) 4,
    run_advance (by rfl) (inner1_step g id) 3,
    run_advance (by rfl) (inner2_step g id) 2,
    run_advance (by rfl) (inner3_step g id) 1]
  rfl

end RegexRel.OneReader.RelationOutgoing
