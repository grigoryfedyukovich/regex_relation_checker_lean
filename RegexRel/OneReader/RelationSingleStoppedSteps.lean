import RegexRel.OneReader.RelationProductStoppedSteps
import RegexRel.OneReader.RelationSingleAttemptBase

/-! Four reached native stopped branches share the same two exact instruction
forms. Each form is checked against its actual captured singleton block.
The branch kind selects timeout, state limit or exhaustion only. -/
namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key ProductQuery)
open RustNfaArena
open RustSearchInit (State)
open RelationSearchCapture (singleCode)
open MatchReport (RawResult)
set_option maxRecDepth 16000
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false

def ProductStopArm.singlePreparation : ProductStopArm → Nat
  | .headTimeout => 15 | .expansionTimeout => 46 | .stateLimit => 58 | .exhausted => 65
def ProductStopArm.singleCallPc : ProductStopArm → Nat
  | .headTimeout => 16 | .expansionTimeout => 47 | .stateLimit => 59 | .exhausted => 66
def ProductStopArm.singleDropPc : ProductStopArm → Nat
  | .headTimeout => 72 | .expansionTimeout => 70 | .stateLimit => 60 | .exhausted => 67
def ProductStopArm.singleStatusSlot : ProductStopArm → Nat
  | .headTimeout => 29 | .expansionTimeout => 78 | .stateLimit => 97 | .exhausted => 111
def ProductStopArm.singleRefSlot : ProductStopArm → Nat
  | .headTimeout => 31 | .expansionTimeout => 80 | .stateLimit => 99 | .exhausted => 113
def ProductStopArm.singleLenSlot : ProductStopArm → Nat
  | .headTimeout => 30 | .expansionTimeout => 79 | .stateLimit => 98 | .exhausted => 112
def ProductStopArm.singleGenSlot : ProductStopArm → Nat
  | .headTimeout => 32 | .expansionTimeout => 81 | .stateLimit => 100 | .exhausted => 114
def ProductStopArm.singleDropSlots : ProductStopArm → List Nat
  | .headTimeout | .exhausted => [17,14,8]
  | .expansionTimeout => [68,58,17,14,8]
  | .stateLimit => [83,68,58,17,14,8]

def ProductStopArm.singlePrepareCode (arm : ProductStopArm) : Code :=
  ⟨[(⟨arm.singleStatusSlot,[]⟩,.make arm.tag []),(⟨arm.singleRefSlot,[]⟩,.ref ⟨8,[]⟩)],
    .call ⟨arm.singleLenSlot,[]⟩ "Vec::<analysis::SearchNode<SubsetKey>>::len" [.at ⟨arm.singleRefSlot,[]⟩] arm.singleCallPc⟩
def ProductStopArm.singleResultCode (arm : ProductStopArm) : Code :=
  ⟨[(⟨arm.singleGenSlot,[]⟩,.use (.at ⟨19,[]⟩))],.call ⟨0,[]⟩ "analysis::stopped_result"
    [.at ⟨arm.singleStatusSlot,[]⟩,.at ⟨arm.singleLenSlot,[]⟩,.at ⟨arm.singleGenSlot,[]⟩,.at ⟨3,[]⟩] arm.singleDropPc⟩

theorem ProductStopArm.singlePreparation_lt (arm : ProductStopArm) : arm.singlePreparation < singleCode.length := by cases arm <;> decide

theorem ProductStopArm.singleCallPc_lt (arm : ProductStopArm) : arm.singleCallPc < singleCode.length := by cases arm <;> decide

theorem ProductStopArm.singlePrepare_exact (arm : ProductStopArm) : singleCode[arm.singlePreparation]'(arm.singlePreparation_lt) = arm.singlePrepareCode := by cases arm <;> rfl

theorem ProductStopArm.singleResult_exact (arm : ProductStopArm) : singleCode[arm.singleCallPc]'(arm.singleCallPc_lt) = arm.singleResultCode := by cases arm <;> rfl

def ProductStopArm.singlePrepared (arm : ProductStopArm) (s : Store) (vis : Nat) : Store :=
  ((s.set arm.singleStatusSlot (.node arm.tag [])).set arm.singleRefSlot (.ref 8 [])).set arm.singleLenSlot (.nat vis)

theorem singleStopPrepare {img g svc s} (arm : ProductStopArm) (st : RustSearchStorage.Store (.single g))
    (nodes : s 8 = actualNodes (.single g) st) :
    advance (proofWorld img (.single g) svc) (singleCode[arm.singlePreparation]'(arm.singlePreparation_lt)) s = some (arm.singleCallPc,arm.singlePrepared s st.nodes.length) := by
  rw [arm.singlePrepare_exact]
  let t := (s.set arm.singleStatusSlot (.node arm.tag [])).set arm.singleRefSlot (.ref 8 [])
  have n1 : 8 ≠ arm.singleStatusSlot := by cases arm <;> decide
  have n2 : 8 ≠ arm.singleRefSlot := by cases arm <;> decide
  have read : deref t (.ref 8 []) = some (RelationActualNodes.nodesVal (RelationKeys.encode (.single g)) st) := by
    simp [t,deref,sub,Store.set,nodes,actualNodes,n1,n2]
  have called : (proofWorld img (.single g) svc).call "Vec::<analysis::SearchNode<SubsetKey>>::len" [.ref 8 []] t =
      some (.nat st.nodes.length,t) := terminalNodesLength st read
  have assigned : assignAll (proofWorld img (.single g) svc) s arm.singlePrepareCode.body = some t := by
    simp [ProductStopArm.singlePrepareCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t]
  rw [advance,assigned]
  have ref : t arm.singleRefSlot = .ref 8 [] := by simp [t,Store.set]
  simp [ProductStopArm.singlePrepareCode,End.next,Arg.eval,load,locate,walk,sub,store,put,ref,called,ProductStopArm.singlePrepared,t]

def ProductStopArm.singleReported (arm : ProductStopArm) (s : Store) (vis gen old current i : Nat) (log : List Val) : Store :=
  (terminalClock (s.set arm.singleGenSlot (.nat gen)) i log (elapsedEvent old current)).set 0
    (BaseReport.outcomeValue (productStoppedRaw arm vis gen (current-old)))

theorem singleStopResult {img g svc s vis gen old i log} (arm : ProductStopArm) (gate : RelationStopped.body.check img = true)
    (status : s arm.singleStatusSlot = .node arm.tag []) (count : s arm.singleLenSlot = .nat vis)
    (generated : s 19 = .nat gen) (started : s 3 = .nat old) (cursor : s cursorSlot = .nat i)
    (journal : s clockSlot = .node "Clock" log) (mono : old ≤ svc.now i) :
    advance (proofWorld img (.single g) svc) (singleCode[arm.singleCallPc]'(arm.singleCallPc_lt)) s =
      some (arm.singleDropPc,arm.singleReported s vis gen old (svc.now i) i log) := by
  rw [arm.singleResult_exact]
  let t := s.set arm.singleGenSlot (.nat gen)
  have n1 : arm.singleStatusSlot ≠ arm.singleGenSlot := by cases arm <;> decide
  have n2 : arm.singleLenSlot ≠ arm.singleGenSlot := by cases arm <;> decide
  have n3 : 3 ≠ arm.singleGenSlot := by cases arm <;> decide
  have n4 : cursorSlot ≠ arm.singleGenSlot := by cases arm <;> decide
  have n5 : clockSlot ≠ arm.singleGenSlot := by cases arm <;> decide
  have c : t cursorSlot = .nat i := by simp [t,Store.set,n4,cursor]
  have j : t clockSlot = .node "Clock" log := by simp [t,Store.set,n5,journal]
  have called := terminalStoppedCall (img:=img) (q:=.single g) (status:=.node arm.tag []) (vis:=vis) (gen:=gen) gate c j mono
  have assigned : assignAll (proofWorld img (.single g) svc) s arm.singleResultCode.body = some t := by
    simp [ProductStopArm.singleResultCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t,generated]
  rw [advance,assigned]
  have a : t arm.singleStatusSlot = .node arm.tag [] := by simp [t,Store.set,n1,status]
  have b : t arm.singleLenSlot = .nat vis := by simp [t,Store.set,n2,count]
  have d : t arm.singleGenSlot = .nat gen := by simp [t,Store.set]
  have e : t 3 = .nat old := by simp [t,Store.set,n3,started]
  have out : RelationStopped.expected (.node arm.tag []) vis gen (svc.now i-old) =
      BaseReport.outcomeValue (productStoppedRaw arm vis gen (svc.now i-old)) := by cases arm <;> rfl
  simp [ProductStopArm.singleResultCode,End.next,Arg.eval,load,locate,walk,sub,store,put,a,b,d,e,called,out,ProductStopArm.singleReported,t]

end RegexRel.OneReader.RelationSearch
