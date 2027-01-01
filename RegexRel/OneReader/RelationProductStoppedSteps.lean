import RegexRel.OneReader.RelationTerminalNodes
import RegexRel.OneReader.RelationDispatchProductAttemptPath

/-! Four reached native stopped branches share the same two exact instruction
forms. Each form is checked against its actual captured product block.
The branch kind selects timeout, state limit or exhaustion only. -/
namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key ProductQuery)
open RustNfaArena
open RustSearchInit (State)
open RelationSearchCapture (productCode)
open MatchReport (RawResult)
set_option maxRecDepth 16000
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false

inductive ProductStopArm where
  | headTimeout | expansionTimeout | stateLimit | exhausted
  deriving DecidableEq, Repr

def ProductStopArm.preparation : ProductStopArm → Nat
  | .headTimeout => 16 | .expansionTimeout => 55 | .stateLimit => 70 | .exhausted => 77
def ProductStopArm.callPc : ProductStopArm → Nat
  | .headTimeout => 17 | .expansionTimeout => 56 | .stateLimit => 71 | .exhausted => 78
def ProductStopArm.dropPc : ProductStopArm → Nat
  | .headTimeout => 84 | .expansionTimeout => 82 | .stateLimit => 72 | .exhausted => 79
def ProductStopArm.statusSlot : ProductStopArm → Nat
  | .headTimeout => 32 | .expansionTimeout => 94 | .stateLimit => 118 | .exhausted => 132
def ProductStopArm.refSlot : ProductStopArm → Nat
  | .headTimeout => 34 | .expansionTimeout => 96 | .stateLimit => 120 | .exhausted => 134
def ProductStopArm.lenSlot : ProductStopArm → Nat
  | .headTimeout => 33 | .expansionTimeout => 95 | .stateLimit => 119 | .exhausted => 133
def ProductStopArm.genSlot : ProductStopArm → Nat
  | .headTimeout => 35 | .expansionTimeout => 97 | .stateLimit => 121 | .exhausted => 135
def ProductStopArm.tag : ProductStopArm → String
  | .headTimeout | .expansionTimeout => "Timeout"
  | .stateLimit => "StateLimit" | .exhausted => "Exhausted"
def ProductStopArm.status : ProductStopArm → MatchReport.Code
  | .headTimeout | .expansionTimeout => .timeout | .stateLimit => .limit | .exhausted => .exhausted
def ProductStopArm.dropSlots : ProductStopArm → List Nat
  | .headTimeout | .exhausted => [20,17,11]
  | .expansionTimeout => [84,68,20,17,11]
  | .stateLimit => [99,84,68,20,17,11]

def ProductStopArm.prepareCode (arm : ProductStopArm) : Code :=
  ⟨[(⟨arm.statusSlot,[]⟩,.make arm.tag []),(⟨arm.refSlot,[]⟩,.ref ⟨11,[]⟩)],
    .call ⟨arm.lenSlot,[]⟩ "Vec::<analysis::SearchNode<analysis::ProductKey>>::len" [.at ⟨arm.refSlot,[]⟩] arm.callPc⟩
def ProductStopArm.resultCode (arm : ProductStopArm) : Code :=
  ⟨[(⟨arm.genSlot,[]⟩,.use (.at ⟨22,[]⟩))],.call ⟨0,[]⟩ "analysis::stopped_result"
    [.at ⟨arm.statusSlot,[]⟩,.at ⟨arm.lenSlot,[]⟩,.at ⟨arm.genSlot,[]⟩,.at ⟨5,[]⟩] arm.dropPc⟩

theorem ProductStopArm.preparation_lt (arm : ProductStopArm) : arm.preparation < productCode.length := by cases arm <;> decide

theorem ProductStopArm.callPc_lt (arm : ProductStopArm) : arm.callPc < productCode.length := by cases arm <;> decide

theorem ProductStopArm.prepare_exact (arm : ProductStopArm) : productCode[arm.preparation]'(arm.preparation_lt) = arm.prepareCode := by cases arm <;> rfl

theorem ProductStopArm.result_exact (arm : ProductStopArm) : productCode[arm.callPc]'(arm.callPc_lt) = arm.resultCode := by cases arm <;> rfl

def ProductStopArm.prepared (arm : ProductStopArm) (s : Store) (vis : Nat) : Store :=
  ((s.set arm.statusSlot (.node arm.tag [])).set arm.refSlot (.ref 11 [])).set arm.lenSlot (.nat vis)

theorem productStopPrepare {img k l r svc s} (arm : ProductStopArm) (st : RustSearchStorage.Store (.product k l r))
    (nodes : s 11 = productNodes (.product k l r) st) :
    advance (proofWorld img (.product k l r) svc) (productCode[arm.preparation]'(arm.preparation_lt)) s = some (arm.callPc,arm.prepared s st.nodes.length) := by
  rw [arm.prepare_exact]
  let t := (s.set arm.statusSlot (.node arm.tag [])).set arm.refSlot (.ref 11 [])
  have n1 : 11 ≠ arm.statusSlot := by cases arm <;> decide
  have n2 : 11 ≠ arm.refSlot := by cases arm <;> decide
  have read : deref t (.ref 11 []) = some (RelationActualNodes.nodesVal (RelationKeys.encode (.product k l r)) st) := by
    simp [t,deref,sub,Store.set,nodes,productNodes,n1,n2]
  have called : (proofWorld img (.product k l r) svc).call "Vec::<analysis::SearchNode<analysis::ProductKey>>::len" [.ref 11 []] t =
      some (.nat st.nodes.length,t) := terminalNodesLength st read
  have assigned : assignAll (proofWorld img (.product k l r) svc) s arm.prepareCode.body = some t := by
    simp [ProductStopArm.prepareCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t]
  rw [advance,assigned]
  have ref : t arm.refSlot = .ref 11 [] := by simp [t,Store.set]
  simp [ProductStopArm.prepareCode,End.next,Arg.eval,load,locate,walk,sub,store,put,ref,called,ProductStopArm.prepared,t]

def productStoppedRaw (arm : ProductStopArm) (vis gen elapsed : Nat) : RawResult :=
  ⟨arm.status,none,none,vis,gen,elapsed/1000000,0⟩

def ProductStopArm.reported (arm : ProductStopArm) (s : Store) (vis gen old current i : Nat) (log : List Val) : Store :=
  (terminalClock (s.set arm.genSlot (.nat gen)) i log (elapsedEvent old current)).set 0
    (BaseReport.outcomeValue (productStoppedRaw arm vis gen (current-old)))

theorem productStopResult {img k l r svc s vis gen old i log} (arm : ProductStopArm) (gate : RelationStopped.body.check img = true)
    (status : s arm.statusSlot = .node arm.tag []) (count : s arm.lenSlot = .nat vis)
    (generated : s 22 = .nat gen) (started : s 5 = .nat old) (cursor : s cursorSlot = .nat i)
    (journal : s clockSlot = .node "Clock" log) (mono : old ≤ svc.now i) :
    advance (proofWorld img (.product k l r) svc) (productCode[arm.callPc]'(arm.callPc_lt)) s =
      some (arm.dropPc,arm.reported s vis gen old (svc.now i) i log) := by
  rw [arm.result_exact]
  let t := s.set arm.genSlot (.nat gen)
  have n1 : arm.statusSlot ≠ arm.genSlot := by cases arm <;> decide
  have n2 : arm.lenSlot ≠ arm.genSlot := by cases arm <;> decide
  have n3 : 5 ≠ arm.genSlot := by cases arm <;> decide
  have n4 : cursorSlot ≠ arm.genSlot := by cases arm <;> decide
  have n5 : clockSlot ≠ arm.genSlot := by cases arm <;> decide
  have c : t cursorSlot = .nat i := by simp [t,Store.set,n4,cursor]
  have j : t clockSlot = .node "Clock" log := by simp [t,Store.set,n5,journal]
  have called := terminalStoppedCall (img:=img) (q:=.product k l r) (status:=.node arm.tag []) (vis:=vis) (gen:=gen) gate c j mono
  have assigned : assignAll (proofWorld img (.product k l r) svc) s arm.resultCode.body = some t := by
    simp [ProductStopArm.resultCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t,generated]
  rw [advance,assigned]
  have a : t arm.statusSlot = .node arm.tag [] := by simp [t,Store.set,n1,status]
  have b : t arm.lenSlot = .nat vis := by simp [t,Store.set,n2,count]
  have d : t arm.genSlot = .nat gen := by simp [t,Store.set]
  have e : t 5 = .nat old := by simp [t,Store.set,n3,started]
  have out : RelationStopped.expected (.node arm.tag []) vis gen (svc.now i-old) =
      BaseReport.outcomeValue (productStoppedRaw arm vis gen (svc.now i-old)) := by cases arm <;> rfl
  simp [ProductStopArm.resultCode,End.next,Arg.eval,load,locate,walk,sub,store,put,a,b,d,e,called,out,ProductStopArm.reported,t]

end RegexRel.OneReader.RelationSearch
