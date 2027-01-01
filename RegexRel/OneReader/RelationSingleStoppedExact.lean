import RegexRel.OneReader.RelationSingleTerminalDrops
import RegexRel.OneReader.RelationSingleAttemptPath

/-! Exact native stopped suffixes from each reached terminal PC. The
shared checked stopped_result body consumes its own elapsed observation;
then the actual branch-specific destructor list runs to return. -/
namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key ProductQuery)
open RustNfaArena
open RustSearchInit (State)
open RelationSearchCapture (singleCode)
open MatchReport (RawResult)
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

structure SingleStoppedFrame (g : Nfa) (st : State (.single g))
    (old i : Nat) (log drops : List Val) (s : Store) : Prop where
  state : stateMatches g st s
  started : s 3 = .nat old
  cursor : s cursorSlot = .nat i
  clockLog : s clockSlot = .node "Clock" log
  dropLog : s dropSlot = .node "Drops" drops

def singleStoppedResult {g : Nfa} (arm : ProductStopArm) (svc : Services)
    (st : State (.single g)) (old i : Nat) : RawResult :=
  productStoppedRaw arm st.store.nodes.length st.generated (svc.now i-old)

/-- All four actual stopped arms, including head timeout vs expansion timeout
and the earlier candidate-key drop on a capacity failure. -/
theorem singleStopped_exact {img g svc st old i log drops s} (arm : ProductStopArm)
    (frame : SingleStoppedFrame g st old i log drops s)
    (gate : RelationStopped.body.check img = true) (mono : old ≤ svc.now i) :
    Returns (proofWorld img (.single g) svc) singleCode arm.singlePreparation s
      (TerminalReturn (singleStoppedResult arm svc st old i) (i+1) (log++[elapsedEvent old (svc.now i)])
        (drops++arm.singleDropSlots.map (directDrop s)) arm.singleDropSlots) := by
  obtain ⟨state,started,cursor,journal,drop⟩ := frame
  obtain ⟨nodes,keys,fifo,generated⟩ := state
  let t := arm.singlePrepared s st.store.nodes.length
  let u := arm.singleReported t st.store.nodes.length st.generated old (svc.now i) i log
  have statusT : t arm.singleStatusSlot = .node arm.tag [] := by
    cases arm <;> simp [t,ProductStopArm.singlePrepared,ProductStopArm.singleStatusSlot,ProductStopArm.singleRefSlot,ProductStopArm.singleLenSlot,Store.set]
  have countT : t arm.singleLenSlot = .nat st.store.nodes.length := by simp [t,ProductStopArm.singlePrepared,Store.set]
  have genT : t 19 = .nat st.generated := by
    cases arm <;> simp [t,ProductStopArm.singlePrepared,ProductStopArm.singleStatusSlot,ProductStopArm.singleRefSlot,ProductStopArm.singleLenSlot,Store.set,generated]
  have startT : t 3 = .nat old := by
    cases arm <;> simp [t,ProductStopArm.singlePrepared,ProductStopArm.singleStatusSlot,ProductStopArm.singleRefSlot,ProductStopArm.singleLenSlot,Store.set,started]
  change s 500 = .nat i at cursor
  change s 501 = .node "Clock" log at journal
  change s 502 = .node "Drops" drops at drop
  have curT : t cursorSlot = .nat i := by
    cases arm <;> simp [t,ProductStopArm.singlePrepared,ProductStopArm.singleStatusSlot,ProductStopArm.singleRefSlot,ProductStopArm.singleLenSlot,Store.set,cursorSlot,cursor]
  have logT : t clockSlot = .node "Clock" log := by
    cases arm <;> simp [t,ProductStopArm.singlePrepared,ProductStopArm.singleStatusSlot,ProductStopArm.singleRefSlot,ProductStopArm.singleLenSlot,Store.set,clockSlot,journal]
  have packU : u 0 = BaseReport.outcomeValue (singleStoppedResult arm svc st old i) := by
    simp [u,ProductStopArm.singleReported,singleStoppedResult,Store.set]
  have curU : u cursorSlot = .nat (i+1) := by simp [u,ProductStopArm.singleReported,terminalClock,Store.set,cursorSlot,clockSlot]
  have logU : u clockSlot = .node "Clock" (log++[elapsedEvent old (svc.now i)]) := by
    simp [u,ProductStopArm.singleReported,terminalClock,Store.set,cursorSlot,clockSlot]
  have dropU : u dropSlot = .node "Drops" drops := by
    cases arm <;> simp [u,t,ProductStopArm.singleReported,ProductStopArm.singlePrepared,terminalClock,ProductStopArm.singleStatusSlot,ProductStopArm.singleRefSlot,ProductStopArm.singleLenSlot,ProductStopArm.singleGenSlot,
      Store.set,cursorSlot,clockSlot,dropSlot,drop]
  have vals : arm.singleDropSlots.map (directDrop u) = arm.singleDropSlots.map (directDrop s) := by
    cases arm <;> simp [u,t,directDrop,ProductStopArm.singleReported,ProductStopArm.singlePrepared,terminalClock,ProductStopArm.singleDropSlots,
      ProductStopArm.singleStatusSlot,ProductStopArm.singleRefSlot,ProductStopArm.singleLenSlot,ProductStopArm.singleGenSlot,Store.set,cursorSlot,clockSlot,dropSlot]
  have away := arm.singleDropAway
  have tail := terminalReturn_exact (img:=img) (q:=.single g) (svc:=svc) arm.singleDropRoute arm.singleDropDistinct
    away.1 away.2.1 away.2.2.1 away.2.2.2 packU curU logU dropU
  rw [vals] at tail
  have found1 : singleCode[arm.singlePreparation]? = some (singleCode[arm.singlePreparation]'(arm.singlePreparation_lt)) := by cases arm <;> rfl
  have found2 : singleCode[arm.singleCallPc]? = some (singleCode[arm.singleCallPc]'(arm.singleCallPc_lt)) := by cases arm <;> rfl
  have live1 : (singleCode[arm.singlePreparation]'(arm.singlePreparation_lt)).last ≠ .ret := by cases arm <;> decide
  have live2 : (singleCode[arm.singleCallPc]'(arm.singleCallPc_lt)).last ≠ .ret := by cases arm <;> decide
  apply Returns.back found1 live1 (singleStopPrepare arm st.store nodes)
  apply Returns.back found2 live2 (singleStopResult arm gate statusT countT genT startT curT logT mono)
  exact tail

end RegexRel.OneReader.RelationSearch
