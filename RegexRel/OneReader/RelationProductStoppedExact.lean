import RegexRel.OneReader.RelationProductTerminalDrops

/-! Exact native stopped suffixes from each reached terminal PC. The
shared checked stopped_result body consumes its own elapsed observation;
then the actual branch-specific destructor list runs to return. -/
namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key ProductQuery)
open RustNfaArena
open RustSearchInit (State)
open RelationSearchCapture (productCode)
open MatchReport (RawResult)
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

structure ProductStoppedFrame (k : ProductQuery) (l r : Nfa) (st : State (.product k l r))
    (old i : Nat) (log drops : List Val) (s : Store) : Prop where
  state : pStateMatches k l r st s
  started : s 5 = .nat old
  cursor : s cursorSlot = .nat i
  clockLog : s clockSlot = .node "Clock" log
  dropLog : s dropSlot = .node "Drops" drops

def productStoppedResult {k : ProductQuery} {l r : Nfa} (arm : ProductStopArm) (svc : Services)
    (st : State (.product k l r)) (old i : Nat) : RawResult :=
  productStoppedRaw arm st.store.nodes.length st.generated (svc.now i-old)

/-- All four actual stopped arms, including head timeout vs expansion timeout
and the earlier candidate-key drop on a capacity failure. -/
theorem productStopped_exact {img k l r svc st old i log drops s} (arm : ProductStopArm)
    (frame : ProductStoppedFrame k l r st old i log drops s)
    (gate : RelationStopped.body.check img = true) (mono : old ≤ svc.now i) :
    Returns (proofWorld img (.product k l r) svc) productCode arm.preparation s
      (TerminalReturn (productStoppedResult arm svc st old i) (i+1) (log++[elapsedEvent old (svc.now i)])
        (drops++arm.dropSlots.map (directDrop s)) arm.dropSlots) := by
  obtain ⟨state,started,cursor,journal,drop⟩ := frame
  obtain ⟨nodes,keys,fifo,generated⟩ := state
  let t := arm.prepared s st.store.nodes.length
  let u := arm.reported t st.store.nodes.length st.generated old (svc.now i) i log
  have statusT : t arm.statusSlot = .node arm.tag [] := by
    cases arm <;> simp [t,ProductStopArm.prepared,ProductStopArm.statusSlot,ProductStopArm.refSlot,ProductStopArm.lenSlot,Store.set]
  have countT : t arm.lenSlot = .nat st.store.nodes.length := by simp [t,ProductStopArm.prepared,Store.set]
  have genT : t 22 = .nat st.generated := by
    cases arm <;> simp [t,ProductStopArm.prepared,ProductStopArm.statusSlot,ProductStopArm.refSlot,ProductStopArm.lenSlot,Store.set,generated]
  have startT : t 5 = .nat old := by
    cases arm <;> simp [t,ProductStopArm.prepared,ProductStopArm.statusSlot,ProductStopArm.refSlot,ProductStopArm.lenSlot,Store.set,started]
  change s 500 = .nat i at cursor
  change s 501 = .node "Clock" log at journal
  change s 502 = .node "Drops" drops at drop
  have curT : t cursorSlot = .nat i := by
    cases arm <;> simp [t,ProductStopArm.prepared,ProductStopArm.statusSlot,ProductStopArm.refSlot,ProductStopArm.lenSlot,Store.set,cursorSlot,cursor]
  have logT : t clockSlot = .node "Clock" log := by
    cases arm <;> simp [t,ProductStopArm.prepared,ProductStopArm.statusSlot,ProductStopArm.refSlot,ProductStopArm.lenSlot,Store.set,clockSlot,journal]
  have packU : u 0 = BaseReport.outcomeValue (productStoppedResult arm svc st old i) := by
    simp [u,ProductStopArm.reported,productStoppedResult,Store.set]
  have curU : u cursorSlot = .nat (i+1) := by simp [u,ProductStopArm.reported,terminalClock,Store.set,cursorSlot,clockSlot]
  have logU : u clockSlot = .node "Clock" (log++[elapsedEvent old (svc.now i)]) := by
    simp [u,ProductStopArm.reported,terminalClock,Store.set,cursorSlot,clockSlot]
  have dropU : u dropSlot = .node "Drops" drops := by
    cases arm <;> simp [u,t,ProductStopArm.reported,ProductStopArm.prepared,terminalClock,ProductStopArm.statusSlot,ProductStopArm.refSlot,ProductStopArm.lenSlot,ProductStopArm.genSlot,
      Store.set,cursorSlot,clockSlot,dropSlot,drop]
  have vals : arm.dropSlots.map (directDrop u) = arm.dropSlots.map (directDrop s) := by
    cases arm <;> simp [u,t,directDrop,ProductStopArm.reported,ProductStopArm.prepared,terminalClock,ProductStopArm.dropSlots,
      ProductStopArm.statusSlot,ProductStopArm.refSlot,ProductStopArm.lenSlot,ProductStopArm.genSlot,Store.set,cursorSlot,clockSlot,dropSlot]
  have away := arm.dropAway
  have tail := terminalReturn_exact (img:=img) (q:=.product k l r) (svc:=svc) arm.dropRoute arm.dropDistinct
    away.1 away.2.1 away.2.2.1 away.2.2.2 packU curU logU dropU
  rw [vals] at tail
  have found1 : productCode[arm.preparation]? = some (productCode[arm.preparation]'(arm.preparation_lt)) := by cases arm <;> rfl
  have found2 : productCode[arm.callPc]? = some (productCode[arm.callPc]'(arm.callPc_lt)) := by cases arm <;> rfl
  have live1 : (productCode[arm.preparation]'(arm.preparation_lt)).last ≠ .ret := by cases arm <;> decide
  have live2 : (productCode[arm.callPc]'(arm.callPc_lt)).last ≠ .ret := by cases arm <;> decide
  apply Returns.back found1 live1 (productStopPrepare arm st.store nodes)
  apply Returns.back found2 live2 (productStopResult arm gate statusT countT genT startT curT logT mono)
  exact tail

end RegexRel.OneReader.RelationSearch
