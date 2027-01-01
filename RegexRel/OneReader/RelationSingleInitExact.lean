import RegexRel.OneReader.RelationSingleInitBox
import RegexRel.OneReader.RelationSingleInitCollections

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key)
open RustNfaArena
open RustSearchInit (State rootStore)
open TimedWorker (graphReserve NfaChecks vec)
open RelationFrontend (Reaches)
open RelationSearchCapture (singleCode)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def singleRootState (g : Nfa) (key : List Nat) : State (.single g) := ⟨rootStore key,0,0⟩

structure SingleRootFrame (g : Nfa) (svc : Services) (cfg : Val) (ms : Nat) (key : List Nat) (s : Store) : Prop where
  state : stateMatches g (singleRootState g key) s
  graphRef : s 1 = .ref 505 []
  graph : s 505 = BuilderEntry.encodeNfa g
  configRef : s 2 = .ref 507 []
  config : s 507 = cfg
  started : s 3 = .nat (svc.now 0)
  duration : s 4 = .nat (ms*1000000)
  cursor : s cursorSlot = .nat 1
  clockLog : s clockSlot = .node "Clock" [.node "Now" [.nat (svc.now 0)]]
  dropLog : s dropSlot = .node "Drops" []
  boxFreed : s boxSlot = .released

/-- The original BFS entry follows the captured Box asserts and consumes the
external receipt. Its abstract initial node, visited and FIFO are exactly
the independent source root store. -/
theorem singleInit_exact {img g svc b key cap ms a rest}
    (checks : NfaChecks img) (valid : NfaWF (graphReserve g) g)
    (cg : (RelationKeys.cloneId (.single g)).body.check img = true)
    (gate : RelationKeys.gate img (.single g) = true)
    (start : RustNfaStep.startSubset g g.states.length = some key)
    (bsvc : svc.box = some b) (adm : BoxAdmissible b) :
    Reaches (proofWorld img (.single g) svc) singleCode [0,1,2,3,4,5,76,77,6,7,8,9,10]
      (initial (.single g) (.node "Config" (a::.nat cap::.nat ms::rest)))
      (SingleRootFrame g svc (.node "Config" (a::.nat cap::.nat ms::rest)) ms key) := by
  let cfg := Val.node "Config" (a::.nat cap::.nat ms::rest)
  let s0 := initial (.single g) cfg
  let s1 := singleClock s0 (svc.now 0)
  let s2 := singleDuration s1 ms
  let s3 := s2.set 7 (vec key)
  let s4 := singleBox g s3 key b
  let s5 := singleClone s4 key
  let s76 := singleAlign g s5 key b
  let s77 := singleNonNull s76 b
  let s6 := singleBoxDone s77 (rootNode g key)
  let s7 := s6.set 14 (visited (.single g) [])
  let s8 := initInserted g s7 key
  let s9 := initQueue s8
  let s10 := s9.set 19 (.nat 0)
  have cursor0 : s0 cursorSlot = .nat 0 := by simp [s0,initial,Store.set,cursorSlot]
  have clock0 : s0 clockSlot = .node "Clock" [] := by simp [s0,initial,Store.set,clockSlot,cursorSlot]
  have r1 : s1 2 = .ref 507 [] := by simp [s1,s0,singleClock,initial,Store.set,clockSlot,cursorSlot]
  have cfg1 : s1 507 = cfg := by simp [s1,s0,singleClock,initial,Store.set,clockSlot,cursorSlot,dropSlot]
  have gr2 : s2 1 = .ref 505 [] := by simp [s2,s1,s0,singleDuration,singleClock,initial,Store.set,clockSlot,cursorSlot]
  have g2 : s2 505 = BuilderEntry.encodeNfa g := by simp [s2,s1,s0,singleDuration,singleClock,initial,Store.set,clockSlot,cursorSlot]
  have free3 : s3 boxSlot = .released := by simp [s3,s2,s1,s0,singleDuration,singleClock,initial,Store.set,boxSlot,clockSlot,cursorSlot,dropSlot]
  have key3 : s3 7 = vec key := by simp [s3,Store.set]
  have key4 : s4 6 = RelationKeys.subset key := by simp [s4,singleBox,Store.set,boxSlot]
  have box5 : s5 9 = boxValue (.single g) b := by simp [s5,s4,singleClone,singleBox,Store.set,boxSlot]
  have back5 : s5 boxSlot = backing := by simp [s5,s4,singleClone,singleBox,Store.set,boxSlot]
  have clone5 : s5 11 = RelationKeys.subset key := by simp [s5,singleClone,Store.set]
  have ptr76 : s76 115 = ptrValue g b := by simp [s76,singleAlign,Store.set]
  have ptr77 : s77 115 = ptrValue g b := by simp [s77,singleNonNull,Store.set,ptr76]
  have box77 : s77 9 = boxValue (.single g) b := by simp [s77,s76,singleNonNull,singleAlign,Store.set,box5]
  have back77 : s77 boxSlot = backing := by simp [s77,s76,singleNonNull,singleAlign,Store.set,boxSlot,show s5 503 = backing from back5]
  have node77 : s77 10 = rootNode g key := by simp [s77,s76,singleNonNull,singleAlign,Store.set]
  have tab7 : s7 14 = visited (.single g) [] := by simp [s7,Store.set]
  have key7 : s7 6 = RelationKeys.subset key := by
    simp [s7,s6,s77,s76,s5,singleBoxDone,singleNonNull,singleAlign,singleClone,Store.set,boxSlot,key4]
  have post : SingleRootFrame g svc cfg ms key s10 := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [stateMatches,singleRootState,actualNodes,RelationActualNodes.nodesVal,rootStore,
        s10,s9,s8,s7,s6,s77,s76,s5,s4,s3,s2,s1,s0,initQueue,initInserted,singleBoxDone,singleNonNull,
        singleAlign,singleClone,singleBox,singleDuration,singleClock,initial,Store.set,cursorSlot,clockSlot,dropSlot,boxSlot,rootNode]
  apply Reaches.step rfl (initClock0 cursor0 clock0)
  apply Reaches.step rfl (initDuration1 r1 cfg1)
  apply Reaches.step rfl (initStart2 checks valid gr2 g2 start)
  apply Reaches.step rfl (initBox3 bsvc key3 free3)
  apply Reaches.step rfl (initClone4 cg key4)
  apply Reaches.step rfl (initAlign5 bsvc adm box5 back5 clone5)
  apply Reaches.step rfl (initNonNull76 bsvc adm ptr76)
  apply Reaches.step rfl (initFinish77 bsvc adm ptr77 box77 back77 node77)
  apply Reaches.step rfl (initSet6 (s:=s6))
  apply Reaches.step rfl (initInsert7 gate tab7 key7)
  apply Reaches.step rfl (initQueue8 (s:=s8))
  apply Reaches.step rfl (initCounter9 (s:=s9))
  exact Reaches.stop post

end RegexRel.OneReader.RelationSearch
