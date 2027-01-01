import RegexRel.OneReader.RelationSingleExpandFrame

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key)
open RustNfaArena
open RustSearchInit (State)
open RelationSearchCapture (singleCode)
open RelationFrontend (Reaches)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

theorem expandLetter {img g svc st cap deadline parent a cfgRest letter letters s}
    (h : SingleExpandFrame g st svc cap deadline parent a cfgRest (letter::letters) s)
    (monotone : svc.now 0 ≤ svc.now (st.observations+1)) :
    Between (proofWorld img (.single g) svc) singleCode 39
      (if deadline ≤ singleObservation svc st.observations then 46 else 48) s
      (fun t => SingleExpandFrame g (RustSearchExpand.poll st) svc cap deadline parent a cfgRest letters t ∧
        t 72 = .char (RustDebugChar.toChar letter)) := by
  let c := RustDebugChar.toChar letter
  let cs := letters.map RustDebugChar.toChar
  let t40 := nextChars s (c::cs)
  let t42 := t40.set 71 (.nat 1)
  obtain ⟨log,j⟩ := h.common.clockLog
  let t44 := elapsedLetter t42 c (st.observations+1) (svc.now 0) (svc.now (st.observations+1)) log
  let t45 := deadlineLetter t44 (singleObservation svc st.observations) deadline
  have popped : t40 69 = .node "Some" [.char c] := by simp [t40,nextChars,Store.set]
  have z : t42 69 = .node "Some" [.char c] := by simp [t42,Store.set,popped]
  have started : t42 3 = .nat (svc.now 0) := by simp [t42,t40,nextChars,Store.set,h.common.started]
  have cur : t42 cursorSlot = .nat (st.observations+1) := by
    simp [t42,t40,nextChars,Store.set,cursorSlot,show s 500 = .nat (st.observations+1) from h.common.cursor]
  have journal : t42 clockSlot = .node "Clock" log := by
    simp [t42,t40,nextChars,Store.set,clockSlot,show s 501 = .node "Clock" log from j]
  have elapsed : t44 75 = .nat (singleObservation svc st.observations) := by simp [t44,elapsedLetter,singleObservation,Store.set]
  have d : t44 4 = .nat deadline := by simp [t44,t42,t40,nextChars,elapsedLetter,Store.set,cursorSlot,clockSlot,h.common.deadlineValue]
  have br : t45 73 = .bool (decide (deadline ≤ singleObservation svc st.observations)) := by simp [t45,deadlineLetter,Store.set]
  have post : SingleExpandFrame g (RustSearchExpand.poll st) svc cap deadline parent a cfgRest letters t45 ∧
      t45 72 = .char c := by
    obtain ⟨hn,hk,hq,hgen⟩ := h.common.state
    obtain ⟨drops,dj⟩ := h.common.dropLog
    refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,⟨log++[.node "Elapsed" [.nat (svc.now 0),.nat (svc.now (st.observations+1)),.nat (singleObservation svc st.observations)]],?_⟩,⟨drops,?_⟩⟩,?_,?_⟩,?_⟩ <;>
      simp [t45,t44,t42,t40,c,cs,deadlineLetter,elapsedLetter,nextChars,Store.set,cursorSlot,clockSlot,dropSlot,
        stateMatches,RustSearchExpand.poll,hn,hk,hq,hgen,h.common.graphRef,h.common.graph,h.common.configRef,h.common.config,
        h.common.started,h.common.deadlineValue,h.popped,singleObservation,show s 502 = .node "Drops" drops from dj]
  refine ⟨[40,42,44,45],?_⟩
  apply Reaches.step rfl (iter39 (show s 68 = charsValue (c::cs) from h.chars))
  apply Reaches.step rfl (iterBranch40_some popped)
  apply Reaches.step rfl (elapsed42 z started cur journal monotone)
  apply Reaches.step rfl (deadline44 elapsed d)
  have moved := deadline45 (img:=img) (g:=g) (svc:=svc) br
  have moved' : advance (proofWorld img (.single g) svc) singleCode[45] t45 =
      some (if deadline ≤ singleObservation svc st.observations then 46 else 48,t45) := by
    by_cases late : deadline ≤ singleObservation svc st.observations <;>
      simpa only [late,decide_true,decide_false,ite_true,ite_false,Bool.true_eq,Bool.false_eq_true] using moved
  exact Reaches.step rfl moved' (Reaches.stop post)

theorem attemptFrameFromExpand {g st svc cap deadline parent a cfgRest letters s c}
    (h : SingleExpandFrame g st svc cap deadline parent a cfgRest letters s) (letter : s 72 = .char c) :
    SingleAttemptFrame g st parent c s :=
  ⟨h.common.graphRef,h.common.graph,h.common.state.1,h.common.state.2.1,h.common.state.2.2.1,
    h.common.state.2.2.2,h.popped,letter⟩

end RegexRel.OneReader.RelationSearch
