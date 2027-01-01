import RegexRel.OneReader.RelationDispatchProductExpandFrame

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key ProductQuery)
open RustNfaArena
open RustSearchInit (State)
open RelationSearchCapture (productCode)
open RelationFrontend (Reaches)
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

theorem product_expand_letter {img q l r svc st cap deadline parent a cfgRest letter letters s}
    (h : ProductExpandFrame q l r st svc cap deadline parent a cfgRest (letter::letters) s)
    (monotone : svc.now 0 ≤ svc.now (st.observations+1)) :
    Between (proofWorld img (.product q l r) svc) productCode 48
      (if deadline ≤ productObservation svc st.observations then 55 else 57) s
      (fun t => ProductExpandFrame q l r (RustSearchExpand.poll st) svc cap deadline parent a cfgRest letters t ∧
        t 88 = .char (RustDebugChar.toChar letter)) := by
  obtain ⟨log,j⟩ := h.common.clockLog
  have reached := product_letter_poll (img:=img) (q:=q) (l:=l) (r:=r) (svc:=svc)
    (show s 84 = pCharsValue (RustDebugChar.toChar letter :: letters.map RustDebugChar.toChar) from h.chars)
    h.common.started h.common.deadlineValue h.common.cursor j monotone
  refine ⟨[49,51,53,54],reached.post ?_⟩
  intro t eq
  subst t
  obtain ⟨hn,hk,hq,hgen⟩ := h.common.state
  obtain ⟨drops,dj⟩ := h.common.dropLog
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
      ⟨log++[.node "Elapsed" [.nat (svc.now 0),.nat (svc.now (st.observations+1)),.nat (productObservation svc st.observations)]],?_⟩,
      ⟨drops,?_⟩⟩,?_,?_⟩,?_⟩ <;>
    simp [pLetterPolled,pDeadlineLetter,pElapsedLetter,pNextChars,Store.set,cursorSlot,clockSlot,dropSlot,
      pStateMatches,RustSearchExpand.poll,hn,hk,hq,hgen,h.common.query,h.common.leftRef,h.common.rightRef,
      h.common.configRef,h.common.leftGraph,h.common.rightGraph,h.common.config,h.common.started,h.common.deadlineValue,
      h.popped,productObservation,show s 502 = .node "Drops" drops from dj]

theorem product_attempt_frame {q l r st svc cap deadline parent a cfgRest letters s c}
    (h : ProductExpandFrame q l r st svc cap deadline parent a cfgRest letters s) (letter : s 88 = .char c) :
    ProductAttemptFrame q l r st parent c s :=
  ⟨h.common.leftRef,h.common.leftGraph,h.common.rightRef,h.common.rightGraph,
    h.common.state.1,h.common.state.2.1,h.common.state.2.2.1,h.common.state.2.2.2,h.popped,letter⟩

end RegexRel.OneReader.RelationSearch
