import RegexRel.OneReader.RelationDispatchProductIterator
import RegexRel.OneReader.RelationDispatchProductAttemptPreserve
import RegexRel.OneReader.RelationSingleExpandFrame

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key ProductQuery)
open RustNfaArena
open RustSearchInit (State)
open RustSearchStorage (Node nodeAt)
open RelationSearchCapture (productCode)
open RelationFrontend (Reaches)
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

structure ProductCommon (q : ProductQuery) (l r : Nfa) (st : State (.product q l r))
    (svc : Services) (cap deadline : Nat) (a : Val) (cfgRest : List Val) (s : Store) : Prop where
  state : pStateMatches q l r st s
  query : s 1 = RelationValidator.queryValue q
  leftRef : s 2 = .ref 505 []
  rightRef : s 3 = .ref 506 []
  configRef : s 4 = .ref 507 []
  leftGraph : s 505 = BuilderEntry.encodeNfa l
  rightGraph : s 506 = BuilderEntry.encodeNfa r
  config : s 507 = .node "Config" (a :: .nat cap :: cfgRest)
  started : s 5 = .nat (svc.now 0)
  deadlineValue : s 6 = .nat deadline
  cursor : s cursorSlot = .nat (st.observations+1)
  clockLog : ∃ log, s clockSlot = .node "Clock" log
  dropLog : ∃ log, s dropSlot = .node "Drops" log

structure ProductExpandFrame (q : ProductQuery) (l r : Nfa) (st : State (.product q l r))
    (svc : Services) (cap deadline parent : Nat) (a : Val) (cfgRest : List Val)
    (letters : List Scalar) (s : Store) : Prop where
  common : ProductCommon q l r st svc cap deadline a cfgRest s
  popped : s 26 = .nat parent
  chars : s 84 = pCharsValue (letters.map RustDebugChar.toChar)

def productObservation (svc : Services) (i : Nat) : Nat :=
  svc.now (i+1) - svc.now 0

theorem product_common_attempt {q l r svc st cap deadline a cfgRest s t}
    (h : ProductCommon q l r st svc cap deadline a cfgRest s)
    (o : RustSearchSuccessor.Attempt (.product q l r))
    (obs : (pAttemptState o).observations = st.observations)
    (state : pStateMatches q l r (pAttemptState o) t)
    (keep : pAttemptStable s t) (drop : ∃ log, t dropSlot = .node "Drops" log) :
    ProductCommon q l r (pAttemptState o) svc cap deadline a cfgRest t := by
  obtain ⟨qu,lr,rr,cr,b,d,p,ls,c,lg,rg,cv,i,j⟩ := keep
  refine ⟨state,qu.trans h.query,lr.trans h.leftRef,rr.trans h.rightRef,cr.trans h.configRef,
    lg.trans h.leftGraph,rg.trans h.rightGraph,cv.trans h.config,b.trans h.started,d.trans h.deadlineValue,?_,?_,drop⟩
  · rw [i,h.cursor,obs]
  · obtain ⟨log,eq⟩ := h.clockLog
    exact ⟨log,j.trans eq⟩

theorem product_expand_empty {img q l r svc st cap deadline parent a cfgRest s}
    (h : ProductExpandFrame q l r st svc cap deadline parent a cfgRest [] s) :
    Between (proofWorld img (.product q l r) svc) productCode 48 11 s
      (ProductCommon q l r st svc cap deadline a cfgRest) := by
  obtain ⟨log,dl⟩ := h.common.dropLog
  have reached := product_iterator_end (img:=img) (q:=q) (l:=l) (r:=r) (svc:=svc)
    (show s 84 = pCharsValue [] from h.chars) (rfl : s 68 = s 68) dl
  refine ⟨[49,52,76],reached.post ?_⟩
  intro t eq
  subst t
  obtain ⟨hn,hk,hq,hgen⟩ := h.common.state
  obtain ⟨cl,clok⟩ := h.common.clockLog
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,⟨cl,?_⟩,⟨_,rfl⟩⟩ <;>
    simp [pIterDrop,pNextChars,Store.set,cursorSlot,clockSlot,dropSlot,pStateMatches,
      hn,hk,hq,hgen,h.common.query,h.common.leftRef,h.common.rightRef,h.common.configRef,
      h.common.leftGraph,h.common.rightGraph,h.common.config,h.common.started,h.common.deadlineValue,
      show s 500 = .nat (st.observations+1) from h.common.cursor,
      show s 501 = .node "Clock" cl from clok]

end RegexRel.OneReader.RelationSearch
