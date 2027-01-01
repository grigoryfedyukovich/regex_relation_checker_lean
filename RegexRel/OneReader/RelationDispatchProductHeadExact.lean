import RegexRel.OneReader.RelationDispatchProductAccept

/-! Exact whole live stores at both product head boundaries, suitable
for chaining without new hypotheses on the original pinned prefix. -/
namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key ProductQuery)
open RustNfaArena
open RustSearchInit (State)
open RustSearchStorage (Node nodeAt)
open RelationSearchCapture (productCode)
open RelationFrontend (Reaches)
open TimedWorker (NfaChecks)
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem product_head_poll_exact {img q l r svc s st id rest old i log deadline}
    (frame : pStateMatches q l r st s) (queueEq : st.store.queue = id::rest)
    (start : s 5 = .nat old) (dur : s 6 = .nat deadline)
    (cursor : s cursorSlot = .nat i) (journal : s clockSlot = .node "Clock" log)
    (mono : old ≤ svc.now i) :
    Reaches (proofWorld img (.product q l r) svc) productCode
      ([11,12,13,14,15]++[if deadline ≤ svc.now i-old then 16 else 18]) s
      (fun t => t = pHeadPolled s id rest old (svc.now i) i deadline log) := by
  obtain ⟨hn,hv,hq,hgen⟩ := frame
  have fifo : s 20 = queue (id::rest) := by rw [hq,queueEq]
  apply Reaches.step rfl (product_pop11_cons id rest fifo)
  let t := (pPopCons s id rest).set 25 (.nat 1)
  have opt : pPopCons s id rest 23 = .node "Some" [.nat id] := by simp [pPopCons,Store.set]
  apply Reaches.step rfl (product_pop12_cons opt)
  have opt' : t 23 = .node "Some" [.nat id] := by simp [t,pPopCons,Store.set]
  have st' : t 5 = .nat old := by simp [t,pPopCons,pPopFrame,Store.set,start]
  change s 500 = .nat i at cursor
  change s 501 = .node "Clock" log at journal
  have cur' : t cursorSlot = .nat i := by simp [t,pPopCons,pPopFrame,Store.set,cursorSlot,cursor]
  have j' : t clockSlot = .node "Clock" log := by simp [t,pPopCons,pPopFrame,Store.set,clockSlot,journal]
  apply Reaches.step rfl (product_elapsed13 opt' st' cur' j' mono)
  let u := pElapsed14 t id old (svc.now i) i log
  have du : u 6 = .nat deadline := by
    simp [u,t,pElapsed14,pClocked,pPollPrepared,pPopCons,pPopFrame,Store.set,cursorSlot,clockSlot,dur]
  have el : u 29 = .nat (svc.now i-old) := by simp [u,pElapsed14,Store.set]
  apply Reaches.step rfl (product_deadline14 du el)
  have br : (pGe15 u deadline (svc.now i-old)) 27 = .bool (decide (deadline ≤ svc.now i-old)) := by
    simp [pGe15,Store.set]
  have branched := product_deadline15 (img:=img) (q:=q) (l:=l) (r:=r) (svc:=svc) br
  have followUp : advance (proofWorld img (.product q l r) svc) productCode[15] (pGe15 u deadline (svc.now i-old)) =
      some (if deadline ≤ svc.now i-old then 16 else 18,pGe15 u deadline (svc.now i-old)) := by
    simpa only [decide_eq_true_eq] using branched
  apply Reaches.step rfl followUp
  exact Reaches.stop rfl


theorem product_head_accept_exact {img q l r svc st parent s} (h : ProductAcceptFrame q l r st parent s)
    (state : pStateMatches q l r st s) (checks : NfaChecks img)
    (gate : RelationClassifier.check img = true)
    (n : Node (.product q l r)) (found : nodeAt st.store parent = some n)
    (lc : RustNfaSubset.Canonical l.states.length n.key.1)
    (rc : RustNfaSubset.Canonical r.states.length n.key.2)
    (matched : Bool) (model : RustSearchMachine.queryBad (.product q l r) n.key = some matched) :
    Reaches (proofWorld img (.product q l r) svc) productCode
      ([18,19,20,21,22,23,24,25]++[if matched then 26 else 36]) s
      (fun t => ∃ a b, RustNfaSubset.accepting l n.key.1 = some a ∧ RustNfaSubset.accepting r n.key.2 = some b ∧
        t = pBadDone s parent q a b ∧ matched = q.bad a b) := by
  have eq : RustSearchMachine.queryBad (.product q l r) n.key =
      (do let a ← RustNfaSubset.accepting l n.key.1
          let b ← RustNfaSubset.accepting r n.key.2
          return q.bad a b) := rfl
  rw [eq] at model
  cases la : RustNfaSubset.accepting l n.key.1 with
  | none => simp [la] at model
  | some a =>
    cases ra : RustNfaSubset.accepting r n.key.2 with
    | none => simp [la,ra] at model
    | some b =>
      simp [la,ra] at model
      subst matched
      obtain ⟨hn,hv,hq,hgen⟩ := state
      apply Reaches.step rfl (product_acceptIndex18 h n found)
      apply Reaches.step rfl (product_acceptLeftKey19 img q l r svc s parent)
      apply Reaches.step rfl (product_acceptLeft20 h checks n found lc a la)
      apply Reaches.step rfl (product_acceptIndex21 h n found a)
      apply Reaches.step rfl (product_acceptRightKey22 img q l r svc s parent a)
      apply Reaches.step rfl (product_acceptRight23 h checks n found rc a b ra)
      apply Reaches.step rfl (product_classify24 h gate a b)
      apply Reaches.step rfl (product_classify25 img q l r svc s parent a b)
      exact Reaches.stop ⟨a,b,rfl,rfl,rfl,rfl⟩

end RegexRel.OneReader.RelationSearch
