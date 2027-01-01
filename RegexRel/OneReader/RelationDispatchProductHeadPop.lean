import RegexRel.OneReader.RelationDispatchProductAttemptExact

/-! Pinned product outer FIFO pop and elapsed-time branch. Queue
exhaustion is tested before the clock is sampled. A live popped node
updates the exact FIFO and increments the real clock cursor exactly once. -/
namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key ProductQuery)
open RustNfaArena
open RustSearchInit (State)
open RelationSearchCapture (productCode)
open RelationFrontend (Reaches)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def pPopFrame (s : Store) : Store := s.set 24 (.ref 20 [])
def pPopNil (s : Store) : Store := (pPopFrame s).set 23 (.node "None" [])
def pPopCons (s : Store) (id : Nat) (rest : List Nat) : Store :=
  ((pPopFrame s).set 20 (queue rest)).set 23 (.node "Some" [.nat id])

theorem product_pop11_nil {img q l r svc s} (fifo : s 20 = queue []) :
    advance (proofWorld img (.product q l r) svc) productCode[11] s = some (12,pPopNil s) := by
  let t := pPopFrame s
  have read : deref t (.ref 20 []) = some (queue []) := by simp [t,pPopFrame,deref,sub,Store.set,fifo]
  have called : (proofWorld img (.product q l r) svc).call "VecDeque::<usize>::pop_front" [.ref 20 []] t =
      some (.node "None" [],t) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide),call_queue_pop,popQueue_nil read]
  have assigned : assignAll (proofWorld img (.product q l r) svc) s productCode[11].body = some t := by
    simp [productCode,assignAll,Rhs.eval,Arg.eval,load,locate,walk,sub,put,store,t,pPopFrame]
  rw [advance,assigned]
  have a : t 24 = .ref 20 [] := by simp [t,pPopFrame,Store.set]
  simp [productCode,End.next,Arg.eval,load,locate,walk,sub,store,put,a,called,pPopNil,t]

theorem product_pop11_cons {img q l r svc s} (id : Nat) (rest : List Nat)
    (fifo : s 20 = queue (id::rest)) :
    advance (proofWorld img (.product q l r) svc) productCode[11] s = some (12,pPopCons s id rest) := by
  let t := pPopFrame s
  have read : deref t (.ref 20 []) = some (queue (id::rest)) := by simp [t,pPopFrame,deref,sub,Store.set,fifo]
  have called : (proofWorld img (.product q l r) svc).call "VecDeque::<usize>::pop_front" [.ref 20 []] t =
      some (.node "Some" [.nat id],t.set 20 (queue rest)) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide),call_queue_pop,popQueue_cons id rest read]
    simp [writeRef,put]
  have assigned : assignAll (proofWorld img (.product q l r) svc) s productCode[11].body = some t := by
    simp [productCode,assignAll,Rhs.eval,Arg.eval,load,locate,walk,sub,put,store,t,pPopFrame]
  rw [advance,assigned]
  have a : t 24 = .ref 20 [] := by simp [t,pPopFrame,Store.set]
  simp [productCode,End.next,Arg.eval,load,locate,walk,sub,store,put,a,called,pPopCons,t]

theorem product_pop12_nil {img q l r svc s} (h : s 23 = .node "None" []) :
    advance (proofWorld img (.product q l r) svc) productCode[12] s =
      some (77,s.set 25 (.nat 0)) := by
  simp [advance,productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    Store.set,truth,h,proofWorld,world]

theorem product_pop12_cons {img q l r svc s id} (h : s 23 = .node "Some" [.nat id]) :
    advance (proofWorld img (.product q l r) svc) productCode[12] s =
      some (13,s.set 25 (.nat 1)) := by
  simp [advance,productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    Store.set,truth,h,proofWorld,world]

def pPollPrepared (s : Store) (id : Nat) : Store :=
  (s.set 26 (.nat id)).set 30 (.ref 5 [])
def pClocked (s : Store) (old current i : Nat) (log : List Val) : Store :=
  (s.set cursorSlot (.nat (i+1))).set clockSlot
    (.node "Clock" (log ++ [.node "Elapsed" [.nat old,.nat current,.nat (current-old)]]))
def pElapsed14 (s : Store) (id old current i : Nat) (log : List Val) : Store :=
  (pClocked (pPollPrepared s id) old current i log).set 29 (.nat (current-old))

theorem product_elapsed13 {img q l r svc s id old i log}
    (popped : s 23 = .node "Some" [.nat id]) (start : s 5 = .nat old)
    (cursor : s cursorSlot = .nat i) (journal : s clockSlot = .node "Clock" log)
    (mono : old ≤ svc.now i) :
    advance (proofWorld img (.product q l r) svc) productCode[13] s =
      some (14,pElapsed14 s id old (svc.now i) i log) := by
  let t := pPollPrepared s id
  have read : deref t (.ref 5 []) = some (.nat old) := by simp [t,pPollPrepared,deref,sub,Store.set,start]
  change s 500 = .nat i at cursor
  change s 501 = .node "Clock" log at journal
  have cu : clockCursor t = some i := by simp [t,pPollPrepared,clockCursor,cursorSlot,Store.set,cursor]
  have jo : events t clockSlot "Clock" = some log := by simp [t,pPollPrepared,events,clockSlot,Store.set,journal]
  have called : (proofWorld img (.product q l r) svc).call "Instant::elapsed" [.ref 5 []] t =
      some (.nat (svc.now i-old),pClocked t old (svc.now i) i log) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide),call_elapsed _ _ _ _ _ _ read]
    simp [consumeClock,cu,jo,mono,pClocked]
  have assigned : assignAll (proofWorld img (.product q l r) svc) s productCode[13].body = some t := by
    simp [productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,popped,pPollPrepared,t,Store.set]
  rw [advance,assigned]
  have a : t 30 = .ref 5 [] := by simp [t,pPollPrepared,Store.set]
  simp [productCode,End.next,Arg.eval,load,locate,walk,sub,store,put,a,called,pElapsed14,t]

def pGePrepared (s : Store) : Store := (s.set 28 (.ref 29 [])).set 31 (.ref 6 [])
def pGe15 (s : Store) (deadline elapsed : Nat) : Store :=
  (pGePrepared s).set 27 (.bool (decide (deadline ≤ elapsed)))

theorem product_deadline14 {img q l r svc s deadline elapsed}
    (dur : s 6 = .nat deadline) (now : s 29 = .nat elapsed) :
    advance (proofWorld img (.product q l r) svc) productCode[14] s =
      some (15,pGe15 s deadline elapsed) := by
  let t := pGePrepared s
  have lread : deref t (.ref 29 []) = some (.nat elapsed) := by simp [t,pGePrepared,deref,sub,Store.set,now]
  have rread : deref t (.ref 6 []) = some (.nat deadline) := by simp [t,pGePrepared,deref,sub,Store.set,dur]
  have called : (proofWorld img (.product q l r) svc).call "<Duration as PartialOrd>::ge" [.ref 29 [],.ref 6 []] t =
      some (.bool (decide (deadline ≤ elapsed)),t) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide),call_ge _ _ _ _ _ _ _ _ lread rread]
  have assigned : assignAll (proofWorld img (.product q l r) svc) s productCode[14].body = some t := by
    simp [productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t,pGePrepared]
  rw [advance,assigned]
  have a : t 28 = .ref 29 [] := by simp [t,pGePrepared,Store.set]
  have b : t 31 = .ref 6 [] := by simp [t,pGePrepared,Store.set]
  simp [productCode,End.next,Arg.eval,load,locate,walk,sub,store,put,a,b,called,pGe15,t]

theorem product_deadline15 {img q l r svc s b} (h : s 27 = .bool b) :
    advance (proofWorld img (.product q l r) svc) productCode[15] s =
      some (if b then 16 else 18,s) := by
  cases b <;> simp [advance,productCode,assignAll,End.next,Arg.eval,load,locate,walk,sub,truth,h]

/-- Empty FIFO reaches bb77 before touching either clock owner. -/
theorem product_empty_poll {img q l r svc s} (fifo : s 20 = queue []) :
    Reaches (proofWorld img (.product q l r) svc) productCode [11,12,77] s
      (fun t => t 20 = queue [] ∧ t cursorSlot = s cursorSlot ∧ t clockSlot = s clockSlot) := by
  apply Reaches.step rfl (product_pop11_nil fifo)
  have opt : pPopNil s 23 = .node "None" [] := by simp [pPopNil,Store.set]
  apply Reaches.step rfl (product_pop12_nil opt)
  exact Reaches.stop (by simp [pPopNil,pPopFrame,Store.set,cursorSlot,clockSlot,fifo])

def pHeadPolled (s : Store) (id : Nat) (rest : List Nat) (old now idx deadline : Nat) (log : List Val) : Store :=
  pGe15 (pElapsed14 ((pPopCons s id rest).set 25 (.nat 1)) id old now idx log) deadline (now-old)

/-- Actual product head path from the original live FIFO through elapsed and
deadline comparison. The source's popped/observation update is derived,
not assumed. The unexpired path reaches bb18; expiration reaches bb16
before any graph acceptance read. -/
theorem product_head_poll {img q l r svc s st id rest old i log deadline}
    (frame : pStateMatches q l r st s) (queueEq : st.store.queue = id::rest)
    (start : s 5 = .nat old) (dur : s 6 = .nat deadline)
    (cursor : s cursorSlot = .nat i) (journal : s clockSlot = .node "Clock" log)
    (mono : old ≤ svc.now i) :
    Reaches (proofWorld img (.product q l r) svc) productCode
      ([11,12,13,14,15]++[if deadline ≤ svc.now i-old then 16 else 18]) s
      (fun t =>
        pStateMatches q l r (RustSearchExpand.poll {st with store := {st.store with queue := rest}}) t ∧
        t 26 = .nat id ∧ t cursorSlot = .nat (i+1) ∧
        t clockSlot = .node "Clock" (log++[.node "Elapsed" [.nat old,.nat (svc.now i),.nat (svc.now i-old)]])) := by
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
  apply Reaches.stop
  simp [pStateMatches,pGe15,pGePrepared,u,t,pElapsed14,pClocked,pPollPrepared,pPopCons,pPopFrame,
    Store.set,cursorSlot,clockSlot,hn,hv,hgen,RustSearchExpand.poll]
  rfl

end RegexRel.OneReader.RelationSearch
