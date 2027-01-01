import RegexRel.OneReader.RelationSingleAttemptExact

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key)
open RustNfaArena
open RustSearchInit (State)
open RelationSearchCapture (singleCode)
open RelationFrontend (Reaches)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def poppedFrame (s : Store) (ids : List Nat) : Store :=
  let t := s.set 21 (.ref 17 [])
  match ids with
  | [] => t.set 20 (.node "None" [])
  | i::xs => (t.set 17 (queue xs)).set 20 (.node "Some" [.nat i])

theorem pop10 {img g svc s ids} (h : s 17 = queue ids) :
    advance (proofWorld img (.single g) svc) singleCode[10] s = some (11,poppedFrame s ids) := by
  let t := s.set 21 (.ref 17 [])
  have read : deref t (.ref 17 []) = some (queue ids) := by simp [t,deref,sub,Store.set,h]
  have called : (proofWorld img (.single g) svc).call "VecDeque::<usize>::pop_front" [.ref 17 []] t =
    match ids with
    | [] => some (.node "None" [],t)
    | i::xs => some (.node "Some" [.nat i],t.set 17 (queue xs)) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide),call_queue_pop]
    cases ids with
    | nil => exact popQueue_nil read
    | cons i xs => rw [popQueue_cons i xs read]; simp [writeRef,put]
  have assigned : assignAll (proofWorld img (.single g) svc) s singleCode[10].body = some t := by
    simp [singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t]
  rw [advance,assigned]
  have r : t 21 = .ref 17 [] := by simp [t,Store.set]
  cases ids <;> simp [singleCode,End.next,Arg.eval,load,locate,walk,sub,store,put,r,called,poppedFrame,t]

theorem popBranch11_empty {img g svc s} (h : s 20 = .node "None" []) :
    advance (proofWorld img (.single g) svc) singleCode[11] s = some (65,s.set 22 (.nat 0)) := by
  simp [advance,singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    truth,Store.set,h,proofWorld,world]

theorem popBranch11_cons {img g svc s i} (h : s 20 = .node "Some" [.nat i]) :
    advance (proofWorld img (.single g) svc) singleCode[11] s = some (12,s.set 22 (.nat 1)) := by
  simp [advance,singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    truth,Store.set,h,proofWorld,world]

def elapsedHead (s : Store) (id cursor start now : Nat) (log : List Val) : Store :=
  let t := (s.set 23 (.nat id)).set 27 (.ref 3 [])
  let t := (t.set cursorSlot (.nat (cursor+1))).set clockSlot
    (.node "Clock" (log++[.node "Elapsed" [.nat start,.nat now,.nat (now-start)]]))
  t.set 26 (.nat (now-start))

theorem elapsed12 {img g svc s id cursor start log}
    (popped : s 20 = .node "Some" [.nat id]) (began : s 3 = .nat start)
    (cur : s cursorSlot = .nat cursor) (journal : s clockSlot = .node "Clock" log)
    (monotone : start ≤ svc.now cursor) :
    advance (proofWorld img (.single g) svc) singleCode[12] s =
      some (13,elapsedHead s id cursor start (svc.now cursor) log) := by
  let t := (s.set 23 (.nat id)).set 27 (.ref 3 [])
  have old : deref t (.ref 3 []) = some (.nat start) := by simp [t,deref,sub,Store.set,began]
  have cu : t cursorSlot = .nat cursor := by simp [t,cursorSlot,Store.set,show s 500 = .nat cursor from cur]
  have jo : t clockSlot = .node "Clock" log := by simp [t,clockSlot,Store.set,show s 501 = .node "Clock" log from journal]
  have call : (proofWorld img (.single g) svc).call "Instant::elapsed" [.ref 3 []] t =
      some (.nat (svc.now cursor-start),(t.set cursorSlot (.nat (cursor+1))).set clockSlot
        (.node "Clock" (log++[.node "Elapsed" [.nat start,.nat (svc.now cursor),.nat (svc.now cursor-start)]]))) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide),call_elapsed _ _ _ _ _ _ old]
    simp [consumeClock,clockCursor,events,cu,jo,monotone]
  have assigned : assignAll (proofWorld img (.single g) svc) s singleCode[12].body = some t := by
    simp [singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t,popped,Store.set]
  rw [advance,assigned]
  have r : t 27 = .ref 3 [] := by simp [t,Store.set]
  simp [singleCode,End.next,Arg.eval,load,locate,walk,sub,store,put,r,call,elapsedHead,t]

def deadlineHead (s : Store) (elapsed deadline : Nat) : Store :=
  (((s.set 25 (.ref 26 [])).set 28 (.ref 4 [])).set 24 (.bool (decide (deadline ≤ elapsed))))

theorem deadline13 {img g svc s elapsed deadline} (e : s 26 = .nat elapsed) (d : s 4 = .nat deadline) :
    advance (proofWorld img (.single g) svc) singleCode[13] s = some (14,deadlineHead s elapsed deadline) := by
  let t := (s.set 25 (.ref 26 [])).set 28 (.ref 4 [])
  have a : deref t (.ref 26 []) = some (.nat elapsed) := by simp [t,deref,sub,Store.set,e]
  have b : deref t (.ref 4 []) = some (.nat deadline) := by simp [t,deref,sub,Store.set,d]
  have call : (proofWorld img (.single g) svc).call "<Duration as PartialOrd>::ge" [.ref 26 [],.ref 4 []] t =
      some (.bool (decide (deadline ≤ elapsed)),t) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide)]
    exact call_ge _ _ _ _ _ _ _ _ a b
  have assigned : assignAll (proofWorld img (.single g) svc) s singleCode[13].body = some t := by
    simp [singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t,Store.set]
  rw [advance,assigned]
  have r : t 25 = .ref 26 [] := by simp [t,Store.set]
  have q : t 28 = .ref 4 [] := by simp [t,Store.set]
  simp [singleCode,End.next,Arg.eval,load,locate,walk,sub,store,put,r,q,call,deadlineHead,t]

theorem deadline14 {img g svc s b} (h : s 24 = .bool b) :
    advance (proofWorld img (.single g) svc) singleCode[14] s =
      some (if b then 15 else 17,s) := by
  cases b <;> simp [advance,singleCode,assignAll,End.next,Arg.eval,load,locate,walk,sub,truth,h]

end RegexRel.OneReader.RelationSearch
