import RegexRel.OneReader.RelationSingleAttemptInsert

/-! The original successor-attempt branches, including the duplicate's
explicit drop and fresh node/queue mutations. -/
namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key)
open RustNfaArena
open RelationSearchCapture (singleCode)
open RelationFrontend (Reaches)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem branch54 {img g svc s b} (h : s 89 = .bool b) :
    advance (proofWorld img (.single g) svc) singleCode[54] s =
      some (if b then 55 else 56,s) := by
  cases b <;> simp [advance,singleCode,assignAll,End.next,Arg.eval,load,locate,walk,sub,truth,h]

def duplicateDrop (s : Store) (k : Val) (log : List Val) : Store :=
  (s.set dropSlot (.node "Drops" (log++[.node "Drop" [.ref 83 [],k]]))).set 83 .released

theorem duplicate56 {img g svc s k log} (h : s 83 = k)
    (j : s dropSlot = .node "Drops" log) :
    advance (proofWorld img (.single g) svc) singleCode[56] s =
      some (39,duplicateDrop s k log) := by
  have call : (proofWorld img (.single g) svc).call "@drop" [.ref 83 [],k] s =
      some (unit,s.set dropSlot (.node "Drops" (log++[.node "Drop" [.ref 83 [],k]]))) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide),call_drop]
    simp [dropCall,events,j]
  simp [advance,singleCode,assignAll,End.next,dropArgs,finishDrop,locate,walk,sub,put,h,call,unit,duplicateDrop]

def length55 (s : Store) (n : Nat) : Store := (s.set 95 (.ref 8 [])).set 94 (.nat n)

theorem len55 {img g svc s} {xs : List Val} (h : s 8 = .node "slice" xs) :
    advance (proofWorld img (.single g) svc) singleCode[55] s =
      some (57,length55 s xs.length) := by
  let t := s.set 95 (.ref 8 [])
  have read : deref t (.ref 8 []) = some (.node "slice" xs) := by simp [t,deref,sub,Store.set,h]
  have called : (proofWorld img (.single g) svc).call "Vec::<analysis::SearchNode<SubsetKey>>::len" [.ref 8 []] t =
      some (.nat xs.length,t) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide)]
    exact call_nodes_len img (.single g) svc t _ xs read
  have assigned : assignAll (proofWorld img (.single g) svc) s singleCode[55].body = some t := by
    simp [singleCode,assignAll,Rhs.eval,Arg.eval,store,locate,walk,put,t]
  rw [advance,assigned]
  have r : t 95 = .ref 8 [] := by simp [t,Store.set]
  simp [singleCode,End.next,Arg.eval,load,locate,walk,sub,store,put,r,called,length55,t]

def cap57 (s : Store) (cap n : Nat) : Store :=
  (s.set 96 (.nat cap)).set 93 (.bool (decide (cap ≤ n)))

theorem capBranch57 {img g svc s cap n a rest} (h : s 94 = .nat n)
    (r : s 2 = .ref 507 []) (cfg : s 507 = .node "Config" (a :: .nat cap :: rest)) :
    advance (proofWorld img (.single g) svc) singleCode[57] s =
      some (if cap ≤ n then 58 else 61,cap57 s cap n) := by
  by_cases full : cap ≤ n <;>
    simp [advance,singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
      Store.set,h,r,cfg,truth,binaryValue,binary,compareUnsigned,full,cap57]

def length61 (s : Store) (n : Nat) : Store := (s.set 102 (.ref 8 [])).set 101 (.nat n)

theorem len61 {img g svc s} {xs : List Val} (h : s 8 = .node "slice" xs) :
    advance (proofWorld img (.single g) svc) singleCode[61] s =
      some (62,length61 s xs.length) := by
  let t := s.set 102 (.ref 8 [])
  have read : deref t (.ref 8 []) = some (.node "slice" xs) := by simp [t,deref,sub,Store.set,h]
  have called : (proofWorld img (.single g) svc).call "Vec::<analysis::SearchNode<SubsetKey>>::len" [.ref 8 []] t =
      some (.nat xs.length,t) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide)]
    exact call_nodes_len img (.single g) svc t _ xs read
  have assigned : assignAll (proofWorld img (.single g) svc) s singleCode[61].body = some t := by
    simp [singleCode,assignAll,Rhs.eval,Arg.eval,store,locate,walk,put,t]
  rw [advance,assigned]
  have r : t 102 = .ref 8 [] := by simp [t,Store.set]
  simp [singleCode,End.next,Arg.eval,load,locate,walk,sub,store,put,r,called,length61,t]

def pushFrame (s : Store) (k : Val) (parent : Nat) (c : Char) : Store :=
  let t := (((s.set 104 (.ref 8 [])).set 106 k).set 108 (.node "" [.nat parent,.char c]))
    |>.set 107 (.node "Some" [.node "" [.nat parent,.char c]])
  t.set 105 (.node "SearchNode" [k,.node "Some" [.node "" [.nat parent,.char c]]])

def afterPush (s : Store) (k : Val) (parent : Nat) (c : Char) (xs : List Val) : Store :=
  ((pushFrame s k parent c).set 8 (.node "slice" (xs++[.node "SearchNode" [k,.node "Some" [.node "" [.nat parent,.char c]]]]))).set 103 unit

theorem push62 {img g svc s k parent c xs}
    (h : s 8 = .node "slice" xs) (hk : s 83 = k) (hp : s 23 = .nat parent)
    (hc : s 72 = .char c) :
    advance (proofWorld img (.single g) svc) singleCode[62] s =
      some (63,afterPush s k parent c xs) := by
  let t := pushFrame s k parent c
  let node := Val.node "SearchNode" [k,.node "Some" [.node "" [.nat parent,.char c]]]
  have read : deref t (.ref 8 []) = some (.node "slice" xs) := by simp [t,pushFrame,deref,sub,Store.set,h]
  have called : (proofWorld img (.single g) svc).call "Vec::<analysis::SearchNode<SubsetKey>>::push"
      [.ref 8 [],node] t = some (unit,t.set 8 (.node "slice" (xs++[node]))) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide)]
    change (pushSlice t (.ref 8 []) node).map _ = _
    simp [pushSlice,read,writeRef,put]
  have assigned : assignAll (proofWorld img (.single g) svc) s singleCode[62].body = some t := by
    simp [singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t,pushFrame,Store.set,hk,hp,hc]
  rw [advance,assigned]
  have r : t 104 = .ref 8 [] := by simp [t,pushFrame,Store.set]
  have v : t 105 = node := by simp [t,pushFrame,Store.set,node]
  simp [singleCode,End.next,Arg.eval,load,locate,walk,sub,store,put,r,v,called,afterPush,t,node]

def afterQueue (s : Store) (id : Nat) (ids : List Nat) : Store :=
  (((s.set 110 (.ref 17 [])).set 17 (queue (ids++[id]))).set 109 unit)

theorem queue63 {img g svc s id ids} (h : s 17 = queue ids) (hi : s 101 = .nat id) :
    advance (proofWorld img (.single g) svc) singleCode[63] s =
      some (39,afterQueue s id ids) := by
  let t := s.set 110 (.ref 17 [])
  have read : deref t (.ref 17 []) = some (queue ids) := by simp [t,deref,sub,Store.set,h]
  have called : (proofWorld img (.single g) svc).call "VecDeque::<usize>::push_back"
      [.ref 17 [],.nat id] t = some (unit,t.set 17 (queue (ids++[id]))) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide),call_queue_push,pushQueue_exact id ids read]
    simp [writeRef,put]
  have assigned : assignAll (proofWorld img (.single g) svc) s singleCode[63].body = some t := by
    simp [singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t]
  rw [advance,assigned]
  have r : t 110 = .ref 17 [] := by simp [t,Store.set]
  have i : t 101 = .nat id := by simp [t,Store.set,hi]
  simp [singleCode,End.next,Arg.eval,load,locate,walk,sub,store,put,r,i,hi,called,afterQueue,t]

end RegexRel.OneReader.RelationSearch
