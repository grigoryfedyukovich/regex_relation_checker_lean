import RegexRel.OneReader.RelationDispatchProductAttemptInsert

/-! The original successor-attempt branches, including the duplicate's
explicit drop and fresh node/queue mutations. -/
namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key ProductQuery)
open RustNfaArena
open RelationSearchCapture (productCode)
open RelationFrontend (Reaches)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem product_branch66 {img q l r svc s b} (h : s 110 = .bool b) :
    advance (proofWorld img (.product q l r) svc) productCode[66] s =
      some (if b then 67 else 68,s) := by
  cases b <;> simp [advance,productCode,assignAll,End.next,Arg.eval,load,locate,walk,sub,truth,h]

def productDuplicateDrop (s : Store) (k : Val) (log : List Val) : Store :=
  (s.set dropSlot (.node "Drops" (log++[.node "Drop" [.ref 99 [],k]]))).set 99 .released

theorem product_duplicate68 {img q l r svc s k log} (h : s 99 = k)
    (j : s dropSlot = .node "Drops" log) :
    advance (proofWorld img (.product q l r) svc) productCode[68] s =
      some (48,productDuplicateDrop s k log) := by
  have call : (proofWorld img (.product q l r) svc).call "@drop" [.ref 99 [],k] s =
      some (unit,s.set dropSlot (.node "Drops" (log++[.node "Drop" [.ref 99 [],k]]))) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide),call_drop]
    simp [dropCall,events,j]
  simp [advance,productCode,assignAll,End.next,dropArgs,finishDrop,locate,walk,sub,put,h,call,unit,productDuplicateDrop]

def pLength67 (s : Store) (n : Nat) : Store := (s.set 116 (.ref 11 [])).set 115 (.nat n)

theorem product_len67 {img q l r svc s} {xs : List Val} (h : s 11 = .node "slice" xs) :
    advance (proofWorld img (.product q l r) svc) productCode[67] s =
      some (69,pLength67 s xs.length) := by
  let t := s.set 116 (.ref 11 [])
  have read : deref t (.ref 11 []) = some (.node "slice" xs) := by simp [t,deref,sub,Store.set,h]
  have called : (proofWorld img (.product q l r) svc).call "Vec::<analysis::SearchNode<analysis::ProductKey>>::len" [.ref 11 []] t =
      some (.nat xs.length,t) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide)]
    exact call_nodes_len img (.product q l r) svc t _ xs read
  have assigned : assignAll (proofWorld img (.product q l r) svc) s productCode[67].body = some t := by
    simp [productCode,assignAll,Rhs.eval,Arg.eval,store,locate,walk,put,t]
  rw [advance,assigned]
  have r : t 116 = .ref 11 [] := by simp [t,Store.set]
  simp [productCode,End.next,Arg.eval,load,locate,walk,sub,store,put,r,called,pLength67,t]

def pCap69 (s : Store) (cap n : Nat) : Store :=
  (s.set 117 (.nat cap)).set 114 (.bool (decide (cap ≤ n)))

theorem product_capBranch69 {img q l r svc s cap n a rest} (h : s 115 = .nat n)
    (cfgRef : s 4 = .ref 507 []) (cfg : s 507 = .node "Config" (a :: .nat cap :: rest)) :
    advance (proofWorld img (.product q l r) svc) productCode[69] s =
      some (if cap ≤ n then 70 else 73,pCap69 s cap n) := by
  by_cases full : cap ≤ n <;>
    simp [advance,productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
      Store.set,h,cfgRef,cfg,truth,binaryValue,binary,compareUnsigned,full,pCap69]

def pLength73 (s : Store) (n : Nat) : Store := (s.set 123 (.ref 11 [])).set 122 (.nat n)

theorem product_len73 {img q l r svc s} {xs : List Val} (h : s 11 = .node "slice" xs) :
    advance (proofWorld img (.product q l r) svc) productCode[73] s =
      some (74,pLength73 s xs.length) := by
  let t := s.set 123 (.ref 11 [])
  have read : deref t (.ref 11 []) = some (.node "slice" xs) := by simp [t,deref,sub,Store.set,h]
  have called : (proofWorld img (.product q l r) svc).call "Vec::<analysis::SearchNode<analysis::ProductKey>>::len" [.ref 11 []] t =
      some (.nat xs.length,t) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide)]
    exact call_nodes_len img (.product q l r) svc t _ xs read
  have assigned : assignAll (proofWorld img (.product q l r) svc) s productCode[73].body = some t := by
    simp [productCode,assignAll,Rhs.eval,Arg.eval,store,locate,walk,put,t]
  rw [advance,assigned]
  have r : t 123 = .ref 11 [] := by simp [t,Store.set]
  simp [productCode,End.next,Arg.eval,load,locate,walk,sub,store,put,r,called,pLength73,t]

def pPushFrame (s : Store) (k : Val) (parent : Nat) (c : Char) : Store :=
  let t := (((s.set 125 (.ref 11 [])).set 127 k).set 129 (.node "" [.nat parent,.char c]))
    |>.set 128 (.node "Some" [.node "" [.nat parent,.char c]])
  t.set 126 (.node "SearchNode" [k,.node "Some" [.node "" [.nat parent,.char c]]])

def pAfterPush (s : Store) (k : Val) (parent : Nat) (c : Char) (xs : List Val) : Store :=
  ((pPushFrame s k parent c).set 11 (.node "slice" (xs++[.node "SearchNode" [k,.node "Some" [.node "" [.nat parent,.char c]]]]))).set 124 unit

theorem product_push74 {img q l r svc s k parent c xs}
    (h : s 11 = .node "slice" xs) (hk : s 99 = k) (hp : s 26 = .nat parent)
    (hc : s 88 = .char c) :
    advance (proofWorld img (.product q l r) svc) productCode[74] s =
      some (75,pAfterPush s k parent c xs) := by
  let t := pPushFrame s k parent c
  let node := Val.node "SearchNode" [k,.node "Some" [.node "" [.nat parent,.char c]]]
  have read : deref t (.ref 11 []) = some (.node "slice" xs) := by simp [t,pPushFrame,deref,sub,Store.set,h]
  have called : (proofWorld img (.product q l r) svc).call "Vec::<analysis::SearchNode<analysis::ProductKey>>::push"
      [.ref 11 [],node] t = some (unit,t.set 11 (.node "slice" (xs++[node]))) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide)]
    change (pushSlice t (.ref 11 []) node).map _ = _
    simp [pushSlice,read,writeRef,put]
  have assigned : assignAll (proofWorld img (.product q l r) svc) s productCode[74].body = some t := by
    simp [productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t,pPushFrame,Store.set,hk,hp,hc]
  rw [advance,assigned]
  have r : t 125 = .ref 11 [] := by simp [t,pPushFrame,Store.set]
  have v : t 126 = node := by simp [t,pPushFrame,Store.set,node]
  simp [productCode,End.next,Arg.eval,load,locate,walk,sub,store,put,r,v,called,pAfterPush,t,node]

def pAfterQueue (s : Store) (id : Nat) (ids : List Nat) : Store :=
  (((s.set 131 (.ref 20 [])).set 20 (queue (ids++[id]))).set 130 unit)

theorem product_queue75 {img q l r svc s id ids} (h : s 20 = queue ids) (hi : s 122 = .nat id) :
    advance (proofWorld img (.product q l r) svc) productCode[75] s =
      some (48,pAfterQueue s id ids) := by
  let t := s.set 131 (.ref 20 [])
  have read : deref t (.ref 20 []) = some (queue ids) := by simp [t,deref,sub,Store.set,h]
  have called : (proofWorld img (.product q l r) svc).call "VecDeque::<usize>::push_back"
      [.ref 20 [],.nat id] t = some (unit,t.set 20 (queue (ids++[id]))) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide),call_queue_push,pushQueue_exact id ids read]
    simp [writeRef,put]
  have assigned : assignAll (proofWorld img (.product q l r) svc) s productCode[75].body = some t := by
    simp [productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t]
  rw [advance,assigned]
  have r : t 131 = .ref 20 [] := by simp [t,Store.set]
  have i : t 122 = .nat id := by simp [t,Store.set,hi]
  simp [productCode,End.next,Arg.eval,load,locate,walk,sub,store,put,r,i,hi,called,pAfterQueue,t]

end RegexRel.OneReader.RelationSearch
