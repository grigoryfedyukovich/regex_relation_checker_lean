import RegexRel.OneReader.RelationSearchStorageWorld

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key)
open RustSearchStorage (Node)
set_option maxRecDepth 16000
set_option maxHeartbeats 300000
theorem reconstructRaw_exact {q : Query} {img : Array String} {s : Store} {r : Val}
    {st : RustSearchStorage.Store q} {id fuel : Nat} (read : deref s r = some (nodes q st)) :
    reconstructRaw img s r id fuel = RelationReconstruct.invoke img (RelationKeys.encode q) st id fuel := by
  by_cases h : RelationReconstruct.body.check img = true
  · have c : compile RelationReconstruct.capture.text = some RelationReconstruct.code :=
      RelationReconstruct.body.compiled h
    simp [reconstructRaw,RelationReconstruct.invoke,h,read,c,nodes]
    rfl
  · simp [reconstructRaw,RelationReconstruct.invoke,h]

theorem cloneCall_exact {img : Array String} {q : Query} (gate : (RelationKeys.cloneId q).body.check img = true)
    {s : Store} {r : Val} (k : Key q) (read : deref s r = some (RelationKeys.encode q k)) :
    cloneCall img q s r = some (RelationKeys.encode q k) := by
  simp [cloneCall,read,RelationKeys.clone_exact gate]

theorem popQueue_nil {s : Store} {r : Val} (read : deref s r = some (queue [])) :
    popQueue s r = some (.node "None" [],s) := by simp [popQueue,read,queue]

theorem popQueue_cons {s : Store} {r : Val} (i : Nat) (xs : List Nat)
    (read : deref s r = some (queue (i::xs))) :
    popQueue s r = (writeRef s r (queue xs)).map (fun t => (.node "Some" [.nat i],t)) := by
  simp only [popQueue,read,queue,List.map_cons,Option.bind_some]
  change (writeRef s r (queue xs)).bind (fun t => some (Val.node "Some" [Val.nat i],t)) =
    (writeRef s r (queue xs)).map (fun t => (Val.node "Some" [Val.nat i],t))
  cases writeRef s r (queue xs) <;> rfl

theorem pushQueue_exact {s : Store} {r : Val} (i : Nat) (xs : List Nat)
    (read : deref s r = some (queue xs)) :
    pushQueue s r i = writeRef s r (queue (xs ++ [i])) := by
  simp [pushQueue,read,queue]

theorem pushSlice_exact {q : Query} {s : Store} {r : Val} (st : RustSearchStorage.Store q)
    (n : Node q) (read : deref s r = some (nodes q st)) :
    pushSlice s r (RelationReconstruct.nodeVal (RelationKeys.encode q) n) =
      writeRef s r (nodes q {st with nodes := st.nodes ++ [n]}) := by
  simp [pushSlice,read,nodes,RelationReconstruct.nodesVal]

theorem indexRef_exact {q : Query} {s : Store} {root : Nat} {path : List Nat}
    (st : RustSearchStorage.Store q) (id : Nat) (n : Node q)
    (read : deref s (.ref root path) = some (nodes q st)) (found : st.nodes[id]? = some n) :
    indexRef s (.ref root path) id = some (.ref root (path ++ [id])) := by
  simp [indexRef,read,nodes,RelationReconstruct.nodesVal,found]

theorem insertKey_exact {img : Array String} {q : Query} (gate : RelationKeys.gate img q = true)
    {s : Store} {r : Val} (k : Key q) (ks : List (Key q))
    (read : deref s r = some (visited q ks)) :
    insertKey img q s r (RelationKeys.encode q k) =
      if ks.any (RustSearchStorage.keyEq q k) then some (.bool false,s)
      else (writeRef s r (visited q (ks++[k]))).map (fun t => (.bool true,t)) := by
  unfold insertKey
  rw [read]
  change (RelationKeys.insert img q (RelationKeys.encode q k) (ks.map (RelationKeys.encode q))).bind _ = _
  rw [RelationKeys.insert_exact gate k ks]
  cases h : ks.any (RustSearchStorage.keyEq q k)
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    change (writeRef s r (visited q (ks++[k]))).bind (fun t => some (Val.bool true,t)) = _
    cases writeRef s r (visited q (ks++[k])) <;> rfl
  · rfl

end RegexRel.OneReader.RelationSearch
