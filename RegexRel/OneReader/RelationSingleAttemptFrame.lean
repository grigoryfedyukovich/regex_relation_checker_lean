import RegexRel.OneReader.RelationSingleAttemptExact

/-! Exact native store updates for the successor paths. These stronger
postconditions allow the enclosing representative iterator and graph,
configuration, clock and drop frames to survive each actual attempt. -/
namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key)
open RustNfaArena
open RustSearchInit (State)
open RustSearchStorage (Node nodeAt)
open RelationSearchCapture (singleCode)
open RelationFrontend (Reaches)
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

def duplicateEnd {g : Nfa} (st : State (.single g)) (s : Store) (parent : Nat) (next : List Nat) (log : List Val) : Store :=
  duplicateDrop (at54 g s st.generated parent next st.store.visited) (RelationKeys.subset next) log

def limitEnd {g : Nfa} (st : State (.single g)) (s : Store) (parent : Nat) (next : List Nat) (cap : Nat) : Store :=
  cap57 (length55 (at54 g s st.generated parent next st.store.visited) st.store.nodes.length) cap st.store.nodes.length

def queuedEnd {g : Nfa} (st : State (.single g)) (s : Store) (parent : Nat) (next : List Nat) (cap : Nat) (c : Char) : Store :=
  let t := length61 (limitEnd st s parent next cap) st.store.nodes.length
  let xs := st.store.nodes.map (RelationActualNodes.nodeVal (RelationKeys.encode (.single g)))
  afterQueue (afterPush t (RelationKeys.subset next) parent c xs) st.store.nodes.length st.store.queue

theorem duplicate_store {img g svc st parent c s} (h : SingleAttemptFrame g st parent c s)
    (next : List Nat) (se : seen g st.store.visited next = true)
    (log : List Val) (j : s dropSlot = .node "Drops" log) :
    Reaches (proofWorld img (.single g) svc) singleCode [54,56,39]
      (at54 g s st.generated parent next st.store.visited) (fun t => t = duplicateEnd st s parent next log) := by
  let t := at54 g s st.generated parent next st.store.visited
  obtain ⟨hn,hk,hq,hgen,h83,h89,hp,hc,hcf,hr,hj⟩ := at54_state h next
  have br : t 89 = .bool false := by simpa [t,se] using h89
  have dp : t dropSlot = .node "Drops" log := by simpa [t,j] using hj
  apply Reaches.step rfl (branch54 br)
  apply Reaches.step rfl (duplicate56 h83 dp)
  exact Reaches.stop rfl

theorem limit_store {img g svc st parent c s cap a rest}
    (h : SingleAttemptFrame g st parent c s) (next : List Nat)
    (se : seen g st.store.visited next = false) (ref : s 2 = .ref 507 [])
    (cfg : s 507 = .node "Config" (a :: .nat cap :: rest)) (full : cap ≤ st.store.nodes.length) :
    Reaches (proofWorld img (.single g) svc) singleCode [54,55,57,58]
      (at54 g s st.generated parent next st.store.visited) (fun t => t = limitEnd st s parent next cap) := by
  have tail : Reaches (proofWorld img (.single g) svc) singleCode
      ((if cap ≤ st.store.nodes.length then 58 else 61)::[]) (limitEnd st s parent next cap)
      (fun t => t = limitEnd st s parent next cap) := Reaches.stop rfl
  simpa [full,limitEnd] using fresh_cap_path h next se ref cfg _ [] tail

theorem queue_store {img g svc st parent c s cap a rest}
    (h : SingleAttemptFrame g st parent c s) (next : List Nat)
    (se : seen g st.store.visited next = false) (ref : s 2 = .ref 507 [])
    (cfg : s 507 = .node "Config" (a :: .nat cap :: rest)) (room : ¬ cap ≤ st.store.nodes.length) :
    Reaches (proofWorld img (.single g) svc) singleCode [54,55,57,61,62,63,39]
      (at54 g s st.generated parent next st.store.visited) (fun t => t = queuedEnd st s parent next cap c) := by
  let t := at54 g s st.generated parent next st.store.visited
  let count := st.store.nodes.length
  let xs := st.store.nodes.map (RelationActualNodes.nodeVal (RelationKeys.encode (.single g)))
  let t57 := cap57 (length55 t count) cap count
  let t62 := length61 t57 count
  let t63 := afterPush t62 (RelationKeys.subset next) parent c xs
  let t39 := afterQueue t63 count st.store.queue
  obtain ⟨hn,hk,hq,hgen,h83,h89,hp,hc,hcf,hr,hj⟩ := at54_state h next
  have node57 : t57 8 = .node "slice" xs := by simp [t57,t,count,xs,cap57,length55,Store.set,hn,actualNodes,RelationActualNodes.nodesVal]
  have node62 : t62 8 = .node "slice" xs := by simp [t62,length61,Store.set,node57]
  have key62 : t62 83 = RelationKeys.subset next := by simp [t62,t57,t,length61,cap57,length55,Store.set,h83]
  have parent62 : t62 23 = .nat parent := by simp [t62,t57,t,length61,cap57,length55,Store.set,hp]
  have letter62 : t62 72 = .char c := by simp [t62,t57,t,length61,cap57,length55,Store.set,hc]
  have q63 : t63 17 = queue st.store.queue := by simp [t63,t62,t57,t,afterPush,pushFrame,length61,cap57,length55,Store.set,hq]
  have id63 : t63 101 = .nat count := by simp [t63,t62,afterPush,pushFrame,length61,Store.set]
  have suffix : Reaches (proofWorld img (.single g) svc) singleCode [61,62,63,39] t57
      (fun t => t = queuedEnd st s parent next cap c) := by
    have ln := len61 (img:=img) (g:=g) (svc:=svc) node57
    change advance (proofWorld img (.single g) svc) singleCode[61] t57 = some (62,length61 t57 (st.store.nodes.map (RelationActualNodes.nodeVal (RelationKeys.encode (.single g)))).length) at ln
    rw [List.length_map] at ln
    apply Reaches.step rfl ln
    apply Reaches.step rfl (push62 node62 key62 parent62 letter62)
    apply Reaches.step rfl (queue63 q63 id63)
    exact Reaches.stop rfl
  have cont : Reaches (proofWorld img (.single g) svc) singleCode
      ((if cap ≤ st.store.nodes.length then 58 else 61)::[62,63,39]) t57
      (fun t => t = queuedEnd st s parent next cap c) := by simpa [room] using suffix
  simpa [room,t57,t,count] using fresh_cap_path h next se ref cfg _ [62,63,39] cont

end RegexRel.OneReader.RelationSearch
