import RegexRel.OneReader.RelationSingleAttemptPath

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key)
open RustNfaArena
open RustSearchInit (State)
open RustSearchStorage (Node nodeAt)
open RustSearchSuccessor (Attempt)
open RelationSearchCapture (singleCode)
open TimedWorker (graphReserve NfaChecks)
open RelationFrontend (Reaches)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem fresh_limit_path {img g svc st parent c s cap a cfgRest}
    (h : SingleAttemptFrame g st parent c s) (next : List Nat)
    (se : seen g st.store.visited next = false) (ref : s 2 = .ref 507 [])
    (cfg : s 507 = .node "Config" (a :: .nat cap :: cfgRest))
    (full : cap ≤ st.store.nodes.length) :
    Reaches (proofWorld img (.single g) svc) singleCode [54,55,57,58]
      (at54 g s st.generated parent next st.store.visited)
      (stateMatches g (freshState st next)) := by
  let t := at54 g s st.generated parent next st.store.visited
  obtain ⟨hn,hk,hq,hgen,h83,h89,hp,hc,hcf,hr,hj⟩ := at54_state h next
  have post : stateMatches g (freshState st next)
      (cap57 (length55 t st.store.nodes.length) cap st.store.nodes.length) := by
    simp [stateMatches,freshState,cap57,length55,Store.set,t,hn,hk,hq,hgen,withInserted,se]
    rfl
  have tail : Reaches (proofWorld img (.single g) svc) singleCode
      ((if cap ≤ st.store.nodes.length then 58 else 61)::[])
      (cap57 (length55 t st.store.nodes.length) cap st.store.nodes.length)
      (stateMatches g (freshState st next)) := Reaches.stop post
  simpa [full,t] using fresh_cap_path h next se ref cfg _ [] tail

theorem fresh_queue_path {img g svc st parent c s cap a cfgRest}
    (h : SingleAttemptFrame g st parent c s) (next : List Nat)
    (se : seen g st.store.visited next = false) (ref : s 2 = .ref 507 [])
    (cfg : s 507 = .node "Config" (a :: .nat cap :: cfgRest))
    (room : ¬ cap ≤ st.store.nodes.length) :
    Reaches (proofWorld img (.single g) svc) singleCode [54,55,57,61,62,63,39]
      (at54 g s st.generated parent next st.store.visited)
      (stateMatches g (queuedState st next parent c)) := by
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
  have post : stateMatches g (queuedState st next parent c) t39 := by
    simp [stateMatches,queuedState,freshState,t39,t63,t62,t57,t,count,xs,afterQueue,
      afterPush,pushFrame,length61,cap57,length55,Store.set,hk,hgen,
      actualNodes,RelationActualNodes.nodesVal,RelationActualNodes.nodeVal,RelationKeys.encode,withInserted,se]
  have suffix : Reaches (proofWorld img (.single g) svc) singleCode [61,62,63,39] t57
      (stateMatches g (queuedState st next parent c)) := by
    have ln := len61 (img:=img) (g:=g) (svc:=svc) node57
    change advance (proofWorld img (.single g) svc) singleCode[61] t57 = some (62,length61 t57 (st.store.nodes.map (RelationActualNodes.nodeVal (RelationKeys.encode (.single g)))).length) at ln
    rw [List.length_map] at ln
    apply Reaches.step rfl ln
    apply Reaches.step rfl (push62 node62 key62 parent62 letter62)
    apply Reaches.step rfl (queue63 q63 id63)
    exact Reaches.stop post
  have cont : Reaches (proofWorld img (.single g) svc) singleCode
      ((if cap ≤ st.store.nodes.length then 58 else 61)::[62,63,39]) t57
      (stateMatches g (queuedState st next parent c)) := by simpa [room] using suffix
  simpa [room,t57,t,count] using fresh_cap_path h next se ref cfg _ [62,63,39] cont

/-- The independent source successor step selects the same branch and
updates the same node, visited-key, FIFO, and generated-counter values
as the original compiled body. No successor key is supplied as a
service callback. StateLimit reaches the original report boundary bb58. -/
theorem singleAttempt_exact {img g svc st parent c s cap a cfgRest} (h : SingleAttemptFrame g st parent c s)
    (bound : st.generated+1 < 2^64)
    (checks : NfaChecks img) (valid : NfaWF (graphReserve g) g)
    (gate : RelationKeys.gate img (.single g) = true)
    (cg : (RelationKeys.cloneId (.single g)).body.check img = true)
    (n : Node (.single g)) (found : nodeAt st.store parent = some n)
    (canonical : RustNfaSubset.Canonical g.states.length n.key)
    (profile : RustSearchMachine.Side g) (capacity : profile.capacity = g.states.length)
    (ref : s 2 = .ref 507 []) (cfg : s 507 = .node "Config" (a :: .nat cap :: cfgRest))
    (log : List Val) (j : s dropSlot = .node "Drops" log)
    (o : Attempt (.single g))
    (model : SourceRelation.Search.attempt profile cap st parent (RustDebugChar.ofChar c) = some o) :
    Reaches (proofWorld img (.single g) svc) singleCode (actualAttemptPath o) s
      (stateMatches g (attemptState o)) := by
  unfold SourceRelation.Search.attempt at model
  rw [show nodeAt st.store parent = some n from found] at model
  cases stepped : RustNfaStep.step g g.states.length n.key (RustDebugChar.ofChar c) with
  | none => simp [RustSearchMachine.step,capacity,stepped] at model
  | some next =>
    have look : RustSearchStorage.visitedLookup st.store next = seen g st.store.visited next := rfl
    simp only [RustSearchMachine.step,capacity,stepped,Option.bind_some,Bind.bind] at model
    rw [look] at model
    cases se : seen g st.store.visited next
    · by_cases full : cap ≤ st.store.nodes.length
      · simp [se,full] at model
        subst o
        apply attempt_prefix h bound checks valid gate cg n found canonical next stepped
        exact fresh_limit_path h next se ref cfg full
      · simp [se,full] at model
        subst o
        apply attempt_prefix h bound checks valid gate cg n found canonical next stepped
        exact fresh_queue_path h next se ref cfg full
    · simp [se] at model
      subst o
      apply attempt_prefix h bound checks valid gate cg n found canonical next stepped
      exact (duplicate_path h next se log j).post (fun _ h => h.1)

end RegexRel.OneReader.RelationSearch
