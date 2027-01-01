import RegexRel.OneReader.RelationDispatchProductAttemptPath

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key ProductQuery)
open RustNfaArena
open RustSearchInit (State)
open RustSearchStorage (Node nodeAt)
open RustSearchSuccessor (Attempt)
open RelationSearchCapture (productCode)
open TimedWorker (graphReserve NfaChecks)
open RelationFrontend (Reaches)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem product_fresh_limit_path {img q l r svc st parent c s cap a cfgRest}
    (h : ProductAttemptFrame q l r st parent c s) (next : List Nat × List Nat)
    (se : pSeen q l r st.store.visited next = false) (ref : s 4 = .ref 507 [])
    (cfg : s 507 = .node "Config" (a :: .nat cap :: cfgRest))
    (full : cap ≤ st.store.nodes.length) :
    Reaches (proofWorld img (.product q l r) svc) productCode [66,67,69,70]
      (pAt66 q l r s st.generated parent next st.store.visited)
      (pStateMatches q l r (pFreshState st next)) := by
  let t := pAt66 q l r s st.generated parent next st.store.visited
  obtain ⟨hn,hk,hq,hgen,h83,h89,hp,hc,hcf,hr,hj⟩ := pAt66_state h next
  have post : pStateMatches q l r (pFreshState st next)
      (pCap69 (pLength67 t st.store.nodes.length) cap st.store.nodes.length) := by
    simp [pStateMatches,pFreshState,pCap69,pLength67,Store.set,t,hn,hk,hq,hgen,pWithInserted,se]
    rfl
  have tail : Reaches (proofWorld img (.product q l r) svc) productCode
      ((if cap ≤ st.store.nodes.length then 70 else 73)::[])
      (pCap69 (pLength67 t st.store.nodes.length) cap st.store.nodes.length)
      (pStateMatches q l r (pFreshState st next)) := Reaches.stop post
  simpa [full,t] using product_fresh_cap_path h next se ref cfg _ [] tail

theorem product_fresh_queue_path {img q l r svc st parent c s cap a cfgRest}
    (h : ProductAttemptFrame q l r st parent c s) (next : List Nat × List Nat)
    (se : pSeen q l r st.store.visited next = false) (ref : s 4 = .ref 507 [])
    (cfg : s 507 = .node "Config" (a :: .nat cap :: cfgRest))
    (room : ¬ cap ≤ st.store.nodes.length) :
    Reaches (proofWorld img (.product q l r) svc) productCode [66,67,69,73,74,75,48]
      (pAt66 q l r s st.generated parent next st.store.visited)
      (pStateMatches q l r (pQueuedState st next parent c)) := by
  let t := pAt66 q l r s st.generated parent next st.store.visited
  let count := st.store.nodes.length
  let xs := st.store.nodes.map (RelationActualNodes.nodeVal (RelationKeys.encode (.product q l r)))
  let t57 := pCap69 (pLength67 t count) cap count
  let t62 := pLength73 t57 count
  let t63 := pAfterPush t62 (RelationKeys.product next.1 next.2) parent c xs
  let t39 := pAfterQueue t63 count st.store.queue
  obtain ⟨hn,hk,hq,hgen,h83,h89,hp,hc,hcf,hr,hj⟩ := pAt66_state h next
  have node57 : t57 11 = .node "slice" xs := by simp [t57,t,count,xs,pCap69,pLength67,Store.set,hn,productNodes,RelationActualNodes.nodesVal]
  have node62 : t62 11 = .node "slice" xs := by simp [t62,pLength73,Store.set,node57]
  have key62 : t62 99 = RelationKeys.product next.1 next.2 := by simp [t62,t57,t,pLength73,pCap69,pLength67,Store.set,h83]
  have parent62 : t62 26 = .nat parent := by simp [t62,t57,t,pLength73,pCap69,pLength67,Store.set,hp]
  have letter62 : t62 88 = .char c := by simp [t62,t57,t,pLength73,pCap69,pLength67,Store.set,hc]
  have q63 : t63 20 = queue st.store.queue := by simp [t63,t62,t57,t,pAfterPush,pPushFrame,pLength73,pCap69,pLength67,Store.set,hq]
  have id63 : t63 122 = .nat count := by simp [t63,t62,pAfterPush,pPushFrame,pLength73,Store.set]
  have post : pStateMatches q l r (pQueuedState st next parent c) t39 := by
    simp [pStateMatches,pQueuedState,pFreshState,t39,t63,t62,t57,t,count,xs,pAfterQueue,
      pAfterPush,pPushFrame,pLength73,pCap69,pLength67,Store.set,hk,hgen,
      productNodes,RelationActualNodes.nodesVal,RelationActualNodes.nodeVal,RelationKeys.encode,pWithInserted,se]
  have suffix : Reaches (proofWorld img (.product q l r) svc) productCode [73,74,75,48] t57
      (pStateMatches q l r (pQueuedState st next parent c)) := by
    have ln := product_len73 (img:=img) (q:=q) (l:=l) (r:=r) (svc:=svc) node57
    change advance (proofWorld img (.product q l r) svc) productCode[73] t57 = some (74,pLength73 t57 (st.store.nodes.map (RelationActualNodes.nodeVal (RelationKeys.encode (.product q l r)))).length) at ln
    rw [List.length_map] at ln
    apply Reaches.step rfl ln
    apply Reaches.step rfl (product_push74 node62 key62 parent62 letter62)
    apply Reaches.step rfl (product_queue75 q63 id63)
    exact Reaches.stop post
  have cont : Reaches (proofWorld img (.product q l r) svc) productCode
      ((if cap ≤ st.store.nodes.length then 70 else 73)::[74,75,48]) t57
      (pStateMatches q l r (pQueuedState st next parent c)) := by simpa [room] using suffix
  simpa [room,t57,t,count] using product_fresh_cap_path h next se ref cfg _ [74,75,48] cont

/-- Product attempt on the actual compiled execution, independently
selecting duplicate, state limit or queue insertion using both true
NFA step results and the derived visited table. -/
theorem productAttempt_exact {img q l r svc st parent c s cap a cfgRest}
    (h : ProductAttemptFrame q l r st parent c s) (bound : st.generated+1 < 2^64)
    (checks : NfaChecks img) (lv : NfaWF (graphReserve l) l) (rv : NfaWF (graphReserve r) r)
    (gate : RelationKeys.gate img (.product q l r) = true)
    (cg : (RelationKeys.cloneId (.product q l r)).body.check img = true)
    (n : Node (.product q l r)) (found : nodeAt st.store parent = some n)
    (lc : RustNfaSubset.Canonical l.states.length n.key.1)
    (rc : RustNfaSubset.Canonical r.states.length n.key.2)
    (profile : RustSearchMachine.Profile (.product q l r))
    (lcap : profile.1.capacity = l.states.length) (rcap : profile.2.capacity = r.states.length)
    (ref : s 4 = .ref 507 []) (cfg : s 507 = .node "Config" (a :: .nat cap :: cfgRest))
    (log : List Val) (j : s dropSlot = .node "Drops" log)
    (o : Attempt (.product q l r))
    (model : SourceRelation.Search.attempt profile cap st parent (RustDebugChar.ofChar c) = some o) :
    Reaches (proofWorld img (.product q l r) svc) productCode (pActualAttemptPath o) s
      (pStateMatches q l r (pAttemptState o)) := by
  have stepEq : RustSearchMachine.step (.product q l r) profile n.key (RustDebugChar.ofChar c) =
      (do
        let first ← RustNfaStep.step l l.states.length n.key.1 (RustDebugChar.ofChar c)
        let second ← RustNfaStep.step r r.states.length n.key.2 (RustDebugChar.ofChar c)
        return (first,second)) := by
    rcases profile with ⟨p1,p2⟩
    change p1.capacity = l.states.length at lcap
    change p2.capacity = r.states.length at rcap
    simp [RustSearchMachine.step,lcap,rcap]
  unfold SourceRelation.Search.attempt at model
  rw [show nodeAt st.store parent = some n from found] at model
  simp only [Option.bind_some,Bind.bind] at model
  rw [stepEq] at model
  cases ls : RustNfaStep.step l l.states.length n.key.1 (RustDebugChar.ofChar c) with
  | none => simp [ls] at model
  | some nl =>
    cases rs : RustNfaStep.step r r.states.length n.key.2 (RustDebugChar.ofChar c) with
    | none => simp [ls,rs] at model
    | some nr =>
      let next := (nl,nr)
      have look : RustSearchStorage.visitedLookup st.store next = pSeen q l r st.store.visited next := rfl
      simp only [ls,rs,Option.bind_some,Bind.bind,pure] at model
      change (if _ then _ else _) = some o at model
      rw [look] at model
      cases se : pSeen q l r st.store.visited next
      · by_cases full : cap ≤ st.store.nodes.length
        · simp [se,full,next] at model
          subst o
          apply product_attempt_prefix h bound checks lv rv gate cg n found lc rc next ls rs
          exact product_fresh_limit_path h next se ref cfg full
        · simp [se,full,next] at model
          subst o
          apply product_attempt_prefix h bound checks lv rv gate cg n found lc rc next ls rs
          exact product_fresh_queue_path h next se ref cfg full
      · simp [se,next] at model
        subst o
        apply product_attempt_prefix h bound checks lv rv gate cg n found lc rc next ls rs
        exact (product_duplicate_path h next se log j).post (fun _ h => h.1)

end RegexRel.OneReader.RelationSearch
