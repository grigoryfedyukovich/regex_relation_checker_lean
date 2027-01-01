import RegexRel.OneReader.RelationDispatchProductAttemptExact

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

/-! Preserve every immutable owner, popped id and live iterator
across the actual product attempt. Memory event log is returned too. -/
def pAttemptStable (s t : Store) : Prop :=
  t 1 = s 1 ∧ t 2 = s 2 ∧ t 3 = s 3 ∧ t 4 = s 4 ∧ t 5 = s 5 ∧ t 6 = s 6 ∧
  t 26 = s 26 ∧ t 68 = s 68 ∧ t 84 = s 84 ∧
  t 505 = s 505 ∧ t 506 = s 506 ∧ t 507 = s 507 ∧
  t cursorSlot = s cursorSlot ∧ t clockSlot = s clockSlot

def pAttemptPost (q : ProductQuery) (l r : Nfa) (st : State (.product q l r)) (s : Store)
    (log : List Val) (t : Store) : Prop :=
  pStateMatches q l r st t ∧ pAttemptStable s t ∧ ∃ more, t dropSlot = .node "Drops" (log++more)

theorem pAt66_stable (q : ProductQuery) (l r : Nfa) (st : State (.product q l r)) (s : Store)
    (parent : Nat) (next : List Nat × List Nat) :
    pAttemptStable s (pAt66 q l r s st.generated parent next st.store.visited) := by
  cases se : pSeen q l r st.store.visited next <;>
    simp [pAttemptStable,pAt66,pAt65,pBeforeClone,pAt64,pAt63,pAt62,pBeforeSecondIndex,pAt61,pAt60,
    pAt59,pBeforeIndex,pAt58,Store.set,cursorSlot,clockSlot,se]

theorem product_duplicate_preserve {img q l r svc st parent c s} (h : ProductAttemptFrame q l r st parent c s)
    (next : List Nat × List Nat) (se : pSeen q l r st.store.visited next = true) (log : List Val)
    (j : s dropSlot = .node "Drops" log) :
    Reaches (proofWorld img (.product q l r) svc) productCode [66,68,48]
      (pAt66 q l r s st.generated parent next st.store.visited)
      (pAttemptPost q l r {st with generated := st.generated+1} s log) := by
  let t := pAt66 q l r s st.generated parent next st.store.visited
  obtain ⟨hn,hk,hq,hgen,h83,h89,hp,hc,hcf,hr,hj⟩ := pAt66_state h next
  have br : t 110 = .bool false := by simpa [t,se] using h89
  have dp : t dropSlot = .node "Drops" log := by simpa [t,j] using hj
  apply Reaches.step rfl (product_branch66 (img:=img) (q:=q) (l:=l) (r:=r) (svc:=svc) br)
  apply Reaches.step rfl (product_duplicate68 h83 dp)
  apply Reaches.stop
  have stable := pAt66_stable q l r st s parent next
  change pAttemptStable s t at stable
  obtain ⟨s1,s2,s3,s4,s5,s6,s26,s68,s84,s505,s506,s507,sc,sl⟩ := stable
  refine ⟨?_,?_,[.node "Drop" [.ref 99 [],RelationKeys.product next.1 next.2]],?_⟩
  · simp [pStateMatches,productDuplicateDrop,Store.set,dropSlot,hn,hk,hq,hgen,pWithInserted,se]
  · simpa [pAttemptStable,productDuplicateDrop,Store.set,dropSlot,cursorSlot,clockSlot] using pAt66_stable q l r st s parent next
  · simp [productDuplicateDrop,Store.set,dropSlot]

theorem product_fresh_limit_preserve {img q l r svc st parent c s cap a cfgRest}
    (h : ProductAttemptFrame q l r st parent c s) (next : List Nat × List Nat)
    (se : pSeen q l r st.store.visited next = false) (ref : s 4 = .ref 507 [])
    (cfg : s 507 = .node "Config" (a :: .nat cap :: cfgRest))
    (full : cap ≤ st.store.nodes.length) (log : List Val) (j : s dropSlot = .node "Drops" log) :
    Reaches (proofWorld img (.product q l r) svc) productCode [66,67,69,70]
      (pAt66 q l r s st.generated parent next st.store.visited)
      (pAttemptPost q l r (pFreshState st next) s log) := by
  let t := pAt66 q l r s st.generated parent next st.store.visited
  obtain ⟨hn,hk,hq,hgen,h83,h89,hp,hc,hcf,hr,hj⟩ := pAt66_state h next
  have stable := pAt66_stable q l r st s parent next
  change pAttemptStable s t at stable
  obtain ⟨s1,s2,s3,s4,s5,s6,s26,s68,s84,s505,s506,s507,sc,sl⟩ := stable
  have post : pAttemptPost q l r (pFreshState st next) s log
      (pCap69 (pLength67 t st.store.nodes.length) cap st.store.nodes.length) := by
    refine ⟨?_,?_,[],?_⟩
    · simp [pStateMatches,pFreshState,pCap69,pLength67,Store.set,t,hn,hk,hq,hgen,pWithInserted,se]
      rfl
    · simp [pAttemptStable,pCap69,pLength67,Store.set,cursorSlot,clockSlot,
        s1,s2,s3,s4,s5,s6,s26,s68,s84,s505,s506,s507,show t 500 = s 500 from sc,show t 501 = s 501 from sl]
    · simp [pCap69,pLength67,Store.set,dropSlot,show t 502 = s 502 from hj,show s 502 = .node "Drops" log from j]
  have tail : Reaches (proofWorld img (.product q l r) svc) productCode
      ((if cap ≤ st.store.nodes.length then 70 else 73)::[])
      (pCap69 (pLength67 t st.store.nodes.length) cap st.store.nodes.length)
      (pAttemptPost q l r (pFreshState st next) s log) := Reaches.stop post
  simpa [full,t] using product_fresh_cap_path h next se ref cfg _ [] tail

theorem product_fresh_queue_preserve {img q l r svc st parent c s cap a cfgRest}
    (h : ProductAttemptFrame q l r st parent c s) (next : List Nat × List Nat)
    (se : pSeen q l r st.store.visited next = false) (ref : s 4 = .ref 507 [])
    (cfg : s 507 = .node "Config" (a :: .nat cap :: cfgRest))
    (room : ¬ cap ≤ st.store.nodes.length) (log : List Val) (j : s dropSlot = .node "Drops" log) :
    Reaches (proofWorld img (.product q l r) svc) productCode [66,67,69,73,74,75,48]
      (pAt66 q l r s st.generated parent next st.store.visited)
      (pAttemptPost q l r (pQueuedState st next parent c) s log) := by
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
  have stable := pAt66_stable q l r st s parent next
  change pAttemptStable s t at stable
  obtain ⟨s1,s2,s3,s4,s5,s6,s26,s68,s84,s505,s506,s507,sc,sl⟩ := stable
  have post : pAttemptPost q l r (pQueuedState st next parent c) s log t39 := by
    refine ⟨?_,?_,[],?_⟩
    · simp [pStateMatches,pQueuedState,pFreshState,t39,t63,t62,t57,t,count,xs,pAfterQueue,
        pAfterPush,pPushFrame,pLength73,pCap69,pLength67,Store.set,hk,hgen,
        productNodes,RelationActualNodes.nodesVal,RelationActualNodes.nodeVal,RelationKeys.encode,pWithInserted,se]
    · simp [pAttemptStable,t39,t63,t62,t57,pAfterQueue,pAfterPush,pPushFrame,pLength73,pCap69,pLength67,Store.set,
        cursorSlot,clockSlot,s1,s2,s3,s4,s5,s6,s26,s68,s84,s505,s506,s507,show t 500 = s 500 from sc,show t 501 = s 501 from sl]
    · simp [t39,t63,t62,t57,pAfterQueue,pAfterPush,pPushFrame,pLength73,pCap69,pLength67,Store.set,
        dropSlot,show t 502 = s 502 from hj,show s 502 = .node "Drops" log from j]
  have suffix : Reaches (proofWorld img (.product q l r) svc) productCode [73,74,75,48] t57
      (pAttemptPost q l r (pQueuedState st next parent c) s log) := by
    have ln := product_len73 (img:=img) (q:=q) (l:=l) (r:=r) (svc:=svc) node57
    change advance (proofWorld img (.product q l r) svc) productCode[73] t57 = some (74,pLength73 t57 (st.store.nodes.map (RelationActualNodes.nodeVal (RelationKeys.encode (.product q l r)))).length) at ln
    rw [List.length_map] at ln
    apply Reaches.step rfl ln
    apply Reaches.step rfl (product_push74 node62 key62 parent62 letter62)
    apply Reaches.step rfl (product_queue75 q63 id63)
    exact Reaches.stop post
  have cont : Reaches (proofWorld img (.product q l r) svc) productCode
      ((if cap ≤ st.store.nodes.length then 70 else 73)::[74,75,48]) t57
      (pAttemptPost q l r (pQueuedState st next parent c) s log) := by simpa [room] using suffix
  simpa [room,t57,t,count] using product_fresh_cap_path h next se ref cfg _ [74,75,48] cont

theorem productAttempt_preserves {img q l r svc st parent c s cap a cfgRest}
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
      (pAttemptPost q l r (pAttemptState o) s log) := by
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
          exact product_fresh_limit_preserve h next se ref cfg full log j
        · simp [se,full,next] at model
          subst o
          apply product_attempt_prefix h bound checks lv rv gate cg n found lc rc next ls rs
          exact product_fresh_queue_preserve h next se ref cfg full log j
      · simp [se,next] at model
        subst o
        apply product_attempt_prefix h bound checks lv rv gate cg n found lc rc next ls rs
        exact product_duplicate_preserve h next se log j


end RegexRel.OneReader.RelationSearch
