import RegexRel.OneReader.RelationDispatchProductAttemptTail
import RegexRel.SourceRelation.Search

/-! The pinned first-party product-relation successor attempt refines the
independent source search model. The unsuccessful capacity branch reaches
the exact native report constructor boundary; the continuing branches
return to the actual representative iterator block. -/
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

def pStateMatches (q : ProductQuery) (l r : Nfa) (st : State (.product q l r)) (s : Store) : Prop :=
  s 11 = productNodes (.product q l r) st.store ∧
  s 17 = visited (.product q l r) st.store.visited ∧
  s 20 = queue st.store.queue ∧ s 22 = .nat st.generated

def pActualAttemptPath (o : Attempt (.product q l r)) : List Nat :=
  [57,58,59,60,61,62,63,64,65,66] ++ match o with
  | .duplicate _ => [68,48]
  | .limit _ => [67,69,70]
  | .queued _ _ => [67,69,73,74,75,48]

def pAttemptState : Attempt (.product q l r) → State (.product q l r)
  | .duplicate st | .limit st | .queued _ st => st

theorem product_attempt_prefix {img q l r svc st parent c s} (h : ProductAttemptFrame q l r st parent c s)
    (bound : st.generated+1 < 2^64)
    (checks : NfaChecks img) (lv : NfaWF (graphReserve l) l) (rv : NfaWF (graphReserve r) r)
    (gate : RelationKeys.gate img (.product q l r) = true)
    (cg : (RelationKeys.cloneId (.product q l r)).body.check img = true)
    (n : Node (.product q l r)) (found : nodeAt st.store parent = some n)
    (lc : RustNfaSubset.Canonical l.states.length n.key.1)
    (rc : RustNfaSubset.Canonical r.states.length n.key.2) (next : List Nat × List Nat)
    (ls : RustNfaStep.step l l.states.length n.key.1 (RustDebugChar.ofChar c) = some next.1)
    (rs : RustNfaStep.step r r.states.length n.key.2 (RustDebugChar.ofChar c) = some next.2)
    (rest : List Nat) (P : Store → Prop)
    (tail : Reaches (proofWorld img (.product q l r) svc) productCode (66::rest)
      (pAt66 q l r s st.generated parent next st.store.visited) P) :
    Reaches (proofWorld img (.product q l r) svc) productCode ([57,58,59,60,61,62,63,64,65,66]++rest) s P := by
  apply Reaches.step rfl (product_counter57 h bound)
  apply Reaches.step rfl (product_readIndex58 h n found)
  apply Reaches.step rfl (product_leftKey59 img q l r svc s st.generated parent)
  apply Reaches.step rfl (product_leftStep60 h checks lv n found lc next.1 ls)
  apply Reaches.step rfl (product_readIndex61 h n found next.1)
  apply Reaches.step rfl (product_rightKey62 img q l r svc s st.generated parent next.1)
  apply Reaches.step rfl (product_rightStep63 h checks rv n found rc next.1 next.2 rs)
  apply Reaches.step rfl (product_clone64 h cg next)
  exact Reaches.step rfl (product_insert65 h gate next) tail

def pFreshState {q l r} (st : State (.product q l r)) (next : List Nat × List Nat) : State (.product q l r) :=
  {st with generated := st.generated+1,store := {st.store with visited := st.store.visited++[next]}}

def pQueuedState {q l r} (st : State (.product q l r)) (next : List Nat × List Nat) (parent : Nat) (c : Char) : State (.product q l r) :=
  {pFreshState st next with store := {(pFreshState st next).store with
    nodes := st.store.nodes ++ [⟨next,some (parent,RustDebugChar.ofChar c)⟩],
    queue := st.store.queue ++ [st.store.nodes.length]}}

theorem pAt66_state {q l r st parent c s} (h : ProductAttemptFrame q l r st parent c s) (next : List Nat × List Nat) :
    let t := pAt66 q l r s st.generated parent next st.store.visited
    t 11 = productNodes (.product q l r) st.store ∧
    t 17 = visited (.product q l r) (pWithInserted q l r st.store.visited next) ∧
    t 20 = queue st.store.queue ∧ t 22 = .nat (st.generated+1) ∧
    t 99 = RelationKeys.product next.1 next.2 ∧ t 110 = .bool (!pSeen q l r st.store.visited next) ∧
    t 26 = .nat parent ∧ t 88 = .char c ∧ t 4 = s 4 ∧ t 507 = s 507 ∧ t dropSlot = s dropSlot := by
  cases se : pSeen q l r st.store.visited next <;>
    simp [pAt66,pAt65,pBeforeClone,pAt64,pAt63,pAt62,pBeforeSecondIndex,pAt61,pAt60,pAt59,pBeforeIndex,pAt58,Store.set,
      h.nodes,h.keys,h.fifo,h.counter,h.popped,h.letter,pWithInserted,se,dropSlot]

theorem product_duplicate_path {img q l r svc st parent c s} (h : ProductAttemptFrame q l r st parent c s)
    (next : List Nat × List Nat) (se : pSeen q l r st.store.visited next = true) (log : List Val)
    (j : s dropSlot = .node "Drops" log) :
    Reaches (proofWorld img (.product q l r) svc) productCode [66,68,48]
      (pAt66 q l r s st.generated parent next st.store.visited)
      (fun t => pStateMatches q l r {st with generated := st.generated+1} t ∧
        t 99 = .released ∧ t dropSlot = .node "Drops" (log++[.node "Drop" [.ref 99 [],RelationKeys.product next.1 next.2]])) := by
  let t := pAt66 q l r s st.generated parent next st.store.visited
  obtain ⟨hn,hk,hq,hgen,h83,h89,hp,hc,hcf,hr,hj⟩ := pAt66_state h next
  have br : t 110 = .bool false := by simpa [t,se] using h89
  have dp : t dropSlot = .node "Drops" log := by simpa [t,j] using hj
  apply Reaches.step rfl (product_branch66 (img:=img) (q:=q) (l:=l) (r:=r) (svc:=svc) br)
  apply Reaches.step rfl (product_duplicate68 h83 dp)
  apply Reaches.stop
  simp [pStateMatches,productDuplicateDrop,Store.set,dropSlot,hn,hk,hq,hgen,pWithInserted,se]

theorem product_fresh_cap_path {img q l r svc st parent c s cap a cfgRest}
    (h : ProductAttemptFrame q l r st parent c s) (next : List Nat × List Nat)
    (se : pSeen q l r st.store.visited next = false) (ref : s 4 = .ref 507 [])
    (cfg : s 507 = .node "Config" (a :: .nat cap :: cfgRest))
    (P : Store → Prop) (tail : List Nat)
    (cont : Reaches (proofWorld img (.product q l r) svc) productCode
       ((if cap ≤ st.store.nodes.length then 70 else 73)::tail)
       (pCap69 (pLength67 (pAt66 q l r s st.generated parent next st.store.visited) st.store.nodes.length) cap st.store.nodes.length) P) :
    Reaches (proofWorld img (.product q l r) svc) productCode
       ([66,67,69]++((if cap ≤ st.store.nodes.length then 70 else 73)::tail))
       (pAt66 q l r s st.generated parent next st.store.visited) P := by
  let t := pAt66 q l r s st.generated parent next st.store.visited
  obtain ⟨hn,hk,hq,hgen,h83,h89,hp,hc,hcf,hr,hj⟩ := pAt66_state h next
  have br : t 110 = .bool true := by simpa [t,se] using h89
  have node : t 11 = .node "slice" (st.store.nodes.map (RelationActualNodes.nodeVal (RelationKeys.encode (.product q l r)))) := hn
  apply Reaches.step rfl (product_branch66 (img:=img) (q:=q) (l:=l) (r:=r) (svc:=svc) br)
  have ln := product_len67 (img:=img) (q:=q) (l:=l) (r:=r) (svc:=svc) node
  rw [List.length_map] at ln
  apply Reaches.step rfl ln
  have h94 : (pLength67 t st.store.nodes.length) 115 = .nat st.store.nodes.length := by simp [pLength67,Store.set]
  have r : (pLength67 t st.store.nodes.length) 4 = .ref 507 [] := by simp [pLength67,Store.set,t,hcf,ref]
  have c : (pLength67 t st.store.nodes.length) 507 = .node "Config" (a :: .nat cap :: cfgRest) := by simp [pLength67,Store.set,t,hr,cfg]
  exact Reaches.step rfl (product_capBranch69 h94 r c) cont

end RegexRel.OneReader.RelationSearch
