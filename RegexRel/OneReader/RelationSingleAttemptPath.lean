import RegexRel.OneReader.RelationSingleAttemptTail
import RegexRel.SourceRelation.Search

/-! The pinned first-party single-relation successor attempt refines the
independent source search model. The unsuccessful capacity branch reaches
the exact native report constructor boundary; the continuing branches
return to the actual representative iterator block. -/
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

def stateMatches (g : Nfa) (st : State (.single g)) (s : Store) : Prop :=
  s 8 = actualNodes (.single g) st.store ∧
  s 14 = visited (.single g) st.store.visited ∧
  s 17 = queue st.store.queue ∧ s 19 = .nat st.generated

def actualAttemptPath (o : Attempt (.single g)) : List Nat :=
  [48,49,50,51,52,53,54] ++ match o with
  | .duplicate _ => [56,39]
  | .limit _ => [55,57,58]
  | .queued _ _ => [55,57,61,62,63,39]

def attemptState : Attempt (.single g) → State (.single g)
  | .duplicate st | .limit st | .queued _ st => st

theorem attempt_prefix {img g svc st parent c s} (h : SingleAttemptFrame g st parent c s)
    (bound : st.generated+1 < 2^64)
    (checks : NfaChecks img) (valid : NfaWF (graphReserve g) g)
    (gate : RelationKeys.gate img (.single g) = true)
    (cg : (RelationKeys.cloneId (.single g)).body.check img = true)
    (n : Node (.single g)) (found : nodeAt st.store parent = some n)
    (canonical : RustNfaSubset.Canonical g.states.length n.key) (next : List Nat)
    (stepped : RustNfaStep.step g g.states.length n.key (RustDebugChar.ofChar c) = some next)
    (rest : List Nat) (P : Store → Prop)
    (tail : Reaches (proofWorld img (.single g) svc) singleCode (54::rest)
      (at54 g s st.generated parent next st.store.visited) P) :
    Reaches (proofWorld img (.single g) svc) singleCode ([48,49,50,51,52,53,54]++rest) s P := by
  apply Reaches.step rfl (counter48 h bound)
  apply Reaches.step rfl (readIndex49 h n found)
  apply Reaches.step rfl (key51 h n found)
  apply Reaches.step rfl (step52 h checks valid n found canonical next stepped)
  apply Reaches.step rfl (clone52 h cg next)
  exact Reaches.step rfl (insert53 h gate next) tail

def freshState {g} (st : State (.single g)) (next : List Nat) : State (.single g) :=
  {st with generated := st.generated+1,store := {st.store with visited := st.store.visited++[next]}}

def queuedState {g} (st : State (.single g)) (next : List Nat) (parent : Nat) (c : Char) : State (.single g) :=
  {freshState st next with store := {(freshState st next).store with
    nodes := st.store.nodes ++ [⟨next,some (parent,RustDebugChar.ofChar c)⟩],
    queue := st.store.queue ++ [st.store.nodes.length]}}

theorem at54_state {g st parent c s} (h : SingleAttemptFrame g st parent c s) (next : List Nat) :
    let t := at54 g s st.generated parent next st.store.visited
    t 8 = actualNodes (.single g) st.store ∧
    t 14 = visited (.single g) (withInserted g st.store.visited next) ∧
    t 17 = queue st.store.queue ∧ t 19 = .nat (st.generated+1) ∧
    t 83 = RelationKeys.subset next ∧ t 89 = .bool (!seen g st.store.visited next) ∧
    t 23 = .nat parent ∧ t 72 = .char c ∧ t 2 = s 2 ∧ t 507 = s 507 ∧ t dropSlot = s dropSlot := by
  cases se : seen g st.store.visited next <;>
    simp [at54,at53,beforeClone,at52,at51,at50,beforeIndex,at49,Store.set,
      h.nodes,h.keys,h.fifo,h.counter,h.popped,h.letter,withInserted,se,dropSlot]

theorem duplicate_path {img g svc st parent c s} (h : SingleAttemptFrame g st parent c s)
    (next : List Nat) (se : seen g st.store.visited next = true) (log : List Val)
    (j : s dropSlot = .node "Drops" log) :
    Reaches (proofWorld img (.single g) svc) singleCode [54,56,39]
      (at54 g s st.generated parent next st.store.visited)
      (fun t => stateMatches g {st with generated := st.generated+1} t ∧
        t 83 = .released ∧ t dropSlot = .node "Drops" (log++[.node "Drop" [.ref 83 [],RelationKeys.subset next]])) := by
  let t := at54 g s st.generated parent next st.store.visited
  obtain ⟨hn,hk,hq,hgen,h83,h89,hp,hc,hcf,hr,hj⟩ := at54_state h next
  have br : t 89 = .bool false := by simpa [t,se] using h89
  have dp : t dropSlot = .node "Drops" log := by simpa [t,j] using hj
  apply Reaches.step rfl (branch54 (img:=img) (g:=g) (svc:=svc) br)
  apply Reaches.step rfl (duplicate56 h83 dp)
  apply Reaches.stop
  simp [stateMatches,duplicateDrop,Store.set,dropSlot,hn,hk,hq,hgen,withInserted,se]

theorem fresh_cap_path {img g svc st parent c s cap a cfgRest}
    (h : SingleAttemptFrame g st parent c s) (next : List Nat)
    (se : seen g st.store.visited next = false) (ref : s 2 = .ref 507 [])
    (cfg : s 507 = .node "Config" (a :: .nat cap :: cfgRest))
    (P : Store → Prop) (tail : List Nat)
    (cont : Reaches (proofWorld img (.single g) svc) singleCode
       ((if cap ≤ st.store.nodes.length then 58 else 61)::tail)
       (cap57 (length55 (at54 g s st.generated parent next st.store.visited) st.store.nodes.length) cap st.store.nodes.length) P) :
    Reaches (proofWorld img (.single g) svc) singleCode
       ([54,55,57]++((if cap ≤ st.store.nodes.length then 58 else 61)::tail))
       (at54 g s st.generated parent next st.store.visited) P := by
  let t := at54 g s st.generated parent next st.store.visited
  obtain ⟨hn,hk,hq,hgen,h83,h89,hp,hc,hcf,hr,hj⟩ := at54_state h next
  have br : t 89 = .bool true := by simpa [t,se] using h89
  have node : t 8 = .node "slice" (st.store.nodes.map (RelationActualNodes.nodeVal (RelationKeys.encode (.single g)))) := hn
  apply Reaches.step rfl (branch54 (img:=img) (g:=g) (svc:=svc) br)
  have ln := len55 (img:=img) (g:=g) (svc:=svc) node
  rw [List.length_map] at ln
  apply Reaches.step rfl ln
  have h94 : (length55 t st.store.nodes.length) 94 = .nat st.store.nodes.length := by simp [length55,Store.set]
  have r : (length55 t st.store.nodes.length) 2 = .ref 507 [] := by simp [length55,Store.set,t,hcf,ref]
  have c : (length55 t st.store.nodes.length) 507 = .node "Config" (a :: .nat cap :: cfgRest) := by simp [length55,Store.set,t,hr,cfg]
  exact Reaches.step rfl (capBranch57 h94 r c) cont

end RegexRel.OneReader.RelationSearch
