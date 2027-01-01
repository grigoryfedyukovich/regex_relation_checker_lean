import RegexRel.OneReader.RelationSinglePop

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key)
open RustNfaArena
open RustSearchInit (State)
open RustSearchStorage (Node nodeAt)
open RelationSearchCapture (singleCode)
open TimedWorker (NfaChecks vec)
open RelationFrontend (Reaches)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def headIndex (s : Store) (id : Nat) : Store := (s.set 37 (.ref 8 [])).set 36 (.ref 8 [id])

theorem headIndex17 {img g svc s st id} (h : s 8 = actualNodes (.single g) st)
    (i : s 23 = .nat id) (n : Node (.single g)) (found : nodeAt st id = some n) :
    advance (proofWorld img (.single g) svc) singleCode[17] s = some (18,headIndex s id) := by
  let t := s.set 37 (.ref 8 [])
  have read : deref t (.ref 8 []) = some (actualNodes (.single g) st) := by simp [t,deref,sub,Store.set,h]
  have idx := RelationActualNodes.actual_index (RelationKeys.encode (.single g)) st id n read found
  have called : (proofWorld img (.single g) svc).call "<Vec<analysis::SearchNode<SubsetKey>> as std::ops::Index<usize>>::index"
      [.ref 8 [],.nat id] t = some (.ref 8 [id],t) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide)]
    change (indexRef t (.ref 8 []) id).bind _ = _
    rw [idx]
    rfl
  have assigned : assignAll (proofWorld img (.single g) svc) s singleCode[17].body = some t := by
    simp [singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t]
  rw [advance,assigned]
  have r : t 37 = .ref 8 [] := by simp [t,Store.set]
  have j : t 23 = .nat id := by simp [t,Store.set,i]
  simp [singleCode,End.next,Arg.eval,load,locate,walk,sub,store,put,r,j,called,headIndex,t,i]

def headKey (s : Store) (id : Nat) : Store := (s.set 35 (.ref 8 [id,0,0])).set 34 (.ref 8 [id,0,0])

theorem headKey18 {img g svc s id} (h : s 36 = .ref 8 [id]) :
    advance (proofWorld img (.single g) svc) singleCode[18] s = some (19,headKey s id) := by
  simp [advance,singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    Store.set,h,proofWorld,world,headKey]

theorem headAccept19 {img g svc s st id} (h : s 8 = actualNodes (.single g) st)
    (k : s 34 = .ref 8 [id,0,0]) (r : s 1 = .ref 505 []) (v : s 505 = BuilderEntry.encodeNfa g)
    (n : Node (.single g)) (found : nodeAt st id = some n)
    (canonical : RustNfaSubset.Canonical g.states.length n.key)
    (checks : NfaChecks img) (b : Bool) (accepts : RustNfaSubset.accepting g n.key = some b) :
    advance (proofWorld img (.single g) svc) singleCode[19] s = some (20,s.set 33 (.bool b)) := by
  have readG : deref s (.ref 505 []) = some (BuilderEntry.encodeNfa g) := by simp [deref,sub,v]
  have f : st.nodes[id]? = some n := found
  have readK : deref s (.ref 8 [id,0,0]) = some (vec n.key) := by
    simp [deref,sub,h,actualNodes,RelationActualNodes.nodesVal,RelationActualNodes.nodeVal,
      RelationKeys.encode,RelationKeys.subset,f]
  have ac := acceptCall_exact checks readG readK canonical
  rw [accepts] at ac
  have called : (proofWorld img (.single g) svc).call "Nfa::is_accepting" [.ref 505 [],.ref 8 [id,0,0]] s =
      some (.bool b,s) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide),call_accept,ac]
    rfl
  simp [advance,singleCode,assignAll,End.next,Arg.eval,load,locate,walk,sub,store,put,k,r,called]

theorem acceptBranch20 {img g svc s b} (h : s 33 = .bool b) :
    advance (proofWorld img (.single g) svc) singleCode[20] s =
      some (if b then 21 else 31,s) := by
  cases b <;> simp [advance,singleCode,assignAll,End.next,Arg.eval,load,locate,walk,sub,truth,h]

theorem headAccept_path {img g svc s st id} (h : s 8 = actualNodes (.single g) st)
    (i : s 23 = .nat id) (r : s 1 = .ref 505 []) (v : s 505 = BuilderEntry.encodeNfa g)
    (n : Node (.single g)) (found : nodeAt st id = some n)
    (canonical : RustNfaSubset.Canonical g.states.length n.key)
    (checks : NfaChecks img) (b : Bool) (accepts : RustNfaSubset.accepting g n.key = some b) :
    Reaches (proofWorld img (.single g) svc) singleCode [17,18,19,20,if b then 21 else 31] s
      (fun t => t 33 = .bool b ∧ t 8 = actualNodes (.single g) st ∧ t 23 = .nat id) := by
  let u := headIndex s id
  let t := headKey u id
  have u36 : u 36 = .ref 8 [id] := by simp [u,headIndex,Store.set]
  have t8 : t 8 = actualNodes (.single g) st := by simp [t,u,headKey,headIndex,Store.set,h]
  have t34 : t 34 = .ref 8 [id,0,0] := by simp [t,headKey,Store.set]
  have t1 : t 1 = .ref 505 [] := by simp [t,u,headKey,headIndex,Store.set,r]
  have tg : t 505 = BuilderEntry.encodeNfa g := by simp [t,u,headKey,headIndex,Store.set,v]
  have t23 : t 23 = .nat id := by simp [t,u,headKey,headIndex,Store.set,i]
  apply Reaches.step rfl (headIndex17 h i n found)
  apply Reaches.step rfl (headKey18 u36)
  apply Reaches.step rfl (headAccept19 t8 t34 t1 tg n found canonical checks b accepts)
  have tag : (t.set 33 (.bool b)) 33 = .bool b := by simp [Store.set]
  apply Reaches.step rfl (acceptBranch20 tag)
  exact Reaches.stop (by simp [Store.set,t8,t23])

end RegexRel.OneReader.RelationSearch
