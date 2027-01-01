import RegexRel.OneReader.RelationDispatchProductOutgoingCommon
import RegexRel.OneReader.RelationDispatchProductExpandExact

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key ProductQuery Valid)
open RustNfaArena
open RustSearchInit (State)
open RustSearchStorage (Node nodeAt)
open RustSearchExpand (Ready Result Account)
open RustAstAdapter (CheckedSet)
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

theorem product_pop_ready {q l r profile cap st id tail}
    (safe : Ready (query:=.product q l r) profile cap st) (shape : st.store.queue = id::tail) :
    Ready profile cap (productObservedHead st tail) := by
  have shrank : tail.length ≤ st.store.queue.length := by rw [shape]; simp
  let former := safe.store
  refine ⟨⟨former.nodesFit, former.keysFit, shrank.trans former.queueFits, former.uniqueNodes,
    former.uniqueKeys, former.admitted, ?_, former.synchronized, former.pendingNew⟩,
    ⟨safe.parents.root, safe.parents.child⟩, ⟨safe.edges.initialized, safe.edges.connected⟩,
    safe.counts, shrank.trans safe.queue⟩
  intro head used
  exact former.queued head (shape ▸ List.mem_cons_of_mem id used)

theorem product_ready_key {q l r profile cap st id n}
    (ready : Ready (query:=.product q l r) profile cap st)
    (found : nodeAt st.store id = some n) : Valid (.product q l r) n.key :=
  ready.store.admitted n.key
    ((ready.store.synchronized n.key).mpr (.inl (List.mem_map_of_mem (List.mem_of_getElem? found))))

theorem product_source_expand_account {q l r profile cap parent deadline svc letters st n out}
    (ready : Ready (query:=.product q l r) profile cap st) (found : nodeAt st.store parent = some n)
    (bound : st.generated + letters.length < 2^64)
    (ran : SourceRelation.Search.expand profile cap parent deadline (productObservation svc) letters st = some out) :
    Account profile cap st letters out := by
  have live : SourceRelation.Search.Live cap st :=
    ⟨ready.store.nodesFit,ready.counts,ready.queue⟩
  have equal := (SourceRelation.Search.expand_agrees profile cap parent deadline (productObservation svc) letters st live).1
  obtain ⟨result,actual,account⟩ := RustSearchExpand.expand_prefix_invariant profile cap parent deadline
    (2^64-1) (productObservation svc) letters st n ready found (by omega)
  rw [← equal,ran] at actual
  cases actual
  exact account

/-- The two source-side label lists are exactly the ordered product
outgoing list used by expandAt. -/
theorem product_outgoing_source {q l r} (key : Key (.product q l r)) (valid : Valid (.product q l r) key) :
    ∃ ll rr : List CheckedSet, RustNfaOutgoing.outgoing l key.1 = some ll ∧
      RustNfaOutgoing.outgoing r key.2 = some rr ∧
      RustSearchExpand.outgoing (.product q l r) key = some (ll++rr) := by
  obtain ⟨rowsL,_,hl,_⟩ := RustNfaOutgoing.outgoing_contract l key.1 valid.1
  obtain ⟨rowsR,_,hr,_⟩ := RustNfaOutgoing.outgoing_contract r key.2 valid.2
  exact ⟨RustNfaOutgoing.labels rowsL,RustNfaOutgoing.labels rowsR,hl,hr,RustNfaOutgoing.product_order _ _ _ _ _ _ hl hr⟩

end RegexRel.OneReader.RelationSearch
