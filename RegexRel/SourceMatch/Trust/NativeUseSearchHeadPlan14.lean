module

public import RegexRel.SourceMatch.Trust.NativeUseSearchDrive14

/-! Derive the outer driver's physical head arm from its queue image.
    Popping preserves both the old node table and the visited keys,
    and the logical queue image advances by the same front ID. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchHeadPlan14

open NativeUseSearchCaller14 (HeadAt)
open NativeUseSearchCommitGrowth14 (StateAt)
open NativeUseSearchDrive14 (Context Cursor head)
open NativeUseSearchQueue14 (Descriptor)
open NativeUseSearchQueueStore14 (Outside layout64)
open NativeUseSearchSupply14 (Current)
open RustSearchMachine (Profile Query)
open RustSearchStorage (Store Node nodeAt)

theorem pop_ready {query : Query} {profile : Profile query} {cap id : Nat}
    {before : RustSearchInit.State query} {tail : List Nat}
    (ready : RustSearchExpand.Ready profile cap before) (pending : before.store.queue = id::tail) :
    RustSearchExpand.Ready profile cap (RustSearchExpand.poll {before with store := {before.store with queue := tail}}) := by
  have shrank : tail.length ≤ before.store.queue.length := by rw [pending]; simp
  let well := ready.store
  refine ⟨⟨well.nodesFit,well.keysFit,shrank.trans well.queueFits,well.uniqueNodes,well.uniqueKeys,
      well.admitted,?_ ,well.synchronized,well.pendingNew⟩,
    ⟨ready.parents.root,ready.parents.child⟩,
    ⟨ready.edges.initialized,ready.edges.connected⟩,ready.counts,shrank.trans ready.queue⟩
  intro next member
  exact well.queued next (pending ▸ List.mem_cons_of_mem id member)

structure Geometry {query : Query} {rows : List String} (ctx : Context query rows)
    (cursor : Cursor) (q : Descriptor) (timeout : Nat) (before : RustSearchInit.State query) : Prop where
  head : HeadAt cursor.arena.u ctx.scan.layout.storage.queue ctx.scan.layout.storage.table
    ctx.scan.layout.clock timeout query ctx.scan.views before.store
  apart : NativeUseSearchCaller14.Apart cursor.arena.u ctx.scan.layout.storage.queue
    ctx.scan.layout.storage.table ctx.scan.layout.clock query ctx.scan.views
  physical : StateAt cursor.arena.u ctx.scan.layout.storage q cursor.addresses before.store
  visitedApart : ∀ a ∈ cursor.addresses, ∀ p, NativeUseSearchKey14.KeyByte query cursor.arena.u a p →
    Outside (layout64 ctx.scan.layout.storage.queue) p
  observations : cursor.observations = before.observations

def expected {query : Query} (current : Current) (store : Store query) (node : Node query)
    (id elapsed timeout : Nat) : Option NativeUseSearchCaller14.Dispatch :=
  if 1000000*timeout ≤ elapsed then some (.timeout current (NativeUseSearchCaller14.timeoutBlock query))
  else (RustSearchMachine.queryBad query node.key).bind (fun accepts =>
    if accepts then (RustSearchWitness.witnessText store id).map
      (fun word => .found current word (NativeUseSearchAccept14.foundBlock query))
    else some (.expand current (NativeUseSearchAccept14.expandBlock query)))

structure Popped {query : Query} {rows : List String} (ctx : Context query rows) (cursor : Cursor)
    (before : RustSearchInit.State query) (id timeout cap : Nat) (tail : List Nat)
    (current : Current) (node : Node query) (q : Descriptor) : Prop where
  selected : nodeAt before.store id = some node
  index : current.id = id
  typed : RustSearchStorage.queuePop before.store = some (id,{before.store with queue := tail})
  ready : RustSearchExpand.Ready ctx.scan.profile cap
    (RustSearchExpand.poll {before with store := {before.store with queue := tail}})
  physical : StateAt current.state ctx.scan.layout.storage q cursor.addresses {before.store with queue := tail}
  afterHead : HeadAt current.state ctx.scan.layout.storage.queue ctx.scan.layout.storage.table
    ctx.scan.layout.clock timeout query ctx.scan.views {before.store with queue := tail}
  owners : current.state.owners = cursor.arena.u.owners
  bytes : ∀ p, Outside (layout64 ctx.scan.layout.storage.queue) p → current.state.bytes p = cursor.arena.u.bytes p
  ran : head ctx cursor = expected current before.store node id (ctx.scan.clock before.observations) timeout

theorem head_some {query : Query} {rows : List String} {ctx : Context query rows} {cursor : Cursor}
    {q : Descriptor} {timeout cap id : Nat} {before : RustSearchInit.State query} {tail : List Nat}
    (geometry : Geometry ctx cursor q timeout before)
    (ready : RustSearchExpand.Ready ctx.scan.profile cap before)
    (pending : before.store.queue = id::tail) :
    ∃ current node q', Popped ctx cursor before id timeout cap tail current node q' := by
  obtain ⟨current,node,index,selected,_,after,owners,frame,ran⟩ :=
    NativeUseSearchCaller14.head_some (elapsed := ctx.scan.clock cursor.observations)
      ctx.accept geometry.head geometry.apart ready.store pending
  obtain ⟨next,queue,_⟩ := after.ring.ring
  have visited := geometry.physical.visited.frame
    (fun a member p hit => frame p (geometry.visitedApart a member p hit))
  have typed := (RustSearchStorage.queue_push_pop_contract (RustSearchStorage.forCap cap)
    before.store id).2.2 id tail pending
  exact ⟨current,node,next,⟨selected,index,typed,pop_ready ready pending,
    ⟨⟨after.keys,after.parents⟩,queue,visited⟩,after,owners,frame,
    by simpa only [head,geometry.observations,expected] using ran⟩⟩

theorem timeout_trace {query : Query} {rows : List String} {ctx : Context query rows}
    {cursor : Cursor} {q : Descriptor} {timeout cap id fuel : Nat} {before : RustSearchInit.State query}
    {tail : List Nat} (geometry : Geometry ctx cursor q timeout before)
    (ready : RustSearchExpand.Ready ctx.scan.profile cap before)
    (pending : before.store.queue = id::tail)
    (late : 1000000*timeout ≤ ctx.scan.clock before.observations) :
    ∃ physical logical, NativeUseSearchDrive14.Trace ctx cap (1000000*timeout) (fuel+1)
      cursor before physical logical := by
  obtain ⟨current,node,next,popped⟩ := head_some geometry ready pending
  have ran : head ctx cursor = some (.timeout current (NativeUseSearchCaller14.timeoutBlock query)) := by
    simpa [expected,late] using popped.ran
  have taken : RustSearchStorage.queuePop before.store = some (current.id,{before.store with queue := tail}) := by
    simpa [popped.index] using popped.typed
  exact ⟨_,_,.timeoutHead ran taken late⟩

theorem found_trace {query : Query} {rows : List String} {ctx : Context query rows}
    {cursor : Cursor} {q : Descriptor} {timeout cap id fuel : Nat} {before : RustSearchInit.State query}
    {tail : List Nat} {matched : Node query} (geometry : Geometry ctx cursor q timeout before)
    (ready : RustSearchExpand.Ready ctx.scan.profile cap before)
    (pending : before.store.queue = id::tail)
    (selected : nodeAt before.store id = some matched)
    (live : ctx.scan.clock before.observations < 1000000*timeout)
    (hit : RustSearchMachine.queryBad query matched.key = some true) :
    ∃ physical logical, NativeUseSearchDrive14.Trace ctx cap (1000000*timeout) (fuel+1)
      cursor before physical logical := by
  obtain ⟨current,node,next,popped⟩ := head_some geometry ready pending
  cases Option.some.inj (selected.symm.trans popped.selected)
  have inside := (List.getElem?_eq_some_iff.mp selected).1
  obtain ⟨word,reconstructed,_,_⟩ :=
    RustSearchWitness.reconstruct_admitted before.store ready.parents id inside
  have text : RustSearchWitness.witnessText before.store id = some (RustSearchWitness.encode word) := by
    simp [RustSearchWitness.witnessText,reconstructed]
  have ran : head ctx cursor = some (.found current (RustSearchWitness.encode word)
      (NativeUseSearchAccept14.foundBlock query)) := by
    simpa [expected,Nat.not_le_of_gt live,hit,text] using popped.ran
  have active : NativeUseSearchDrive14.Active ctx (1000000*timeout) before current {before.store with queue := tail} matched := by
    refine ⟨by simpa [popped.index] using popped.typed,live,?_⟩
    rw [popped.index]
    exact selected
  have witness : RustSearchWitness.reconstruct
      (RustSearchExpand.poll {before with store := {before.store with queue := tail}}).store current.id = some word := by
    rw [popped.index]
    exact (RustSearchCoverage.earlier_witness_preserved before.store {before.store with queue := tail}
      id ready.parents inside (Nat.le_refl _) (fun _ _ => rfl)).trans reconstructed
  exact ⟨_,_,.found ran active hit witness⟩

theorem expand_head {query : Query} {rows : List String} {ctx : Context query rows} {cursor : Cursor}
    {q : Descriptor} {timeout cap id : Nat} {before : RustSearchInit.State query} {tail : List Nat}
    {matched : Node query} (geometry : Geometry ctx cursor q timeout before)
    (ready : RustSearchExpand.Ready ctx.scan.profile cap before) (pending : before.store.queue = id::tail)
    (selected : nodeAt before.store id = some matched)
    (live : ctx.scan.clock before.observations < 1000000*timeout)
    (miss : RustSearchMachine.queryBad query matched.key = some false) :
    ∃ current next, Popped ctx cursor before id timeout cap tail current matched next ∧
      head ctx cursor = some (.expand current (NativeUseSearchAccept14.expandBlock query)) ∧
      NativeUseSearchDrive14.Active ctx (1000000*timeout) before current {before.store with queue := tail} matched := by
  obtain ⟨current,node,next,popped⟩ := head_some geometry ready pending
  cases Option.some.inj (selected.symm.trans popped.selected)
  refine ⟨current,next,popped,by simpa [expected,Nat.not_le_of_gt live,miss] using popped.ran,
    ⟨by simpa [popped.index] using popped.typed,live,?_⟩⟩
  rw [popped.index]
  exact selected

end RegexRel.SourceMatch.Trust.NativeUseSearchHeadPlan14
