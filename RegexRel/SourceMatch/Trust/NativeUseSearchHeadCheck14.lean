module

public import RegexRel.SourceMatch.Trust.NativeUseSearchReadCheck14
public import RegexRel.SourceMatch.Trust.NativeUseSearchHeadPlan14

/-! Verify the byte geometry of a search-head pop. The checked writes
    are the cursor and length words of the deque. Needle reads,
    predecessor fields, visited keys and the graph stay separate. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchHeadCheck14

open NativeDomainOwners14 (State)
open NativeUseSearchCommitGrowth14 (StateAt)
open NativeUseSearchDrive14 (Context Cursor)
open NativeUseSearchHeadPlan14 (Geometry Popped)
open NativeUseSearchLayoutCheck14 (Covered Range avoids_of_separated keyCells separated tableRegions)
open NativeUseSearchNext14 (Views)
open NativeUseSearchQueue14 (Descriptor WordAt)
open NativeUseSearchQueueStore14 (Outside headAddress layout64 lenAddress)
open NativeUseSearchSupply14 (Current)
open RustSearchMachine (Query)
open RustSearchStorage (Node)

def needles : (query : Query) → Views query → List Range
  | .single _, v => [⟨NativeUseSearchAccept14.acceptAddress v,8⟩]
  | .product _ _ _, (a,b) => [⟨NativeUseSearchAccept14.acceptAddress a,8⟩,⟨NativeUseSearchAccept14.acceptAddress b,8⟩]

theorem needle_covered {query : Query} {views : Views query} {p : Nat}
    (live : NativeUseSearchCaller14.NeedleByte query views p) : Covered (needles query views) p := by
  cases query with
  | single _ => exact ⟨⟨NativeUseSearchAccept14.acceptAddress views,8⟩,by simp [needles],live⟩
  | product _ _ _ =>
    obtain ⟨a,b⟩ := views
    rcases live with first | second
    · exact ⟨⟨NativeUseSearchAccept14.acceptAddress a,8⟩,by simp [needles],first⟩
    · exact ⟨⟨NativeUseSearchAccept14.acceptAddress b,8⟩,by simp [needles],second⟩

def writes (queue : Nat) : List Range :=
  [⟨headAddress (layout64 queue),8⟩,⟨lenAddress (layout64 queue),8⟩]

def pendingReads {query : Query} {rows : List String} (ctx : Context query rows) (cursor : Cursor) : List Range :=
  ((tableRegions query cursor.arena.u ctx.scan.layout.storage.table ++
    keyCells query cursor.arena.u cursor.addresses) ++ needles query ctx.scan.views) ++
    [⟨ctx.scan.layout.clock.address,8⟩,⟨ctx.scan.layout.generated,8⟩]

def graphReads {query : Query} {rows : List String} (ctx : Context query rows) (cursor : Cursor) : List Range :=
  NativeUseSearchReadCheck14.owned cursor.arena.u cursor.arena.kept ++
    NativeUseSearchReadCheck14.graphs cursor.arena.u query ctx.scan.views

structure Checks {query : Query} {rows : List String} (ctx : Context query rows)
    (cursor : Cursor) (q : Descriptor) : Prop where
  queueAlignment : ctx.scan.layout.storage.queue % 8 = 0
  queueEnd : ctx.scan.layout.storage.queue+32 ≤ 2^64
  ringSeparate : NativeNormalize14.disjoint ctx.scan.layout.storage.queue 32 q.data (8*q.capacity)
  stackReads : separated (writes ctx.scan.layout.storage.queue) (pendingReads ctx cursor) = true
  arenaReads : separated (writes ctx.scan.layout.storage.queue) (graphReads ctx cursor) = true
  suffix : ctx.scan.layout.storage.queue+32 ≤ cursor.arena.limit

instance (queue : Nat) (q : Descriptor) :
    Decidable (NativeNormalize14.disjoint queue 32 q.data (8*q.capacity)) := by
  unfold NativeNormalize14.disjoint
  infer_instance

def check {query : Query} {rows : List String} (ctx : Context query rows)
    (cursor : Cursor) (q : Descriptor) : Bool :=
  let queue := ctx.scan.layout.storage.queue
  decide (queue % 8 = 0) && decide (queue+32 ≤ 2^64) &&
    decide (NativeNormalize14.disjoint queue 32 q.data (8*q.capacity)) &&
    separated (writes queue) (pendingReads ctx cursor) &&
    separated (writes queue) (graphReads ctx cursor) && decide (queue+32 ≤ cursor.arena.limit)

theorem check_sound {query : Query} {rows : List String} {ctx : Context query rows}
    {cursor : Cursor} {q : Descriptor} (checked : check ctx cursor q = true) : Checks ctx cursor q := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨alignment,limit⟩,separate⟩,pending⟩,graph⟩,suffix⟩ := checked
  exact ⟨alignment,limit,separate,pending,graph,suffix⟩

theorem avoids_pop {reads : List Range} {queue p : Nat}
    (checked : separated (writes queue) reads = true) (covered : Covered reads p) :
    Outside (layout64 queue) p :=
  let away := avoids_of_separated checked covered
  ⟨away ⟨headAddress (layout64 queue),8⟩ (by simp [writes]),
    away ⟨lenAddress (layout64 queue),8⟩ (by simp [writes])⟩

theorem pending_table {query : Query} {rows : List String} {ctx : Context query rows}
    {cursor : Cursor} {p : Nat}
    (live : NativeUseSearchKey14.TableByte query cursor.arena.u ctx.scan.layout.storage.table p ∨
      NativeUseSearchEnqueue14.ParentByte cursor.arena.u query ctx.scan.layout.storage.table p) :
    Covered (pendingReads ctx cursor) p := by
  obtain ⟨r,member,contains⟩ := NativeUseSearchLayoutCheck14.table_covered live
  exact ⟨r,List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ member)),contains⟩

theorem pending_visited {query : Query} {rows : List String} {ctx : Context query rows}
    {cursor : Cursor} {a p : Nat} (member : a ∈ cursor.addresses)
    (live : NativeUseSearchKey14.KeyByte query cursor.arena.u a p) : Covered (pendingReads ctx cursor) p := by
  obtain ⟨r,seen,contains⟩ := NativeUseSearchLayoutCheck14.cell_covered member live
  exact ⟨r,List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ seen)),contains⟩

theorem pending_needles {query : Query} {rows : List String} {ctx : Context query rows}
    {cursor : Cursor} {p : Nat} (live : NativeUseSearchCaller14.NeedleByte query ctx.scan.views p) :
    Covered (pendingReads ctx cursor) p := by
  obtain ⟨r,member,contains⟩ := needle_covered live
  exact ⟨r,List.mem_append_left _ (List.mem_append_right _ member),contains⟩

theorem geometry {query : Query} {rows : List String} {ctx : Context query rows}
    {cursor : Cursor} {q : Descriptor} {timeout : Nat} {before : RustSearchInit.State query}
    (checked : check ctx cursor q = true)
    (physical : StateAt cursor.arena.u ctx.scan.layout.storage q cursor.addresses before.store)
    (needles : NativeUseSearchAccept14.NeedlesAt cursor.arena.u query ctx.scan.views)
    (clock : WordAt cursor.arena.u.bytes ctx.scan.layout.clock.address timeout)
    (observations : cursor.observations = before.observations) :
    Geometry ctx cursor q timeout before := by
  have checks := check_sound checked
  have writable := NativeUseSearchQueueStore14.layout64_writable checks.queueAlignment checks.queueEnd
    checks.ringSeparate
  refine ⟨⟨⟨⟨q,physical.ring,writable⟩⟩,physical.nodes.keys,needles,physical.nodes.parents,clock⟩,
    ⟨?_,?_,?_,?_⟩,physical,?_,observations⟩
  · exact fun _ live => avoids_pop checks.stackReads (pending_table (Or.inl live))
  · exact fun _ live => avoids_pop checks.stackReads (pending_needles live)
  · intro p live
    have parent : NativeUseSearchEnqueue14.ParentByte cursor.arena.u query ctx.scan.layout.storage.table p := by
      cases query <;> exact live
    exact avoids_pop checks.stackReads (pending_table (Or.inr parent))
  · intro p lo hi
    exact avoids_pop checks.stackReads ⟨⟨ctx.scan.layout.clock.address,8⟩,
      List.mem_append_right _ (by simp),lo,hi⟩
  · exact fun _ member _ live => avoids_pop checks.stackReads (pending_visited member live)

theorem popped_graphs {query : Query} {rows : List String} {ctx : Context query rows}
    {cursor : Cursor} {old next : Descriptor} {before : RustSearchInit.State query}
    {id timeout cap : Nat} {tail : List Nat} {current : Current} {node : Node query}
    (checked : check ctx cursor old = true) (popped : Popped ctx cursor before id timeout cap tail current node next)
    (valid : cursor.arena.Valid)
    (graph : NativeUseSearchNext14.GraphsAt cursor.arena.u cursor.arena.kept query ctx.scan.views)
    (counter : WordAt cursor.arena.u.bytes ctx.scan.layout.generated before.generated) :
    (cursor.popped current).arena.Valid ∧
      NativeUseSearchNext14.GraphsAt current.state cursor.arena.kept query ctx.scan.views ∧
      WordAt current.state.bytes ctx.scan.layout.generated before.generated := by
  have checks := check_sound checked
  have ownersApart (p : Nat) (member : NativeUseSearchFrames14.OwnedByte cursor.arena.u cursor.arena.kept p) :
      Outside (layout64 ctx.scan.layout.storage.queue) p := by
    obtain ⟨r,seen,inside⟩ := NativeUseSearchReadCheck14.owned_covered member
    exact avoids_pop checks.arenaReads ⟨r,List.mem_append_left _ seen,inside⟩
  have graphApart (p : Nat) (member : NativeUseSearchFrames14.GraphsByte cursor.arena.u query ctx.scan.views p) :
      Outside (layout64 ctx.scan.layout.storage.queue) p := by
    obtain ⟨r,seen,inside⟩ := NativeUseSearchReadCheck14.graphs_covered member
    exact avoids_pop checks.arenaReads ⟨r,List.mem_append_right _ seen,inside⟩
  have suffixApart (p : Nat) (member : cursor.arena.limit ≤ p) :
      Outside (layout64 ctx.scan.layout.storage.queue) p := by
    have bound := checks.suffix
    unfold Outside layout64 headAddress lenAddress
    dsimp
    omega
  obtain ⟨heap,fence,graphs⟩ :=
    NativeUseSearchCaller14.popped_graphs popped.owners popped.bytes valid.heap valid.fence graph
      ownersApart graphApart suffixApart
  have exactRegistry : NativeCensusRegistry14.Exact current.state.owners cursor.arena.kept :=
    popped.owners.symm ▸ valid.exact
  have preserved : NativeUseSearchMemory14.SameBytes cursor.arena.u.bytes current.state.bytes
      ctx.scan.layout.generated 8 := by
    intro p lo hi
    exact popped.bytes p (avoids_pop checks.stackReads ⟨⟨ctx.scan.layout.generated,8⟩,
      List.mem_append_right _ (by simp),lo,hi⟩)
  exact ⟨⟨heap,fence,exactRegistry⟩,graphs,preserved.word counter⟩

end RegexRel.SourceMatch.Trust.NativeUseSearchHeadCheck14
