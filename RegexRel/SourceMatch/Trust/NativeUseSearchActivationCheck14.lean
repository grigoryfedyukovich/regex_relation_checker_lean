module

public import RegexRel.SourceMatch.Trust.NativeUseSearchBootCheck14
public import RegexRel.SourceMatch.Trust.NativeUseSearchExpandPlan14

/-! After the checked head pop, obtain the next expansion's active
    heap. A finite bound on its live ranges lets representative
    construction use the suffix. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchActivationCheck14

open NativeUseSearchBootCheck14 (below contained_below)
open NativeUseSearchDrive14 (Context Cursor)
open NativeUseSearchHeadPlan14 (Popped)
open NativeUseSearchLayoutCheck14 (Covered)
open NativeUseSearchQueue14 (Descriptor WordAt)
open NativeUseSearchSupply14 (Current)
open RustSearchMachine (Query)
open RustSearchStorage (Node)

def liveRanges {query : Query} {rows : List String} (ctx : Context query rows)
    (cursor : Cursor) (current : Current) (ring : Descriptor) : List NativeUseSearchLayoutCheck14.Range :=
  NativeUseSearchReadCheck14.readRegions current.state ctx.scan.layout ring cursor.addresses cursor.arena.kept
    query ctx.scan.views ++ [⟨ctx.scan.layout.generated,8⟩]

theorem active {query : Query} {rows : List String} {ctx : Context query rows} {cursor : Cursor}
    {old next : Descriptor} {before : RustSearchInit.State query} {id timeout cap : Nat}
    {tail : List Nat} {current : Current} {node : Node query}
    (headCheck : NativeUseSearchHeadCheck14.check ctx cursor old = true)
    (bounds : below cursor.arena.limit (liveRanges ctx cursor current next) = true)
    (popped : Popped ctx cursor before id timeout cap tail current node next)
    (valid : cursor.arena.Valid)
    (graph : NativeUseSearchNext14.GraphsAt cursor.arena.u cursor.arena.kept query ctx.scan.views)
    (counter : WordAt cursor.arena.u.bytes ctx.scan.layout.generated before.generated)
    (obs : cursor.observations = before.observations) :
    NativeUseSearchExpandPlan14.Active ctx cursor current next
      (RustSearchExpand.poll {before with store := {before.store with queue := tail}}) := by
  obtain ⟨active,found,generated⟩ := NativeUseSearchHeadCheck14.popped_graphs headCheck popped valid graph counter
  have store {p : Nat} (live : NativeUseSearchRegister14.StateByte current.state ctx.scan.layout.storage
      next cursor.addresses query p) : Covered (liveRanges ctx cursor current next) p := by
    obtain ⟨r,member,inside⟩ := NativeUseSearchWriteCheck14.store_covered (Or.inl live)
    exact ⟨r,List.mem_append_left _ (List.mem_append_right _ member),inside⟩
  refine ⟨active,found,popped.physical,generated,by simpa [RustSearchExpand.poll] using congrArg Nat.succ obs,?_,?_⟩
  · intro p member
    apply contained_below bounds
    rcases member with graphs | nodes
    · obtain ⟨r,inGraph,inside⟩ := NativeUseSearchReadCheck14.graphs_covered graphs
      exact ⟨r,List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ inGraph)),inside⟩
    · exact store (Or.inl nodes)
  · intro p member
    apply contained_below bounds
    rcases member with data | ⟨lo,hi⟩
    · exact store data
    · exact ⟨⟨ctx.scan.layout.generated,8⟩,List.mem_append_right _ (by simp),lo,hi⟩

end RegexRel.SourceMatch.Trust.NativeUseSearchActivationCheck14
