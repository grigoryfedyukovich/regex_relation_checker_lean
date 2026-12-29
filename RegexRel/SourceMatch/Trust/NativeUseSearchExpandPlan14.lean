module

public import RegexRel.SourceMatch.Trust.NativeUseSearchScanPlan14
public import RegexRel.SourceMatch.Trust.NativeUseSearchHeadPlan14

/-! Construct a physical expansion from the typed representative
    trace and a heap layout. Representative allocation, the scan,
    and retirement all produce their own execution receipts. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchExpandPlan14

open NativeJointScoped14 (replace)
open NativeParserStore14 (Arena)
open NativeUseCapture14 (address)
open NativeUseSearchCommitGrowth14 (StateAt)
open NativeUseSearchDrive14 (Context Cursor Expansion restored scanned)
open NativeUseSearchMemory14 (SameBytes)
open NativeUseSearchQueue14 (Descriptor WordAt)
open NativeUseSearchRegister14 (StateByte)
open NativeUseSearchScanPlan14 (CursorAt ImageAt)
open NativeUseSearchSupply14 (Current)
open RustSearchMachine (Query)
open RustSearchStorage (Node nodeAt)
open SourceRelation.Checked.CapturedKeys14 (Image)

structure Active {query : Query} {rows : List String} (ctx : Context query rows) (before : Cursor)
    (current : Current) (q : Descriptor) (logical : RustSearchInit.State query) : Prop where
  valid : (before.popped current).arena.Valid
  graphs : NativeUseSearchNext14.GraphsAt current.state before.arena.kept query ctx.scan.views
  physical : StateAt current.state ctx.scan.layout.storage q before.addresses logical.store
  counter : WordAt current.state.bytes ctx.scan.layout.generated logical.generated
  observations : before.observations+1 = logical.observations
  graphBelow : NativeUseSearchPrepare14.Below current.state ctx.scan.layout.storage.table
    before.arena.limit query ctx.scan.views
  bytesBelow : ∀ p, StateByte current.state ctx.scan.layout.storage q before.addresses query p ∨
    (ctx.scan.layout.generated ≤ p ∧ p < ctx.scan.layout.generated+8) → p < before.arena.limit

structure After {query : Query} {rows : List String} (ctx : Context query rows)
    (cursor : Cursor) (logical : RustSearchInit.State query) : Prop where
  state : ∃ q, StateAt cursor.arena.u ctx.scan.layout.storage q cursor.addresses logical.store
  counter : WordAt cursor.arena.u.bytes ctx.scan.layout.generated logical.generated
  observations : cursor.observations = logical.observations

def ResultAt {query : Query} {rows : List String} (ctx : Context query rows) :
    Expansion → RustSearchExpand.Result query → Prop
  | .complete cursor,.complete logical
  | .timeout cursor,.timeout logical _
  | .limit cursor,.limit logical _ => After ctx cursor logical
  | _,_ => False

def scanContext {query : Query} {rows : List String} (ctx : Context query rows)
    (before : Cursor) (current : Current) : NativeUseSearchScan14.Context query :=
  ctx.scanAt current.id (address (before.popped current).arena)

structure Cleanup {query : Query} {rows : List String} (ctx : Context query rows)
    (before : Cursor) (current : Current) (scratch : Arena) (physical : NativeUseSearchScan14.Report) : Prop where
  valid : (replace scratch (scanned physical).state).Valid
  descriptor : ∃ cap, NativeUseSearchDrop14.Scratch (replace scratch (scanned physical).state)
    before.arena.limit (address (before.popped current).arena) cap
  below : ∀ q logical letters, CursorAt (scanContext ctx before current) (scanned physical) q logical letters →
    ∀ p, StateByte (scanned physical).state ctx.scan.layout.storage q (scanned physical).addresses query p ∨
      (ctx.scan.layout.generated ≤ p ∧ p < ctx.scan.layout.generated+8) → p < before.arena.limit

theorem retired_after {query : Query} {rows : List String} {ctx : Context query rows}
    {before : Cursor} {current : Current} {scratch : Arena} {physical : NativeUseSearchScan14.Report}
    {logical : RustSearchInit.State query} {q : Descriptor} {letters : List Scalar}
    (image : CursorAt (scanContext ctx before current) (scanned physical) q logical letters)
    (clean : Cleanup ctx before current scratch physical) :
    After ctx ⟨NativeUseSearchDrop14.retire (replace scratch (scanned physical).state) before.arena.limit,
      (scanned physical).addresses,(scanned physical).observations⟩ logical := by
  let old := replace scratch (scanned physical).state
  let new := NativeUseSearchDrop14.retire old before.arena.limit
  have same (p : Nat) (needed :
      StateByte old.u ctx.scan.layout.storage q (scanned physical).addresses query p ∨
      (ctx.scan.layout.generated ≤ p ∧ p < ctx.scan.layout.generated+8)) :
      new.u.bytes p = old.u.bytes p :=
    NativeUseSearchDrop14.below_frame (clean.below q logical letters image p needed)
  exact ⟨⟨q,NativeUseSearchRegister14.state_frame image.physical (fun p needed => same p (Or.inl needed))⟩,
    SameBytes.word (fun p lo hi => same p (Or.inr ⟨lo,hi⟩)) image.counter,image.observations⟩

theorem restored_image {query : Query} {rows : List String} {ctx : Context query rows}
    {before : Cursor} {current : Current} {scratch : Arena} {physical : NativeUseSearchScan14.Report}
    {semantic : RustSearchExpand.Result query}
    (image : ImageAt (scanContext ctx before current) physical semantic)
    (clean : Cleanup ctx before current scratch physical) :
    ResultAt ctx (restored physical (NativeUseSearchDrop14.retire
      (replace scratch (scanned physical).state) before.arena.limit)) semantic := by
  cases physical <;> cases semantic <;>
    first
    | exact False.elim image
    | obtain ⟨q,atCursor⟩ := image
      exact retired_after atCursor clean

theorem from_prefix {bytes manifest keyRows rows}
    (im : NativeUseSearchNext14.Image bytes manifest) (keys : Image keyRows)
    {query : Query} {ctx : Context query rows} {before : Cursor} {current : Current}
    {q : Descriptor} {logical : RustSearchInit.State query} {node : Node query}
    {cap deadline : Nat} {labels : List RustAstAdapter.CheckedSet}
    {semantic : RustSearchExpand.Result query}
    {world : NativeUseSearchScan14.Cursor → Descriptor → RustSearchInit.State query → List Scalar → Prop}
    (advance : ctx.scan.advance = im.step.advance.plan) (program : ctx.scan.program = keys.program)
    (active : Active ctx before current q logical) (ready : RustSearchExpand.Ready ctx.scan.profile cap logical)
    (selected : nodeAt logical.store current.id = some node)
    (outgoing : RustSearchExpand.outgoing query node.key = some labels)
    (trace : RustSearchExpand.PrefixTrace ctx.scan.profile cap current.id deadline ctx.scan.clock logical
      (RustSearchExpand.representatives labels) semantic)
    (localRoom : address (before.popped current).arena+4 ≤ 2^64)
    (space : NativeUseSearchLetters14.Fits (address (before.popped current).arena)
      (2+2*RustNfaOutgoing.intervals labels))
    (funds : 4*(2+2*RustNfaOutgoing.intervals labels) ≤ ctx.scratchFunds before.observations)
    (geometry : NativeUseSearchScanPlan14.Geometry (scanContext ctx before current) cap deadline world)
    (startsWorld : ∀ scratch remaining, NativeUseSearchPrepare14.prepare (before.popped current).arena
        ctx.scan.layout.storage.table current.id (ctx.scratchFunds before.observations) query ctx.scan.views =
        some (scratch,remaining) →
      world ⟨scratch.u,before.addresses,before.observations+1⟩ q logical (RustSearchExpand.representatives labels))
    (finish : ∀ scratch remaining, NativeUseSearchPrepare14.prepare (before.popped current).arena
        ctx.scan.layout.storage.table current.id (ctx.scratchFunds before.observations) query ctx.scan.views =
        some (scratch,remaining) →
      ∀ physical, ImageAt (scanContext ctx before current) physical semantic →
        Cleanup ctx before current scratch physical) :
    ∃ expansion, NativeUseSearchDrive14.expand ctx before current = some expansion ∧
      RustSearchExpand.expand ctx.scan.profile cap current.id deadline ctx.scan.clock logical = some semantic ∧
      ResultAt ctx expansion semantic := by
  let a := (before.popped current).arena
  have fitFor {xs : List RustAstAdapter.CheckedSet} (got : RustSearchExpand.outgoing query node.key = some xs) :
      NativeUseSearchLetters14.Fits (address a) (2+2*RustNfaOutgoing.intervals xs) := by
    cases Option.some.inj (outgoing.symm.trans got)
    exact space
  have paidFor {xs : List RustAstAdapter.CheckedSet} (got : RustSearchExpand.outgoing query node.key = some xs) :
      4*(2+2*RustNfaOutgoing.intervals xs) ≤ ctx.scratchFunds before.observations := by
    cases Option.some.inj (outgoing.symm.trans got)
    exact funds
  obtain ⟨actual,scratch,remaining,emitted,prepared,_,_,_,iterator,_,kept⟩ :=
    NativeUseSearchPrepare14.ready ctx.scan.profile active.valid active.graphs active.physical.nodes.keys
      active.graphBelow ready selected localRoom (fun _ got => fitFor got) (fun _ got => paidFor got)
  have equal := Option.some.inj (emitted.symm.trans outgoing)
  subst actual
  have first : CursorAt (scanContext ctx before current) ⟨scratch.u,before.addresses,before.observations+1⟩
      q logical (RustSearchExpand.representatives labels) :=
    ⟨NativeUseSearchRegister14.state_frame active.physical
        (fun p needed => kept p (active.bytesBelow p (Or.inl needed))),
      iterator,SameBytes.word (fun p lo hi => kept p (active.bytesBelow p (Or.inr ⟨lo,hi⟩))) active.counter,
      active.observations⟩
  obtain ⟨physical,reaches,image⟩ := NativeUseSearchScanPlan14.trace_of_prefix
    (ctx := scanContext ctx before current) im keys advance program geometry trace first
    (startsWorld scratch remaining prepared)
  let cleanup := finish scratch remaining prepared physical image
  obtain ⟨count,held⟩ := cleanup.descriptor
  have valid := ready.store.admitted node.key ((ready.store.synchronized node.key).mpr
    (Or.inl (List.mem_map_of_mem (List.mem_of_getElem? selected))))
  have bound : (RustSearchExpand.representatives labels).length ≤ RustSearchResources.fanout query :=
    (RustSearchExpand.length_bound labels).trans (RustSearchResources.outgoing_bound query _ _ valid outgoing)
  obtain ⟨ran,typed⟩ := NativeUseSearchDrive14.expand_exact prepared selected outgoing bound reaches cleanup.valid held
  exact ⟨_,ran,typed,restored_image image cleanup⟩

structure Feasible {query : Query} {rows : List String} (ctx : Context query rows)
    (before : Cursor) (current : Current) (q : Descriptor) (logical : RustSearchInit.State query)
    (cap deadline : Nat) (labels : List RustAstAdapter.CheckedSet) (semantic : RustSearchExpand.Result query)
    (world : NativeUseSearchScan14.Cursor → Descriptor → RustSearchInit.State query → List Scalar → Prop) : Prop where
  active : Active ctx before current q logical
  ready : RustSearchExpand.Ready ctx.scan.profile cap logical
  localRoom : address (before.popped current).arena+4 ≤ 2^64
  space : NativeUseSearchLetters14.Fits (address (before.popped current).arena)
    (2+2*RustNfaOutgoing.intervals labels)
  funds : 4*(2+2*RustNfaOutgoing.intervals labels) ≤ ctx.scratchFunds before.observations
  geometry : NativeUseSearchScanPlan14.Geometry (scanContext ctx before current) cap deadline world
  startsWorld : ∀ scratch remaining, NativeUseSearchPrepare14.prepare (before.popped current).arena
      ctx.scan.layout.storage.table current.id (ctx.scratchFunds before.observations) query ctx.scan.views =
      some (scratch,remaining) →
    world ⟨scratch.u,before.addresses,before.observations+1⟩ q logical (RustSearchExpand.representatives labels)
  finish : ∀ scratch remaining, NativeUseSearchPrepare14.prepare (before.popped current).arena
      ctx.scan.layout.storage.table current.id (ctx.scratchFunds before.observations) query ctx.scan.views =
      some (scratch,remaining) →
    ∀ physical, ImageAt (scanContext ctx before current) physical semantic →
      Cleanup ctx before current scratch physical

theorem Feasible.executes {bytes manifest keyRows rows}
    (im : NativeUseSearchNext14.Image bytes manifest) (keys : Image keyRows)
    {query : Query} {ctx : Context query rows} {before : Cursor} {current : Current}
    {q : Descriptor} {logical : RustSearchInit.State query} {node : Node query}
    {cap deadline : Nat} {labels : List RustAstAdapter.CheckedSet} {semantic : RustSearchExpand.Result query}
    {world : NativeUseSearchScan14.Cursor → Descriptor → RustSearchInit.State query → List Scalar → Prop}
    (advance : ctx.scan.advance = im.step.advance.plan) (program : ctx.scan.program = keys.program)
    (selected : nodeAt logical.store current.id = some node)
    (outgoing : RustSearchExpand.outgoing query node.key = some labels)
    (trace : RustSearchExpand.PrefixTrace ctx.scan.profile cap current.id deadline ctx.scan.clock logical
      (RustSearchExpand.representatives labels) semantic)
    (room : Feasible ctx before current q logical cap deadline labels semantic world) :
    ∃ expansion, NativeUseSearchDrive14.expand ctx before current = some expansion ∧
      RustSearchExpand.expand ctx.scan.profile cap current.id deadline ctx.scan.clock logical = some semantic ∧
      ResultAt ctx expansion semantic :=
  from_prefix im keys advance program room.active room.ready selected outgoing trace
    room.localRoom room.space room.funds room.geometry room.startsWorld room.finish

end RegexRel.SourceMatch.Trust.NativeUseSearchExpandPlan14
