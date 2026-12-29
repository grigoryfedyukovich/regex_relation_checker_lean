module

public import RegexRel.SourceMatch.Trust.NativeUseSearchDropCheck14
public import RegexRel.SourceMatch.Trust.NativeUseSearchScanFinish14

/-! Prepare and scan representatives using the checked scan world.
    The two retirement words come from the representative vector
    and are preserved by each candidate. The remaining retirement
    checks bound the live storage that survives the scan. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchExpansionCheck14

open NativeJointScoped14 (replace)
open NativeParserStore14 (Arena)
open NativeUseCapture14 (address)
open NativeUseSearchBootCheck14 (below contained_below)
open NativeUseSearchDrive14 (Context Cursor Expansion restored scanned)
open NativeUseSearchExpandPlan14 (Active Cleanup ResultAt scanContext)
open NativeUseSearchHeadCheck14 (needles needle_covered)
open NativeUseSearchLayoutCheck14 (Covered Range)
open NativeUseSearchMemory14 (SameBytes)
open NativeUseSearchQueue14 (Descriptor WordAt)
open NativeUseSearchScanPlan14 (CursorAt ImageAt)
open NativeUseSearchSupply14 (Current)
open RustSearchMachine (Query)
open RustSearchStorage (Node nodeAt)
open SourceRelation.Checked.CapturedKeys14 (Image)

def words (base : Nat) : List Range := [⟨base,8⟩,⟨base+16,8⟩]

def extra {query : Query} {rows : List String} (ctx : Context query rows) (base : Nat) : List Range :=
  needles query ctx.scan.views ++ words base

def configuration {query : Query} {rows : List String} (ctx : Context query rows) : List Range :=
  (needles query ctx.scan.views ++ [⟨ctx.scan.layout.clock.address,8⟩]) ++
    [⟨ctx.scan.layout.storage.stateLimit,8⟩]

structure Closing {query : Query} {rows : List String} (ctx : Context query rows)
    (before : Cursor) (current : Current) (scratch : Arena) (physical : NativeUseSearchScan14.Report) : Prop where
  owners : below before.arena.limit (NativeUseSearchReadCheck14.owned (scanned physical).state scratch.kept) = true
  graphs : below before.arena.limit
    (NativeUseSearchReadCheck14.graphs (scanned physical).state query ctx.scan.views) = true
  store : ∀ q logical letters, CursorAt (scanContext ctx before current) (scanned physical) q logical letters →
    below before.arena.limit (NativeUseSearchDropCheck14.kept (scanned physical).state ctx.scan.layout q
      (scanned physical).addresses query) = true

structure Keeps {query : Query} {rows : List String} (ctx : Context query rows)
    (before : Cursor) (after : Cursor) (cap timeout : Nat) : Prop where
  valid : after.arena.Valid
  graphs : NativeUseSearchNext14.GraphsAt after.arena.u after.arena.kept query ctx.scan.views
  needles : NativeUseSearchAccept14.NeedlesAt after.arena.u query ctx.scan.views
  clock : WordAt after.arena.u.bytes ctx.scan.layout.clock.address timeout
  stateLimit : WordAt after.arena.u.bytes ctx.scan.layout.storage.stateLimit cap
  places : after.arena.kept = before.arena.kept
  limit : after.arena.limit = before.arena.limit

def expansionCursor : Expansion → Cursor
  | .complete after | .timeout after | .limit after => after

theorem reads_in_configuration {query : Query} {rows : List String} {ctx : Context query rows} {p : Nat}
    (live : NativeUseSearchCaller14.NeedleByte query ctx.scan.views p) :
    Covered (configuration ctx) p := by
  obtain ⟨r,member,inside⟩ := needle_covered live
  exact ⟨r,List.mem_append_left _ (List.mem_append_left _ member),inside⟩

theorem retire {query : Query} {rows : List String} {ctx : Context query rows}
    {before : Cursor} {current : Current} {scratch : Arena} {physical : NativeUseSearchScan14.Report}
    {remaining cap timeout : Nat}
    (prepared : NativeUseSearchPrepare14.prepare (before.popped current).arena ctx.scan.layout.storage.table
      current.id (ctx.scratchFunds before.observations) query ctx.scan.views = some (scratch,remaining))
    (keptPlaces : scratch.kept = before.arena.kept)
    (original : NativeUseSearchAccept14.NeedlesAt scratch.u query ctx.scan.views)
    (protectedBelow : below before.arena.limit (configuration ctx) = true)
    (framed : NativeUseSearchScanFinish14.Keeps (scanContext ctx before current) scratch.kept scratch.limit cap timeout
      scratch.u.bytes (extra ctx (address (before.popped current).arena)) (scanned physical))
    (checks : Closing ctx before current scratch physical) :
    Cleanup ctx before current scratch physical ∧
      Keeps ctx before ⟨NativeUseSearchDrop14.retire (replace scratch (scanned physical).state) before.arena.limit,
        (scanned physical).addresses,(scanned physical).observations⟩ cap timeout := by
  let base := address (before.popped current).arena
  let arena := replace scratch (scanned physical).state
  obtain ⟨allocated,buffer,size,mark⟩ := NativeUseSearchScratch14.prepared_words prepared
  have lower : before.arena.limit ≤ base := NativeSuffix14.nextIndex_above _
  have bufferAt : WordAt arena.u.bytes base (base+32) := SameBytes.word
    (fun p lo hi => framed.extra p ⟨⟨base,8⟩,List.mem_append_right _ (by simp [words,base]),lo,hi⟩) buffer
  have sizeAt : WordAt arena.u.bytes (base+16) allocated.length := SameBytes.word
    (fun p lo hi => framed.extra p ⟨⟨base+16,8⟩,List.mem_append_right _ (by simp [words,base]),lo,hi⟩) size
  have fit : NativeUseSearchDropCheck14.check arena before.arena.limit base allocated.length = true := by
    have registered : below before.arena.limit (NativeUseSearchReadCheck14.owned arena.u arena.kept) = true := checks.owners
    simp only [NativeUseSearchDropCheck14.check,lower,show base+32+4*allocated.length = arena.limit from mark.symm,
      bufferAt.word,bufferAt.within,sizeAt.word,sizeAt.within,registered,decide_true,Bool.true_and]
  have arenaValid : arena.Valid := framed.valid
  have descriptor := NativeUseSearchDropCheck14.scratch arenaValid fit
  have clean : Cleanup ctx before current scratch physical := NativeUseSearchDropCheck14.cleanup framed.valid fit checks.store
  obtain ⟨_,valid,_,ownerEq,low,_⟩ := NativeUseSearchDrop14.drop_exact arenaValid descriptor
  have owners : NativeUseSearchFrames14.Frame arena.u (NativeUseSearchDrop14.retire arena before.arena.limit).u arena.kept :=
    ⟨ownerEq,fun p live => low p (contained_below checks.owners (NativeUseSearchReadCheck14.owned_covered live))⟩
  have stableGraph := NativeUseSearchFrames14.graphs_frame framed.graphs framed.valid.heap owners
    (fun p live => low p (contained_below checks.graphs (NativeUseSearchReadCheck14.graphs_covered live)))
  have stableNeedles : NativeUseSearchAccept14.NeedlesAt arena.u query ctx.scan.views :=
    NativeUseSearchCaller14.needles_frame original (fun p live => by
      obtain ⟨r,member,inside⟩ := needle_covered live
      exact framed.extra p ⟨r,List.mem_append_left _ member,inside⟩)
  have needle := NativeUseSearchCaller14.needles_frame stableNeedles
    (fun p live => low p (contained_below protectedBelow (reads_in_configuration live)))
  have clock := SameBytes.word (fun p lo hi => low p (contained_below protectedBelow
    ⟨⟨ctx.scan.layout.clock.address,8⟩,by simp [configuration],lo,hi⟩)) framed.clock
  have capWord := SameBytes.word (fun p lo hi => low p (contained_below protectedBelow
    ⟨⟨ctx.scan.layout.storage.stateLimit,8⟩,by simp [configuration],lo,hi⟩)) framed.capWord
  exact ⟨clean,valid,stableGraph,needle,clock,capWord,keptPlaces,rfl⟩

theorem expands_by_route {raw manifest keyRows rows}
    (im : NativeUseSearchNext14.Image raw manifest) (keys : Image keyRows)
    {query : Query} {ctx : Context query rows} {before : Cursor} {current : Current} {q : Descriptor}
    {logical : RustSearchInit.State query} {node : Node query}
    {cap deadline timeout : Nat} {labels : List RustAstAdapter.CheckedSet} {semantic : RustSearchExpand.Result query}
    (advance : ctx.scan.advance = im.step.advance.plan) (program : ctx.scan.program = keys.program)
    (active : Active ctx before current q logical) (ready : RustSearchExpand.Ready ctx.scan.profile cap logical)
    (selected : nodeAt logical.store current.id = some node)
    (outgoing : RustSearchExpand.outgoing query node.key = some labels)
    (flow : RustSearchExpand.PrefixTrace ctx.scan.profile cap current.id deadline ctx.scan.clock logical
      (RustSearchExpand.representatives labels) semantic)
    (needlesAt : NativeUseSearchAccept14.NeedlesAt current.state query ctx.scan.views)
    (clock : WordAt current.state.bytes ctx.scan.layout.clock.address timeout)
    (capWord : WordAt current.state.bytes ctx.scan.layout.storage.stateLimit cap)
    (readBounds : below before.arena.limit (configuration ctx) = true)
    (localRoom : address (before.popped current).arena+4 ≤ 2^64)
    (space : NativeUseSearchLetters14.Fits (address (before.popped current).arena)
      (2+2*RustNfaOutgoing.intervals labels))
    (funds : 4*(2+2*RustNfaOutgoing.intervals labels) ≤ ctx.scratchFunds before.observations)
    (scanRoute : ∀ scratch remaining, NativeUseSearchPrepare14.prepare (before.popped current).arena
        ctx.scan.layout.storage.table current.id (ctx.scratchFunds before.observations) query ctx.scan.views =
        some (scratch,remaining) →
      ∃ route, NativeUseSearchScanFinish14.Route (scanContext ctx before current) scratch.kept scratch.limit
          cap deadline timeout scratch.u.bytes (extra ctx (address (before.popped current).arena)) route ∧
        route ⟨scratch.u,before.addresses,before.observations+1⟩ q logical (RustSearchExpand.representatives labels))
    (closing : ∀ scratch remaining, NativeUseSearchPrepare14.prepare (before.popped current).arena
        ctx.scan.layout.storage.table current.id (ctx.scratchFunds before.observations) query ctx.scan.views =
        some (scratch,remaining) →
      ∀ physical, NativeUseSearchScan14.Trace (scanContext ctx before current) cap deadline
        ⟨scratch.u,before.addresses,before.observations+1⟩ logical (RustSearchExpand.representatives labels)
        physical semantic → ImageAt (scanContext ctx before current) physical semantic →
        Closing ctx before current scratch physical) :
    ∃ expansion, NativeUseSearchDrive14.expand ctx before current = some expansion ∧
      RustSearchExpand.expand ctx.scan.profile cap current.id deadline ctx.scan.clock logical = some semantic ∧
      ResultAt ctx expansion semantic ∧ Keeps ctx before (expansionCursor expansion) cap timeout := by
  let arena := (before.popped current).arena
  have fitFor {xs : List RustAstAdapter.CheckedSet} (got : RustSearchExpand.outgoing query node.key = some xs) :
      NativeUseSearchLetters14.Fits (address arena) (2+2*RustNfaOutgoing.intervals xs) := by
    cases Option.some.inj (outgoing.symm.trans got)
    exact space
  have paidFor {xs : List RustAstAdapter.CheckedSet} (got : RustSearchExpand.outgoing query node.key = some xs) :
      4*(2+2*RustNfaOutgoing.intervals xs) ≤ ctx.scratchFunds before.observations := by
    cases Option.some.inj (outgoing.symm.trans got)
    exact funds
  obtain ⟨actual,scratch,remaining,emitted,prepared,_,valid,keptPlaces,iterator,readable,frame⟩ :=
    NativeUseSearchPrepare14.ready ctx.scan.profile active.valid active.graphs active.physical.nodes.keys
      active.graphBelow ready selected localRoom (fun _ got => fitFor got) (fun _ got => paidFor got)
  cases Option.some.inj (emitted.symm.trans outgoing)
  let input : NativeUseSearchScan14.Cursor := ⟨scratch.u,before.addresses,before.observations+1⟩
  have atCursor : CursorAt (scanContext ctx before current) input q logical (RustSearchExpand.representatives labels) :=
    ⟨NativeUseSearchRegister14.state_frame active.physical
      (fun p needed => frame p (active.bytesBelow p (Or.inl needed))),
      iterator,SameBytes.word (fun p lo hi => frame p (active.bytesBelow p (Or.inr ⟨lo,hi⟩))) active.counter,
      active.observations⟩
  have keepRead (p : Nat) (need : Covered (configuration ctx) p) :
      scratch.u.bytes p = current.state.bytes p := frame p (contained_below readBounds need)
  have keepNeedles : NativeUseSearchAccept14.NeedlesAt scratch.u query ctx.scan.views :=
    NativeUseSearchCaller14.needles_frame needlesAt (fun p live => keepRead p (reads_in_configuration live))
  have snapshot : NativeUseSearchScanCheck14.Snapshot (scanContext ctx before current) scratch.kept scratch.limit
      cap timeout scratch.u.bytes (extra ctx (address arena)) input logical :=
    ⟨valid,readable.graphs,
      SameBytes.word (fun p lo hi => keepRead p ⟨⟨ctx.scan.layout.clock.address,8⟩,by simp [configuration],lo,hi⟩) clock,
      SameBytes.word (fun p lo hi => keepRead p ⟨⟨ctx.scan.layout.storage.stateLimit,8⟩,by simp [configuration],lo,hi⟩) capWord,
      fun _ _ => rfl,ready,node,selected⟩
  obtain ⟨route,checked,reached⟩ := scanRoute scratch remaining prepared
  obtain ⟨physical,trace,image,framed⟩ := NativeUseSearchScanFinish14.trace_of_route im keys
    (ctx := scanContext ctx before current) advance program checked flow atCursor snapshot reached
  have closingCheck := closing scratch remaining prepared physical trace image
  obtain ⟨clean,stable⟩ := retire prepared keptPlaces keepNeedles readBounds framed closingCheck
  obtain ⟨allocated,descriptor⟩ := clean.descriptor
  have validKey := ready.store.admitted node.key ((ready.store.synchronized node.key).mpr
    (Or.inl (List.mem_map_of_mem (List.mem_of_getElem? selected))))
  have count : (RustSearchExpand.representatives labels).length ≤ RustSearchResources.fanout query :=
    (RustSearchExpand.length_bound labels).trans (RustSearchResources.outgoing_bound query _ _ validKey outgoing)
  obtain ⟨ran,typed⟩ := NativeUseSearchDrive14.expand_exact prepared selected outgoing count trace clean.valid descriptor
  refine ⟨_,ran,typed,NativeUseSearchExpandPlan14.restored_image image clean,?_⟩
  cases physical <;> exact stable

theorem expands {raw manifest keyRows rows}
    (im : NativeUseSearchNext14.Image raw manifest) (keys : Image keyRows)
    {query : Query} {ctx : Context query rows} {before : Cursor} {current : Current} {q : Descriptor}
    {logical : RustSearchInit.State query} {node : Node query}
    {cap deadline timeout : Nat} {labels : List RustAstAdapter.CheckedSet} {semantic : RustSearchExpand.Result query}
    (advance : ctx.scan.advance = im.step.advance.plan) (program : ctx.scan.program = keys.program)
    (active : Active ctx before current q logical) (ready : RustSearchExpand.Ready ctx.scan.profile cap logical)
    (selected : nodeAt logical.store current.id = some node)
    (outgoing : RustSearchExpand.outgoing query node.key = some labels)
    (flow : RustSearchExpand.PrefixTrace ctx.scan.profile cap current.id deadline ctx.scan.clock logical
      (RustSearchExpand.representatives labels) semantic)
    (needlesAt : NativeUseSearchAccept14.NeedlesAt current.state query ctx.scan.views)
    (clock : WordAt current.state.bytes ctx.scan.layout.clock.address timeout)
    (capWord : WordAt current.state.bytes ctx.scan.layout.storage.stateLimit cap)
    (readBounds : below before.arena.limit (configuration ctx) = true)
    (localRoom : address (before.popped current).arena+4 ≤ 2^64)
    (space : NativeUseSearchLetters14.Fits (address (before.popped current).arena)
      (2+2*RustNfaOutgoing.intervals labels))
    (funds : 4*(2+2*RustNfaOutgoing.intervals labels) ≤ ctx.scratchFunds before.observations)
    (scanChecks : ∀ scratch remaining, NativeUseSearchPrepare14.prepare (before.popped current).arena
        ctx.scan.layout.storage.table current.id (ctx.scratchFunds before.observations) query ctx.scan.views =
        some (scratch,remaining) →
      NativeUseSearchScanCheck14.Checks (scanContext ctx before current) scratch.kept scratch.limit cap deadline timeout
        scratch.u.bytes (extra ctx (address (before.popped current).arena)))
    (closing : ∀ scratch remaining, NativeUseSearchPrepare14.prepare (before.popped current).arena
        ctx.scan.layout.storage.table current.id (ctx.scratchFunds before.observations) query ctx.scan.views =
        some (scratch,remaining) →
      ∀ physical, NativeUseSearchScan14.Trace (scanContext ctx before current) cap deadline
        ⟨scratch.u,before.addresses,before.observations+1⟩ logical (RustSearchExpand.representatives labels)
        physical semantic → ImageAt (scanContext ctx before current) physical semantic →
        Closing ctx before current scratch physical) :
    ∃ expansion, NativeUseSearchDrive14.expand ctx before current = some expansion ∧
      RustSearchExpand.expand ctx.scan.profile cap current.id deadline ctx.scan.clock logical = some semantic ∧
      ResultAt ctx expansion semantic ∧ Keeps ctx before (expansionCursor expansion) cap timeout := by
  apply expands_by_route im keys advance program active ready selected outgoing flow needlesAt clock capWord readBounds
    localRoom space funds _ closing
  intro scratch remaining prepared
  exact ⟨fun _ _ _ _ => True,NativeUseSearchScanFinish14.route_of_checks im keys
    (ctx := scanContext ctx before current) advance program (scanChecks scratch remaining prepared),trivial⟩

end RegexRel.SourceMatch.Trust.NativeUseSearchExpansionCheck14
