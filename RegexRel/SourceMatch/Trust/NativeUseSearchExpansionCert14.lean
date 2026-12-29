module

public import RegexRel.SourceMatch.Trust.NativeUseSearchExpansionCheck14
public import RegexRel.SourceMatch.Trust.NativeUseSearchScanCert14

/-! Check a reached expansion by following its actual representative
    buffer, candidate allocations and post-scan heap. The retirement
    check reads the final deque descriptor from the scanned bytes. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchExpansionCert14

open NativeParserStore14 (Arena)
open NativeUseCapture14 (address)
open NativeUseSearchBootCheck14 (below)
open NativeUseSearchDrive14 (Context Cursor scanned)
open NativeUseSearchExpansionCheck14 (Closing Keeps configuration expansionCursor extra)
open NativeUseSearchExpandPlan14 (Active ResultAt scanContext)
open NativeUseSearchLayoutCheck14 (separated)
open NativeUseSearchQueue14 (Descriptor WordAt)
open NativeUseSearchQueueStore14 (layout64)
open NativeUseSearchSupply14 (Current)
open RustSearchMachine (Query)
open RustSearchStorage (Node nodeAt)
open SourceRelation.Checked.CapturedKeys14 (Image)

def closing {query : Query} {rows : List String} (ctx : Context query rows)
    (before : Cursor) (scratch : Arena) (physical : NativeUseSearchScan14.Report) : Bool :=
  let out := scanned physical
  below before.arena.limit (NativeUseSearchReadCheck14.owned out.state scratch.kept) &&
    below before.arena.limit (NativeUseSearchReadCheck14.graphs out.state query ctx.scan.views) &&
    match NativeUseSearchQueue14.read out.state.bytes (layout64 ctx.scan.layout.storage.queue) with
    | none => false
    | some q => below before.arena.limit (NativeUseSearchDropCheck14.kept out.state ctx.scan.layout q out.addresses query)

theorem closing_sound {query : Query} {rows : List String} {ctx : Context query rows}
    {before : Cursor} {current : Current} {scratch : Arena} {physical : NativeUseSearchScan14.Report}
    (ok : closing ctx before scratch physical = true) : Closing ctx before current scratch physical := by
  simp only [closing,Bool.and_eq_true] at ok
  refine ⟨ok.1.1,ok.1.2,?_⟩
  intro q logical letters physicalAt
  have read := NativeUseSearchQueue14.read_exact physicalAt.physical.ring
  change NativeUseSearchQueue14.read (scanned physical).state.bytes (layout64 ctx.scan.layout.storage.queue) =
    some q at read
  simpa only [read] using ok.2

def check {query : Query} {rows : List String} (ctx : Context query rows) (before : Cursor) (current : Current)
    (q : Descriptor) (logical : RustSearchInit.State query) (cap deadline : Nat)
    (labels : List RustAstAdapter.CheckedSet) : Bool :=
  let arena := (before.popped current).arena
  let scan := scanContext ctx before current
  let keep := extra ctx (address arena)
  match NativeUseSearchPrepare14.prepare arena ctx.scan.layout.storage.table current.id
      (ctx.scratchFunds before.observations) query ctx.scan.views with
  | none => false
  | some (scratch,_) =>
    let first : NativeUseSearchScan14.Cursor := ⟨scratch.u,before.addresses,before.observations+1⟩
    separated (NativeUseSearchAttemptFrame14.direct scan) (NativeUseSearchScanCheck14.retained scan keep) &&
      NativeUseSearchScanCert14.check scan scratch.kept scratch.limit cap deadline keep
        (RustSearchExpand.representatives labels) first q logical &&
      match NativeUseSearchScan14.run scan (RustSearchResources.fanout query+1) first with
      | none => false
      | some report => closing ctx before scratch report

theorem reached {query : Query} {rows : List String} {ctx : Context query rows} {before : Cursor}
    {current : Current} {q : Descriptor} {logical : RustSearchInit.State query} {cap deadline timeout : Nat}
    {labels : List RustAstAdapter.CheckedSet} {scratch : Arena} {remaining : Nat}
    (frame : ctx.scan.frame.Space) (scale : 1000000*timeout = deadline)
    (prepared : NativeUseSearchPrepare14.prepare (before.popped current).arena ctx.scan.layout.storage.table
      current.id (ctx.scratchFunds before.observations) query ctx.scan.views = some (scratch,remaining))
    (ok : check ctx before current q logical cap deadline labels = true) :
    (NativeUseSearchScanCert14.Scope (scanContext ctx before current) deadline timeout
        (extra ctx (address (before.popped current).arena)) ∧
      NativeUseSearchScanCert14.check (scanContext ctx before current) scratch.kept scratch.limit cap deadline
        (extra ctx (address (before.popped current).arena)) (RustSearchExpand.representatives labels)
        ⟨scratch.u,before.addresses,before.observations+1⟩ q logical = true) ∧
    (match NativeUseSearchScan14.run (scanContext ctx before current) (RustSearchResources.fanout query+1)
        ⟨scratch.u,before.addresses,before.observations+1⟩ with
    | none => false
    | some report => closing ctx before scratch report) = true := by
  simp only [check,prepared,Bool.and_eq_true] at ok
  exact ⟨⟨⟨frame,scale,ok.1.1⟩,ok.1.2⟩,ok.2⟩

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
    (frame : ctx.scan.frame.Space) (scale : 1000000*timeout = deadline)
    (ok : check ctx before current q logical cap deadline labels = true) :
    ∃ expansion, NativeUseSearchDrive14.expand ctx before current = some expansion ∧
      RustSearchExpand.expand ctx.scan.profile cap current.id deadline ctx.scan.clock logical = some semantic ∧
      ResultAt ctx expansion semantic ∧ Keeps ctx before (expansionCursor expansion) cap timeout := by
  have admitted := ready.store.admitted node.key ((ready.store.synchronized node.key).mpr
    (Or.inl (List.mem_map_of_mem (List.mem_of_getElem? selected))))
  have bound : (RustSearchExpand.representatives labels).length < RustSearchResources.fanout query+1 :=
    Nat.lt_succ_of_le ((RustSearchExpand.length_bound labels).trans
      (RustSearchResources.outgoing_bound query _ _ admitted outgoing))
  refine NativeUseSearchExpansionCheck14.expands_by_route im keys advance program active ready selected outgoing flow
    needlesAt clock capWord readBounds localRoom space funds ?_ ?_
  · intro scratch remaining prepared
    obtain ⟨⟨scope,start⟩,_⟩ := reached frame scale prepared ok
    exact ⟨_,NativeUseSearchScanCert14.route im keys (ctx := scanContext ctx before current) advance program scope,start⟩
  · intro scratch remaining prepared physical trace _
    have ran := (trace.runs bound).1
    have checks := (reached frame scale prepared ok).2
    rw [ran] at checks
    exact closing_sound checks

end RegexRel.SourceMatch.Trust.NativeUseSearchExpansionCert14
