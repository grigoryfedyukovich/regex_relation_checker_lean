module

public import RegexRel.SourceMatch.Trust.NativeUseSearchDrop14
public import RegexRel.SourceMatch.Trust.NativeUseSearchInit14
public import RegexRel.SourceMatch.Trust.NativeUseSearchScan14

/-! Compose the search-head branch, representative construction,
    entire scan, and scratch retirement. The executable receipt
    distinguishes both timeout sites, state limit, witness and
    exhaustion. Its matching logical trace retains the timeout suffix. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchDrive14

open NativeJointScoped14 (replace)
open NativeParserStore14 (Arena)
open NativeUseCapture14 (address)
open NativeUseSearchSupply14 (Current)
open RustSearchMachine (Query)
open RustSearchStorage (Node Store nodeAt queuePop)

structure Context (query : Query) (rows : List String) where
  accept : Accepting.Certificate rows
  scan : NativeUseSearchScan14.Context query
  scratchFunds : Nat → Nat

def Context.scanAt {query : Query} {rows : List String} (ctx : Context query rows)
    (parent base : Nat) : NativeUseSearchScan14.Context query :=
  {ctx.scan with parent,layout := {ctx.scan.layout with iterator := base}}

structure Cursor where
  arena : Arena
  addresses : List Nat
  observations : Nat

def Cursor.popped (before : Cursor) (current : Current) : Cursor :=
  ⟨replace before.arena current.state,before.addresses,before.observations+1⟩

inductive Stop where
  | exhausted
  | found (text : String)
  | timeoutHead (parent : Nat)
  | timeoutExpansion (parent : Nat)
  | stateLimit (parent : Nat)

structure Report where
  reason : Stop
  after : Cursor

inductive Expansion where
  | complete (after : Cursor)
  | timeout (after : Cursor)
  | limit (after : Cursor)

def scanned : NativeUseSearchScan14.Report → NativeUseSearchScan14.Cursor
  | .complete after | .timeout after | .limit after => after

def restored (result : NativeUseSearchScan14.Report) (arena : Arena) : Expansion :=
  let cursor := scanned result
  let after : Cursor := ⟨arena,cursor.addresses,cursor.observations⟩
  match result with
  | .complete _ => .complete after
  | .timeout _ => .timeout after
  | .limit _ => .limit after

def finish (scratch : Arena) (mark base : Nat)
    (result : NativeUseSearchScan14.Report) : Option Expansion := do
  let cursor := scanned result
  let arena ← NativeUseSearchDrop14.drop (replace scratch cursor.state) mark base
  return restored result arena

def expand {query : Query} {rows : List String} (ctx : Context query rows)
    (before : Cursor) (current : Current) : Option Expansion := do
  let active := before.popped current
  let base := address active.arena
  let (scratch,_) ← NativeUseSearchPrepare14.prepare active.arena ctx.scan.layout.storage.table
    current.id (ctx.scratchFunds before.observations) query ctx.scan.views
  let result ← NativeUseSearchScan14.run (ctx.scanAt current.id base)
    (RustSearchResources.fanout query+1) ⟨scratch.u,active.addresses,active.observations⟩
  finish scratch active.arena.limit base result

def head {query : Query} {rows : List String} (ctx : Context query rows)
    (before : Cursor) : Option NativeUseSearchCaller14.Dispatch :=
  NativeUseSearchCaller14.dispatch ctx.accept before.arena.u ctx.scan.layout.storage.queue
    ctx.scan.layout.storage.table ctx.scan.layout.clock (ctx.scan.clock before.observations) query ctx.scan.views

def drive {query : Query} {rows : List String} (ctx : Context query rows) : Nat → Cursor → Option Report
  | 0, before => do
    match ← NativeUseSearchSupply14.take before.arena.u ctx.scan.layout.storage.queue with
    | none => return ⟨.exhausted,before⟩
    | some _ => none
  | fuel+1, before => do
    match ← head ctx before with
    | .exhausted _ => return ⟨.exhausted,before⟩
    | .timeout current _ => return ⟨.timeoutHead current.id,before.popped current⟩
    | .found current text _ => return ⟨.found text,before.popped current⟩
    | .expand current _ =>
      match ← expand ctx before current with
      | .complete after => drive ctx fuel after
      | .timeout after => return ⟨.timeoutExpansion current.id,after⟩
      | .limit after => return ⟨.stateLimit current.id,after⟩

theorem expand_exact {query : Query} {rows : List String} {ctx : Context query rows}
    {before : Cursor} {current : Current} {scratch : Arena} {remaining cap deadline count : Nat}
    {logical : RustSearchInit.State query} {node : Node query} {labels : List RustAstAdapter.CheckedSet}
    {physical : NativeUseSearchScan14.Report} {semantic : RustSearchExpand.Result query}
    (prepared : NativeUseSearchPrepare14.prepare (before.popped current).arena ctx.scan.layout.storage.table
      current.id (ctx.scratchFunds before.observations) query ctx.scan.views = some (scratch,remaining))
    (selected : nodeAt logical.store current.id = some node)
    (outgoing : RustSearchExpand.outgoing query node.key = some labels)
    (room : (RustSearchExpand.representatives labels).length ≤ RustSearchResources.fanout query)
    (trace : NativeUseSearchScan14.Trace (ctx.scanAt current.id (address (before.popped current).arena))
      cap deadline ⟨scratch.u,before.addresses,before.observations+1⟩ logical
      (RustSearchExpand.representatives labels) physical semantic)
    (valid : (replace scratch (scanned physical).state).Valid)
    (scratchHeld : NativeUseSearchDrop14.Scratch (replace scratch (scanned physical).state)
      before.arena.limit (address (before.popped current).arena) count) :
    expand ctx before current =
      some (restored physical (NativeUseSearchDrop14.retire
        (replace scratch (scanned physical).state) before.arena.limit)) ∧
    RustSearchExpand.expand ctx.scan.profile cap current.id deadline ctx.scan.clock logical = some semantic := by
  obtain ⟨scannedExact,semanticExact⟩ := trace.runs (Nat.lt_succ_of_le room)
  obtain ⟨dropped,_,_,_,_,_⟩ := NativeUseSearchDrop14.drop_exact valid scratchHeld
  have retired : (before.popped current).arena.limit = before.arena.limit := rfl
  simp only [Context.scanAt] at semanticExact
  have scanRan : NativeUseSearchScan14.run (ctx.scanAt current.id (address (before.popped current).arena))
      (RustSearchResources.fanout query+1)
      ⟨scratch.u,(before.popped current).addresses,(before.popped current).observations⟩ =
      some physical := scannedExact
  refine ⟨?_,by simp [RustSearchExpand.expand,selected,outgoing,semanticExact]⟩
  simp only [expand,prepared,Bind.bind,Option.bind_some,scanRan]
  simp [finish,retired,dropped]

def Matches : Stop → RustSearchDriver.Stop → Prop
  | .exhausted, .exhausted => True
  | .found text, .found word => text = RustSearchWitness.encode word
  | .timeoutHead id, .timeoutHead parent
  | .timeoutExpansion id, .timeoutExpansion parent _
  | .stateLimit id, .stateLimit parent _ => id = parent
  | _,_ => False

structure Active {query : Query} {rows : List String} (ctx : Context query rows)
    (deadline : Nat) (before : RustSearchInit.State query) (current : Current)
    (popped : Store query) (node : Node query) : Prop where
  taken : queuePop before.store = some (current.id,popped)
  timely : ctx.scan.clock before.observations < deadline
  selected : nodeAt (RustSearchExpand.poll {before with store := popped}).store current.id = some node

inductive Trace {query : Query} {rows : List String} (ctx : Context query rows) (cap deadline : Nat) :
    Nat → Cursor → RustSearchInit.State query → Report → RustSearchDriver.Report query → Prop where
  | exhausted {fuel cursor before}
      (empty : queuePop before.store = none)
      (physicalEmpty : NativeUseSearchSupply14.QueueAt cursor.arena.u ctx.scan.layout.storage.queue []) :
      Trace ctx cap deadline fuel cursor before ⟨.exhausted,cursor⟩ ⟨.exhausted,before⟩
  | timeoutHead {fuel cursor before current popped}
      (physical : head ctx cursor = some (.timeout current (NativeUseSearchCaller14.timeoutBlock query)))
      (taken : queuePop before.store = some (current.id,popped))
      (late : deadline ≤ ctx.scan.clock before.observations) :
      Trace ctx cap deadline (fuel+1) cursor before ⟨.timeoutHead current.id,cursor.popped current⟩
        ⟨.timeoutHead current.id,RustSearchExpand.poll {before with store := popped}⟩
  | found {fuel cursor before current popped node word}
      (physical : head ctx cursor = some
        (.found current (RustSearchWitness.encode word) (NativeUseSearchAccept14.foundBlock query)))
      (active : Active ctx deadline before current popped node)
      (hit : RustSearchMachine.queryBad query node.key = some true)
      (witness : RustSearchWitness.reconstruct (RustSearchExpand.poll {before with store := popped}).store
        current.id = some word) :
      Trace ctx cap deadline (fuel+1) cursor before ⟨.found (RustSearchWitness.encode word),cursor.popped current⟩
        ⟨.found word,RustSearchExpand.poll {before with store := popped}⟩
  | timeoutExpansion {fuel cursor before current popped node tail next after}
      (physical : head ctx cursor = some (.expand current (NativeUseSearchAccept14.expandBlock query)))
      (active : Active ctx deadline before current popped node)
      (miss : RustSearchMachine.queryBad query node.key = some false)
      (scanned : expand ctx cursor current = some (.timeout next))
      (logical : RustSearchExpand.expand ctx.scan.profile cap current.id deadline ctx.scan.clock
        (RustSearchExpand.poll {before with store := popped}) = some (.timeout after tail)) :
      Trace ctx cap deadline (fuel+1) cursor before ⟨.timeoutExpansion current.id,next⟩
        ⟨.timeoutExpansion current.id tail,after⟩
  | stateLimit {fuel cursor before current popped node tail next after}
      (physical : head ctx cursor = some (.expand current (NativeUseSearchAccept14.expandBlock query)))
      (active : Active ctx deadline before current popped node)
      (miss : RustSearchMachine.queryBad query node.key = some false)
      (scanned : expand ctx cursor current = some (.limit next))
      (logical : RustSearchExpand.expand ctx.scan.profile cap current.id deadline ctx.scan.clock
        (RustSearchExpand.poll {before with store := popped}) = some (.limit after tail)) :
      Trace ctx cap deadline (fuel+1) cursor before ⟨.stateLimit current.id,next⟩
        ⟨.stateLimit current.id tail,after⟩
  | resume {fuel cursor before current popped node next after physicalReport logicalReport}
      (physical : head ctx cursor = some (.expand current (NativeUseSearchAccept14.expandBlock query)))
      (active : Active ctx deadline before current popped node)
      (miss : RustSearchMachine.queryBad query node.key = some false)
      (scanned : expand ctx cursor current = some (.complete next))
      (logical : RustSearchExpand.expand ctx.scan.profile cap current.id deadline ctx.scan.clock
        (RustSearchExpand.poll {before with store := popped}) = some (.complete after))
      (rest : Trace ctx cap deadline fuel next after physicalReport logicalReport) :
      Trace ctx cap deadline (fuel+1) cursor before physicalReport logicalReport

theorem Trace.runs {query : Query} {rows : List String} {ctx : Context query rows} {cap deadline fuel : Nat}
    {cursor : Cursor} {before : RustSearchInit.State query}
    {physical : Report} {logical : RustSearchDriver.Report query}
    (trace : Trace ctx cap deadline fuel cursor before physical logical) :
    drive ctx fuel cursor = some physical ∧
      RustSearchDriver.drive ctx.scan.profile cap deadline ctx.scan.clock fuel before = some logical ∧
      Matches physical.reason logical.reason := by
  induction trace with
  | @exhausted fuel cursor before empty physicalEmpty =>
    refine ⟨?_,by rw [RustSearchDriver.drive.eq_1,empty],trivial⟩
    cases fuel with
    | zero => simp [drive,NativeUseSearchSupply14.take_empty physicalEmpty]
    | succ fuel => simp [drive,head,NativeUseSearchCaller14.dispatch_empty ctx.accept physicalEmpty]
  | timeoutHead physical taken late =>
    exact ⟨by simp [drive,physical],by rw [RustSearchDriver.drive.eq_1,taken]; simp [late],rfl⟩
  | found physical active hit witness =>
    refine ⟨by simp [drive,physical],?_,rfl⟩
    rw [RustSearchDriver.drive.eq_1,active.taken]
    simp [Nat.not_le_of_gt active.timely,active.selected,hit,witness]
  | timeoutExpansion physical active miss scanned logical =>
    refine ⟨by simp [drive,physical,scanned],?_,rfl⟩
    rw [RustSearchDriver.drive.eq_1,active.taken]
    simp [Nat.not_le_of_gt active.timely,active.selected,miss,logical]
  | stateLimit physical active miss scanned logical =>
    refine ⟨by simp [drive,physical,scanned],?_,rfl⟩
    rw [RustSearchDriver.drive.eq_1,active.taken]
    simp [Nat.not_le_of_gt active.timely,active.selected,miss,logical]
  | resume physical active miss scanned logical _ ih =>
    refine ⟨by simp [drive,physical,scanned,ih.1],?_,ih.2.2⟩
    rw [RustSearchDriver.drive.eq_1,active.taken]
    simp [Nat.not_le_of_gt active.timely,active.selected,miss,logical,ih.2.1]

def run {query : Query} {rows : List String} (ctx : Context query rows)
    (initial : Arena) (layout : NativeUseSearchInit14.Layout) (views : NativeUseSearchStart14.Views query)
    (cap : Nat) : Option Report := do
  guard (0 < cap)
  let s ← NativeUseSearchInit14.run ctx.scan.program ctx.scan.service initial.u layout query ctx.scan.profile views
  drive ctx cap ⟨replace initial s,[layout.source.base],0⟩

theorem run_refines {query : Query} {rows : List String} {ctx : Context query rows} {cap deadline : Nat}
    {initial : Arena} {layout : NativeUseSearchInit14.Layout} {views : NativeUseSearchStart14.Views query}
    {s : NativeDomainOwners14.State} {before : RustSearchInit.State query}
    {physical : Report} {logical : RustSearchDriver.Report query}
    (positive : 0 < cap)
    (started : NativeUseSearchInit14.run ctx.scan.program ctx.scan.service initial.u layout query ctx.scan.profile views = some s)
    (typed : RustSearchInit.initSearch ctx.scan.profile cap (RustSearchStorage.forCap cap) = some before)
    (trace : Trace ctx cap deadline cap ⟨replace initial s,[layout.source.base],0⟩ before physical logical) :
    run ctx initial layout views cap = some physical ∧
      RustSearchDriver.run ctx.scan.profile cap deadline ctx.scan.clock = some logical ∧
      Matches physical.reason logical.reason := by
  obtain ⟨native,abstract,matchesStop⟩ := trace.runs
  exact ⟨by simp [run,guard,positive,started,native],by simp [RustSearchDriver.run,typed,abstract],matchesStop⟩

end RegexRel.SourceMatch.Trust.NativeUseSearchDrive14
