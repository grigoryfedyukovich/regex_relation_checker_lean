module

public import RegexRel.SourceMatch.Trust.NativeUseSearchDecision14
public import RegexRel.SourceMatch.Trust.NativeUseSearchExpansionCert14

/-! Verify one reached heap layout per search head. Successful
    expansions carry their arena and physical store evidence to
    the next head. Terminal paths need only the checks for their
    own observed writes. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchDriveCert14

open NativeUseCapture14 (address)
open NativeUseSearchActivationCheck14 (liveRanges)
open NativeUseSearchBootCheck14 (below)
open NativeUseSearchDrive14 (Context Cursor Expansion Report Trace head)
open NativeUseSearchExpansionCheck14 (configuration)
open NativeUseSearchHeadPlan14 (Popped)
open NativeUseSearchLayoutCheck14 (separated)
open NativeUseSearchMemory14 (SameBytes)
open NativeUseSearchQueue14 (Descriptor WordAt)
open NativeUseSearchQueueStore14 (layout64)
open NativeUseSearchSupply14 (Current)
open RustSearchMachine (Query)
open RustSearchStorage (nodeAt queuePop)
open SourceRelation.Checked.CapturedKeys14 (Image)

structure World {query : Query} {rows : List String} (ctx : Context query rows) (cap timeout : Nat)
    (cursor : Cursor) (before : RustSearchInit.State query) : Prop where
  physical : ∃ q, NativeUseSearchCommitGrowth14.StateAt cursor.arena.u ctx.scan.layout.storage q cursor.addresses before.store
  valid : cursor.arena.Valid
  graphs : NativeUseSearchNext14.GraphsAt cursor.arena.u cursor.arena.kept query ctx.scan.views
  needles : NativeUseSearchAccept14.NeedlesAt cursor.arena.u query ctx.scan.views
  clock : WordAt cursor.arena.u.bytes ctx.scan.layout.clock.address timeout
  stateLimit : WordAt cursor.arena.u.bytes ctx.scan.layout.storage.stateLimit cap
  counter : WordAt cursor.arena.u.bytes ctx.scan.layout.generated before.generated
  observations : cursor.observations = before.observations
  ready : RustSearchExpand.Ready ctx.scan.profile cap before

def stateLimitSeparate {query : Query} {rows : List String} (ctx : Context query rows) : Bool :=
  separated (NativeUseSearchHeadCheck14.writes ctx.scan.layout.storage.queue) [⟨ctx.scan.layout.storage.stateLimit,8⟩]

def setup {query : Query} {rows : List String} (ctx : Context query rows) (cursor : Cursor)
    (current : Current) (q : Descriptor) (labels : List RustAstAdapter.CheckedSet) : Bool :=
  let base := address (cursor.popped current).arena
  let count := 2+2*RustNfaOutgoing.intervals labels
  below cursor.arena.limit (liveRanges ctx cursor current q) &&
    below cursor.arena.limit (configuration ctx) &&
    stateLimitSeparate ctx &&
    decide (base+4 ≤ 2^64) && decide (base+32+8*count < 2^64) && decide (8*count < 2^63) &&
    decide (4*count ≤ ctx.scratchFunds cursor.observations)

theorem setup_sound {query : Query} {rows : List String} {ctx : Context query rows}
    {cursor : Cursor} {current : Current} {q : Descriptor} {labels : List RustAstAdapter.CheckedSet}
    (ok : setup ctx cursor current q labels = true) :
    below cursor.arena.limit (liveRanges ctx cursor current q) = true ∧
      below cursor.arena.limit (configuration ctx) = true ∧ stateLimitSeparate ctx = true ∧
      address (cursor.popped current).arena+4 ≤ 2^64 ∧
      NativeUseSearchLetters14.Fits (address (cursor.popped current).arena) (2+2*RustNfaOutgoing.intervals labels) ∧
      4*(2+2*RustNfaOutgoing.intervals labels) ≤ ctx.scratchFunds cursor.observations := by
  simp only [setup,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨currentBounds,configBounds⟩,apart⟩,localRoom⟩,space⟩,count⟩,funds⟩ := ok
  exact ⟨currentBounds,configBounds,apart,localRoom,⟨space,count⟩,funds⟩

def check {query : Query} {rows : List String} (ctx : Context query rows) (cap deadline : Nat) :
    Nat → Cursor → RustSearchInit.State query → Bool
  | fuel, cursor, before =>
    match NativeUseSearchQueue14.read cursor.arena.u.bytes (layout64 ctx.scan.layout.storage.queue) with
    | none => false
    | some q =>
      NativeUseSearchHeadCheck14.check ctx cursor q &&
      match queuePop before.store with
      | none => true
      | some (_,popped) =>
        match fuel with
        | 0 => false
        | later+1 =>
          match head ctx cursor with
          | some (.timeout _ _) | some (.found _ _ _) => true
          | some (.expand current _) =>
            let active := RustSearchExpand.poll {before with store := popped}
            match NativeUseSearchQueue14.read current.state.bytes (layout64 ctx.scan.layout.storage.queue),
                nodeAt active.store current.id with
            | some ring,some node =>
              match RustSearchExpand.outgoing query node.key with
              | none => false
              | some labels =>
                setup ctx cursor current ring labels &&
                NativeUseSearchExpansionCert14.check ctx cursor current ring active cap deadline labels &&
                match NativeUseSearchDrive14.expand ctx cursor current,
                    RustSearchExpand.expand ctx.scan.profile cap current.id deadline ctx.scan.clock active with
                | some (.complete next),some (.complete after) => check ctx cap deadline later next after
                | some (.timeout _),some (.timeout _ _) | some (.limit _),some (.limit _ _) => true
                | _,_ => false
            | _,_ => false
          | _ => false

theorem checked_head {query : Query} {rows : List String} {ctx : Context query rows}
    {cap deadline fuel : Nat} {cursor : Cursor} {before : RustSearchInit.State query}
    {q : Descriptor}
    (physical : NativeUseSearchCommitGrowth14.StateAt cursor.arena.u ctx.scan.layout.storage q cursor.addresses before.store)
    (ok : check ctx cap deadline fuel cursor before = true) :
    NativeUseSearchHeadCheck14.check ctx cursor q = true := by
  have read := NativeUseSearchQueue14.read_exact physical.ring
  rw [check.eq_1] at ok
  simp only [read,Bool.and_eq_true] at ok
  exact ok.1

theorem continued_world {query : Query} {rows : List String} {ctx : Context query rows}
    {cap timeout : Nat} {before next : Cursor} {after : RustSearchInit.State query}
    (result : NativeUseSearchExpandPlan14.ResultAt ctx (.complete next) (.complete after))
    (kept : NativeUseSearchExpansionCheck14.Keeps ctx before next cap timeout)
    (ready : RustSearchExpand.Ready ctx.scan.profile cap after) :
    World ctx cap timeout next after :=
  ⟨result.state,kept.valid,kept.graphs,kept.needles,kept.clock,kept.stateLimit,result.counter,result.observations,ready⟩

theorem trace {bytes manifest keyRows rows} (im : NativeUseSearchNext14.Image bytes manifest)
    (keys : Image keyRows) {query : Query} {ctx : Context query rows} {cap deadline timeout fuel : Nat}
    (advance : ctx.scan.advance = im.step.advance.plan) (program : ctx.scan.program = keys.program)
    (frame : ctx.scan.frame.Space) (scale : 1000000*timeout = deadline)
    {cursor : Cursor} {before : RustSearchInit.State query} {logical : RustSearchDriver.Report query}
    (world : World ctx cap timeout cursor before)
    (certified : check ctx cap deadline fuel cursor before = true)
    (ran : RustSearchDriver.drive ctx.scan.profile cap deadline ctx.scan.clock fuel before = some logical) :
    ∃ physical, Trace ctx cap deadline fuel cursor before physical logical := by
  induction fuel generalizing cursor before logical with
  | zero =>
    obtain ⟨ring,image⟩ := world.physical
    let geometry := NativeUseSearchHeadCheck14.geometry (checked_head image certified) image world.needles
      world.clock world.observations
    cases pending : before.store.queue with
    | nil => exact NativeUseSearchDrivePlan14.empty geometry pending ran
    | cons id tail =>
      rw [RustSearchDriver.drive.eq_1] at ran
      simp [queuePop,pending] at ran
  | succ fuel ih =>
    obtain ⟨ring,image⟩ := world.physical
    have headCheck := checked_head image certified
    let geometry := NativeUseSearchHeadCheck14.geometry headCheck image world.needles world.clock world.observations
    cases pending : before.store.queue with
    | nil => exact NativeUseSearchDrivePlan14.empty geometry pending ran
    | cons id tail =>
      by_cases late : deadline ≤ ctx.scan.clock before.observations
      · obtain ⟨physical,_,timed⟩ := NativeUseSearchHeadPlan14.timeout_trace
          (fuel := fuel) geometry world.ready pending (scale.symm ▸ late)
        exact ⟨physical,NativeUseSearchDrivePlan14.align (scale ▸ timed) ran⟩
      · have timely : ctx.scan.clock before.observations < deadline := Nat.lt_of_not_ge late
        obtain ⟨current,node,nextQ,popped⟩ := NativeUseSearchHeadPlan14.head_some geometry world.ready pending
        let afterPop := RustSearchExpand.poll {before with store := {before.store with queue := tail}}
        have selected : nodeAt afterPop.store current.id = some node := by rw [popped.index]; exact popped.selected
        have active : NativeUseSearchDrive14.Active ctx deadline before current {before.store with queue := tail} node :=
          ⟨by simpa [popped.index] using popped.typed,timely,selected⟩
        have admitted := world.ready.store.admitted node.key ((world.ready.store.synchronized node.key).mpr
          (Or.inl (List.mem_map_of_mem (List.mem_of_getElem? popped.selected))))
        have queryCorrect := RustSearchMachine.queryBad_correct query ctx.scan.profile node.key admitted
        cases hit : RustSearchMachine.semanticBad query ctx.scan.profile (RustSearchMachine.meaning query node.key) with
        | true =>
          have accepted : RustSearchMachine.queryBad query node.key = some true := by rwa [hit] at queryCorrect
          obtain ⟨physical,_,found⟩ := NativeUseSearchHeadPlan14.found_trace
            (fuel := fuel) geometry world.ready pending popped.selected (scale.symm ▸ timely) accepted
          exact ⟨physical,NativeUseSearchDrivePlan14.align (scale ▸ found) ran⟩
        | false =>
          have miss : RustSearchMachine.queryBad query node.key = some false := by rwa [hit] at queryCorrect
          have headRan : head ctx cursor = some (.expand current (NativeUseSearchAccept14.expandBlock query)) := by
            have notExpired : ¬1000000*timeout ≤ ctx.scan.clock before.observations := by rwa [scale]
            simpa [NativeUseSearchHeadPlan14.expected,notExpired,miss] using popped.ran
          obtain ⟨labels,outgoing⟩ := RustSearchExpand.outgoing_total query node.key admitted
          have readOld := NativeUseSearchQueue14.read_exact image.ring
          have readNew := NativeUseSearchQueue14.read_exact popped.physical.ring
          have geometryFits :
              (setup ctx cursor current nextQ labels = true ∧
                NativeUseSearchExpansionCert14.check ctx cursor current nextQ afterPop cap deadline labels = true) ∧
              (match NativeUseSearchDrive14.expand ctx cursor current,
                  RustSearchExpand.expand ctx.scan.profile cap current.id deadline ctx.scan.clock afterPop with
              | some (.complete next),some (.complete after) => check ctx cap deadline fuel next after
              | some (.timeout _),some (.timeout _ _) | some (.limit _),some (.limit _ _) => true
              | _,_ => false) = true := by
            rw [check.eq_1] at certified
            simp only [readOld,headCheck,popped.typed,headRan,readNew,show
              nodeAt (RustSearchExpand.poll {before with store := {before.store with queue := tail}}).store current.id =
                some node from selected,outgoing,Bool.and_eq_true,Bool.true_and] at certified
            exact certified
          obtain ⟨activeBounds,configBounds,capApart,localRoom,space,funds⟩ := setup_sound geometryFits.1.1
          have admittedActive := NativeUseSearchActivationCheck14.active headCheck activeBounds popped world.valid
            world.graphs world.counter world.observations
          have capWord := SameBytes.word (fun p lo hi =>
            popped.bytes p (NativeUseSearchHeadCheck14.avoids_pop capApart ⟨⟨ctx.scan.layout.storage.stateLimit,8⟩,
              by simp,lo,hi⟩)) world.stateLimit
          have logicalRest :
              (RustSearchExpand.expand ctx.scan.profile cap current.id deadline ctx.scan.clock afterPop).bind
                (fun result => match result with
                  | .complete after => RustSearchDriver.drive ctx.scan.profile cap deadline ctx.scan.clock fuel after
                  | .timeout after suffix => some ⟨.timeoutExpansion current.id suffix,after⟩
                  | .limit after suffix => some ⟨.stateLimit current.id suffix,after⟩) = some logical := by
            rw [RustSearchDriver.drive.eq_1,active.taken] at ran
            simp [late,active.selected,miss] at ran
            exact ran
          cases result : RustSearchExpand.expand ctx.scan.profile cap current.id deadline ctx.scan.clock afterPop with
          | none => simp [result] at logicalRest
          | some semantic =>
            have scanRan : RustSearchExpand.run ctx.scan.profile cap current.id deadline ctx.scan.clock
                (RustSearchExpand.representatives labels) afterPop = some semantic := by
              simpa [RustSearchExpand.expand,selected,outgoing] using result
            have flow := RustSearchExpand.run_trace ctx.scan.profile cap current.id deadline ctx.scan.clock
              (RustSearchExpand.representatives labels) afterPop semantic scanRan
            obtain ⟨physical,didExpand,_,resultAt,kept⟩ :=
              NativeUseSearchExpansionCert14.expands im keys advance program admittedActive popped.ready selected outgoing flow
                popped.afterHead.needles popped.afterHead.clock capWord configBounds localRoom space funds frame scale geometryFits.1.2
            cases semantic with
            | complete after =>
              cases physical with
              | complete next =>
                obtain ⟨typedResult,semanticRun,accounted⟩ := RustSearchExpand.expand_prefix_invariant ctx.scan.profile
                  cap current.id deadline (afterPop.generated+(RustSearchExpand.representatives labels).length) ctx.scan.clock
                  (RustSearchExpand.representatives labels) afterPop node popped.ready selected (Nat.le_refl _)
                cases Option.some.inj (semanticRun.symm.trans scanRan)
                have nextWorld := continued_world resultAt kept accounted.1
                have passed : check ctx cap deadline fuel next after = true := by simpa [didExpand,result] using geometryFits.2
                have nativeTail : RustSearchDriver.drive ctx.scan.profile cap deadline ctx.scan.clock fuel after = some logical :=
                  by simpa [result] using logicalRest
                obtain ⟨report,rest⟩ := ih nextWorld passed nativeTail
                exact ⟨report,.resume headRan active miss didExpand result rest⟩
              | timeout _ | limit _ => exact False.elim resultAt
            | timeout after suffix =>
              cases physical with
              | timeout next => exact ⟨_,NativeUseSearchDrivePlan14.align
                  (.timeoutExpansion headRan active miss didExpand result) ran⟩
              | complete _ | limit _ => exact False.elim resultAt
            | limit after suffix =>
              cases physical with
              | limit next => exact ⟨_,NativeUseSearchDrivePlan14.align
                  (.stateLimit headRan active miss didExpand result) ran⟩
              | complete _ | timeout _ => exact False.elim resultAt

end RegexRel.SourceMatch.Trust.NativeUseSearchDriveCert14
