module

public import RegexRel.SourceMatch.Trust.NativeUseSearchExpandPlan14
public import RegexRel.SourceMatch.Trust.NativeUseSearchVerdict14

/-! The typed driver supplies control flow, and the layout proof
    supplies the memory geometry at each reachable head. Construct the
    corresponding native trace, including successor and scan receipts,
    rather than assuming those receipts as inputs. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchDrivePlan14

open NativeUseSearchDrive14 (Context Cursor Report Trace head)
open NativeUseSearchExpandPlan14 (Feasible ResultAt)
open NativeUseSearchHeadPlan14 (Geometry Popped)
open RustSearchMachine (Query)
open RustSearchStorage (nodeAt queuePop)
open SourceRelation.Checked.CapturedKeys14 (Image)

structure LayoutProof {query : Query} {rows : List String} (ctx : Context query rows)
    (cap deadline : Nat) (world : Cursor → RustSearchInit.State query → Prop) : Prop where
  head : ∀ cursor before, world cursor before →
    ∃ ring timeout, Geometry ctx cursor ring timeout before ∧
      RustSearchExpand.Ready ctx.scan.profile cap before ∧ 1000000*timeout = deadline
  expand : ∀ cursor before, world cursor before →
    ∀ id timeout tail current node ring, Popped ctx cursor before id timeout cap tail current node ring →
    RustSearchMachine.queryBad query node.key = some false →
    ∀ labels semantic, RustSearchExpand.outgoing query node.key = some labels →
    RustSearchExpand.PrefixTrace ctx.scan.profile cap current.id deadline ctx.scan.clock
      (RustSearchExpand.poll {before with store := {before.store with queue := tail}})
      (RustSearchExpand.representatives labels) semantic →
    ∃ scanWorld, Feasible ctx cursor current ring
      (RustSearchExpand.poll {before with store := {before.store with queue := tail}})
      cap deadline labels semantic scanWorld
  resume : ∀ cursor before, world cursor before →
    ∀ id timeout tail current node ring, Popped ctx cursor before id timeout cap tail current node ring →
    RustSearchMachine.queryBad query node.key = some false →
    ∀ next after, NativeUseSearchDrive14.expand ctx cursor current = some (.complete next) →
      ResultAt ctx (.complete next) (.complete after) → world next after

theorem align {query : Query} {rows : List String} {ctx : Context query rows}
    {cap deadline fuel : Nat} {cursor : Cursor} {before : RustSearchInit.State query}
    {logical actual : RustSearchDriver.Report query} {physical : Report}
    (observed : Trace ctx cap deadline fuel cursor before physical actual)
    (ran : RustSearchDriver.drive ctx.scan.profile cap deadline ctx.scan.clock fuel before = some logical) :
    Trace ctx cap deadline fuel cursor before physical logical :=
  (Option.some.inj (observed.runs.2.1.symm.trans ran)) ▸ observed

theorem empty {query : Query} {rows : List String} {ctx : Context query rows}
    {cap deadline fuel : Nat} {cursor : Cursor} {before : RustSearchInit.State query}
    {logical : RustSearchDriver.Report query} {ring : NativeUseSearchQueue14.Descriptor} {timeout : Nat}
    (geometry : Geometry ctx cursor ring timeout before) (pending : before.store.queue = [])
    (ran : RustSearchDriver.drive ctx.scan.profile cap deadline ctx.scan.clock fuel before = some logical) :
    ∃ physical, Trace ctx cap deadline fuel cursor before physical logical := by
  have popped : queuePop before.store = none := by simp [queuePop,pending]
  exact ⟨_,align (.exhausted popped (pending ▸ geometry.head.ring)) ran⟩

theorem trace_of_drive {bytes manifest keyRows rows} (im : NativeUseSearchNext14.Image bytes manifest)
    (keys : Image keyRows) {query : Query} {ctx : Context query rows} {cap deadline fuel : Nat}
    {world : Cursor → RustSearchInit.State query → Prop}
    (advance : ctx.scan.advance = im.step.advance.plan) (program : ctx.scan.program = keys.program)
    (layout : LayoutProof ctx cap deadline world)
    {cursor : Cursor} {before : RustSearchInit.State query} {logical : RustSearchDriver.Report query}
    (safe : world cursor before)
    (ran : RustSearchDriver.drive ctx.scan.profile cap deadline ctx.scan.clock fuel before = some logical) :
    ∃ physical, Trace ctx cap deadline fuel cursor before physical logical := by
  induction fuel generalizing before cursor logical with
  | zero =>
    obtain ⟨ring,timeout,geometry,_,_⟩ := layout.head cursor before safe
    cases pending : before.store.queue with
    | nil => exact empty geometry pending ran
    | cons id tail =>
      rw [RustSearchDriver.drive.eq_1] at ran
      simp [queuePop,pending] at ran
  | succ fuel ih =>
    obtain ⟨ring,timeout,geometry,ready,scale⟩ := layout.head cursor before safe
    cases pending : before.store.queue with
    | nil => exact empty geometry pending ran
    | cons id tail =>
      by_cases late : deadline ≤ ctx.scan.clock before.observations
      · obtain ⟨physical,typed,trace⟩ := NativeUseSearchHeadPlan14.timeout_trace
          (fuel := fuel) geometry ready pending (scale.symm ▸ late)
        exact ⟨physical,align (scale ▸ trace) ran⟩
      · obtain ⟨current,node,nextQ,popped⟩ := NativeUseSearchHeadPlan14.head_some geometry ready pending
        let afterPop := RustSearchExpand.poll {before with store := {before.store with queue := tail}}
        have status : ctx.scan.clock before.observations < deadline := Nat.lt_of_not_ge late
        have valid := ready.store.admitted node.key ((ready.store.synchronized node.key).mpr
          (Or.inl (List.mem_map_of_mem (List.mem_of_getElem? popped.selected))))
        have selected : nodeAt afterPop.store current.id = some node := by
          rw [popped.index]
          exact popped.selected
        have active : NativeUseSearchDrive14.Active ctx deadline before current {before.store with queue := tail} node :=
          ⟨by simpa [popped.index] using popped.typed,status,selected⟩
        have queried := RustSearchMachine.queryBad_correct query ctx.scan.profile node.key valid
        cases hit : RustSearchMachine.semanticBad query ctx.scan.profile (RustSearchMachine.meaning query node.key) with
        | true =>
          have accepted : RustSearchMachine.queryBad query node.key = some true := by rwa [hit] at queried
          obtain ⟨physical,typed,trace⟩ := NativeUseSearchHeadPlan14.found_trace
            (fuel := fuel) geometry ready pending popped.selected (scale.symm ▸ status) accepted
          exact ⟨physical,align (scale ▸ trace) ran⟩
        | false =>
          have miss : RustSearchMachine.queryBad query node.key = some false := by rwa [hit] at queried
          have headRan : head ctx cursor = some (.expand current (NativeUseSearchAccept14.expandBlock query)) := by
            have notExpired : ¬1000000*timeout ≤ ctx.scan.clock before.observations := by rwa [scale]
            simpa [NativeUseSearchHeadPlan14.expected,notExpired,miss] using popped.ran
          have continued :
              (RustSearchExpand.expand ctx.scan.profile cap current.id deadline ctx.scan.clock afterPop).bind
                (fun result => match result with
                  | .complete after => RustSearchDriver.drive ctx.scan.profile cap deadline ctx.scan.clock fuel after
                  | .timeout after suffix => some ⟨.timeoutExpansion current.id suffix,after⟩
                  | .limit after suffix => some ⟨.stateLimit current.id suffix,after⟩) = some logical := by
            have unfolded := ran
            rw [RustSearchDriver.drive.eq_1,active.taken] at unfolded
            simp [late,active.selected,miss] at unfolded
            exact unfolded
          cases expansion : RustSearchExpand.expand ctx.scan.profile cap current.id deadline ctx.scan.clock afterPop with
          | none => simp [expansion] at continued
          | some semantic =>
            obtain ⟨labels,outgoing⟩ := RustSearchExpand.outgoing_total query node.key valid
            have ranScan : RustSearchExpand.run ctx.scan.profile cap current.id deadline ctx.scan.clock
                (RustSearchExpand.representatives labels) afterPop = some semantic := by
              simpa [RustSearchExpand.expand,selected,outgoing] using expansion
            have semanticTrace := RustSearchExpand.run_trace ctx.scan.profile cap current.id deadline ctx.scan.clock
              (RustSearchExpand.representatives labels) afterPop semantic ranScan
            obtain ⟨scanWorld,space⟩ := layout.expand cursor before safe id timeout tail current node nextQ
              popped miss labels semantic outgoing semanticTrace
            obtain ⟨physical,didExpand,_,resultAt⟩ := space.executes im keys advance program selected outgoing semanticTrace
            cases semantic with
            | complete after =>
              cases physical with
              | complete next =>
                have readyNext := layout.resume cursor before safe id timeout tail current node nextQ
                  popped miss next after didExpand resultAt
                have runsNext : RustSearchDriver.drive ctx.scan.profile cap deadline ctx.scan.clock fuel after =
                    some logical := by simpa [expansion] using continued
                obtain ⟨physical,nextTrace⟩ := ih readyNext runsNext
                exact ⟨physical,.resume headRan active miss didExpand expansion nextTrace⟩
              | timeout _ | limit _ => exact False.elim resultAt
            | timeout after suffix =>
              cases physical with
              | timeout next => exact ⟨_,align (.timeoutExpansion headRan active miss didExpand expansion) ran⟩
              | complete _ | limit _ => exact False.elim resultAt
            | limit after suffix =>
              cases physical with
              | limit next => exact ⟨_,align (.stateLimit headRan active miss didExpand expansion) ran⟩
              | complete _ | timeout _ => exact False.elim resultAt

theorem decides_with_layout {bytes manifest keyRows rows} (im : NativeUseSearchNext14.Image bytes manifest)
    (keys : Image keyRows) {query : Query} {ctx : Context query rows} {cap deadline wordMax : Nat}
    {arena : NativeParserStore14.Arena} {initial : NativeUseSearchInit14.Layout}
    {views : NativeUseSearchStart14.Views query} {world : Cursor → RustSearchInit.State query → Prop}
    (advance : ctx.scan.advance = im.step.advance.plan) (program : ctx.scan.program = keys.program)
    (layout : LayoutProof ctx cap deadline world)
    (startAt : NativeUseSearchStart14.At arena.u query views)
    (initSpace : ∀ key, RustSearchMachine.start query ctx.scan.profile = some key →
      NativeUseSearchInit14.Geometry keys.program arena.u initial key)
    (startsWorld : ∀ s before, NativeUseSearchInit14.run ctx.scan.program ctx.scan.service
      arena.u initial query ctx.scan.profile views = some s →
      RustSearchInit.initSearch ctx.scan.profile cap (RustSearchStorage.forCap cap) = some before →
      world ⟨NativeJointScoped14.replace arena s,[initial.source.base],0⟩ before)
    (enough : NativeUseSearchFullCover14.capacity query ≤ cap)
    (arithmetic : RustSearchRegionComplete.ArithmeticFits cap (RustSearchResources.fanout query) wordMax)
    (timely : ∀ i < cap*(RustSearchResources.fanout query+1), ctx.scan.clock i < deadline) :
    ∃ physical, NativeUseSearchDrive14.run ctx arena initial views cap = some physical ∧
      NativeUseSearchVerdict14.Decides ctx.scan.profile physical := by
  have positive : 0 < cap := by
    have complete := NativeUseSearchFullCover14.cover_checked query ctx.scan.profile
    have included := ((RustSearchRegion.checkCover_iff ctx.scan.profile (NativeUseSearchFullCover14.cover query)).mp
      complete).deadMember
    exact (List.length_pos_of_mem included).trans_le ((NativeUseSearchFullCover14.cover_length query).trans_le enough)
  obtain ⟨s,before,key,native,started,_,_,_,_,_,_,_,_⟩ :=
    NativeUseSearchInit14.initialize_refines keys ctx.scan.service ctx.scan.profile startAt positive initSpace
  have nativeStart : NativeUseSearchInit14.run ctx.scan.program ctx.scan.service arena.u initial query ctx.scan.profile views =
      some s := program.symm ▸ native
  obtain ⟨logical,ran,correct⟩ :=
    NativeUseSearchFullCover14.run_correct ctx.scan.profile cap deadline wordMax ctx.scan.clock enough arithmetic timely
  have drove : RustSearchDriver.drive ctx.scan.profile cap deadline ctx.scan.clock cap before = some logical := by
    simpa [RustSearchDriver.run,started] using ran
  obtain ⟨physical,reaches⟩ := trace_of_drive im keys advance program layout (startsWorld s before nativeStart started) drove
  obtain ⟨reported,_,agrees⟩ := NativeUseSearchDrive14.run_refines positive nativeStart started reaches
  exact ⟨physical,reported,NativeUseSearchVerdict14.transfer agrees correct⟩

end RegexRel.SourceMatch.Trust.NativeUseSearchDrivePlan14
