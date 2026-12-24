module

public import RegexRel.SourceRelation.Checked.CommandMatch

/-! Identify the timing fields of a returned Match record with the
absolute readings selected by the actual analyzed graph and subject. -/
@[expose] public section
namespace RegexRel.SourceRelation.Checked.Command42

open SourceMatch SourceMatch.Trust
open MatchRelG3RawNfa (NativeConfig resultRecord)
open PublicMatchExecution (Analysis)
open RustPublicParsedMatch (sourceWord)

set_option maxRecDepth 15000
set_option maxHeartbeats 5500000

variable {files : PublicPin.Files} {cfg : NativeConfig} {text input : String}
  {host : MatchHost} {time : Public.Time}

private theorem nestedAnalysis (c : FrameMatch.Certificate files)
    {b : LiveBuild.Built} {w : NativeConfig} {wire : MatchRelG3Lift.Out}
    (width : text.utf8ByteSize < 2^64) (parsed : Parse.run w text = .ok b.tree)
    (built : Build.run (ArenaPlan.reserve b.tree) b.tree = some b.graph)
    (done : NestedMatch.execute c (ArenaPlan.reserve b.tree) time w text input =
      some (.ok wire,[.graph,.expression])) :
    ∃ a, ForwardMatch.analyze c.base (ArenaPlan.reserve b.tree) time w b.graph input = some a ∧
      MatchCleanup.finish c.base.base.analyzerExit b.tree b.graph a.report a.validation =
        some (.ok wire,[.graph,.expression]) := by
  obtain ⟨r,ran,returned⟩ := Option.map_eq_some_iff.mp done
  obtain ⟨reader,entry,ok⟩ := NestedMatch.entered c w text width
  rw [parsed] at ok
  have path := ran
  rw [NestedMatch.run,NestedMatch.finish,NestedMatch.prepare,entry] at path
  obtain ⟨⟨prepared,drops,events⟩,yes,next⟩ := Option.bind_eq_some_iff.mp path
  simp only [NestedMatch.prepareUsing,Option.map_some,Bind.bind,Option.bind_some,
    NestedFrames.Receipt.visible,ok] at yes
  obtain ⟨g,_,same⟩ := Option.bind_eq_some_iff.mp yes
  cases same
  obtain ⟨a,_,step⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨o,_,eq⟩ := Option.bind_eq_some_iff.mp step
  cases eq
  obtain ⟨_,t,g,_,_,read,got,_,work,clean,_⟩ :=
    NestedMatch.returned_analysis c _ _ _ _ _ width ran rfl
  rw [parsed] at read
  cases read
  rw [built] at got
  cases got
  exact ⟨_,work,clean.trans (congrArg some returned)⟩

private theorem forwardWorker (c : ForwardMatch.Certificate files) (rs : RustNfaArena.Resources)
    (time : Public.Time) (cfg : NativeConfig) (graph : RustNfaArena.Nfa) (input : String)
    (wf : RustNfaArena.NfaWF rs graph) (width : (sourceWord input).length < 2^64) :
    let x := Public.invocation rs time.worker cfg graph input
    ∃ model actual, NfaProfile.Runs x model ∧
      ForwardMatch.worker c rs time cfg graph input = .ok actual ∧
      Timed.Correct (Seen.laws Public.collisions) x 0 model actual := by
  let exec := (ForwardMatch.route c).base.shared.outer.core.exec
  let x := Public.invocation rs time.worker cfg graph input
  have agrees : MatchRelC3Timed.CallsAgree (ForwardMatch.methods c) graph rs.stateSlots := by
    rw [ForwardMatch.methods_exact]
    exact EdgeRoute.methods_agree _ _ _
  obtain ⟨model,actual,ran,out,correct,_⟩ := MatchExecution.worker_total exec
    Public.collisions (ForwardMatch.methods c) x wf wf.stateSlots agrees width
  refine ⟨model,actual,ran,?_,correct⟩
  rw [ForwardMatch.worker, DefaultMatchCall.run_exact, DecodedMatch.worker_exact]
  exact out

private theorem worker_clock_shape {x : MatchRelC3Timed.Invocation} {model : RustNfaMatch.Report}
    {actual : ForwardMatch.Worker}
    (checked : Timed.Correct (Seen.laws Public.collisions) x 0 model actual) :
    workerReadings actual = .worker model.polls
      (match model.stop with | .decided _ => true | _ => false) := by
  obtain ⟨raw,count,_⟩ := checked.observations
  unfold workerReadings
  rw [raw,count,Nat.add_sub_cancel]
  cases stop : model.stop with
  | decided bit => cases bit <;> (simp [MatchRelC3Timed.projectReport,stop]; rfl)
  | timeout | stateLimit => simp [MatchRelC3Timed.projectReport,stop]; rfl

theorem match_worker_phases (c : Match42.Certificate files)
    (scope : Scope.Canonical cfg [text,input]) (clock : host.clock.valid = true)
    {record : MatchReport.Record}
    (seen : (measureMatch c cfg text input host).receipt.output =
      .ok (.worker (some (.ok (.inl record),[.graph,.expression])))) :
    let reads := (measureMatch c cfg text input host).readings
    ∃ polls replay, reads = .worker polls replay ∧
      record.phases = ⟨host.clock.frontend.parsing.millis, host.clock.frontend.building.millis,
        Clock.millis (host.clock.read 4) (host.clock.read (5 + polls)), 0,
        if replay then Clock.millis (host.clock.read (5 + polls + 1))
          (host.clock.read (5 + polls + 2)) else 0⟩ ∧
      (replay = true ↔ record.verdict = .yes ∨ record.verdict = .no) := by
  let front := Match42.front c.live (Match42.parserLimits host.limits) host.bytes
    (Match42.policy cfg host.bytes) cfg text
  have width : text.utf8ByteSize < 2^64 := (scope.bytes text (by simp)).trans_lt (by decide)
  have admitted := Match42.front_cases c.live (Match42.parserLimits host.limits) host.bytes
    (Match42.policy cfg host.bytes) cfg text width
  change (match front.output with | .error (.denied cut) => _ | .error .invalidDomain => _ | .ok _ => _) at admitted
  have execution :
      ∃ f, front.output = .ok f ∧
        (matchAfter c cfg input host f).receipt.output =
          .ok (.worker (some (.ok (.inl record),[.graph,.expression]))) ∧
        (measureMatch c cfg text input host).readings = (matchAfter c cfg input host f).readings := by
    cases prepared : front.output with
    | error e =>
      have contradiction : (measureMatch c cfg text input host).receipt.output =
          .error (LiveBuild.Fault.map Match42.Cut.prepare e) := by
        have tagged : (front.tag Match42.Cut.prepare).output =
            .error (LiveBuild.Fault.map Match42.Cut.prepare e) := by
          change front.output.mapError (LiveBuild.Fault.map Match42.Cut.prepare) = _
          rw [prepared]
          rfl
        unfold measureMatch
        change (match (front.tag Match42.Cut.prepare).output with
          | .error e => (⟨.syntaxFault,⟨(front.tag Match42.Cut.prepare).paid,.error e⟩⟩ : MatchObservation)
          | .ok f => ⟨(matchAfter c cfg input host f).readings,
              (matchAfter c cfg input host f).receipt.prepend (front.tag Match42.Cut.prepare).paid⟩).receipt.output = _
        rw [tagged]
      rw [contradiction] at seen
      cases seen
    | ok f =>
      have observed : measureMatch c cfg text input host =
          ⟨(matchAfter c cfg input host f).readings,
            (matchAfter c cfg input host f).receipt.prepend (front.paid.map Match42.Cut.prepare)⟩ := by
        unfold measureMatch LiveBuild.Receipt.tag
        change (match front.output.mapError (LiveBuild.Fault.map Match42.Cut.prepare) with
          | .error e => _
          | .ok v => _) = _
        rw [prepared]
        rfl
      exact ⟨f,rfl, by simpa [observed,LiveBuild.Receipt.prepend] using seen,
        by rw [observed]⟩
  obtain ⟨f,prepared,finished,reads⟩ := execution
  obtain ⟨n,b,w,a,rfl,worker,remaining,analyzed,returned⟩ := matchAfter_worker c cfg input host f finished
  rw [prepared] at admitted
  obtain ⟨parsed,sized,built⟩ := admitted
  let readings := (matchAfter c cfg input host (.ready n b)).readings
  let time := readings.time host.clock
  obtain ⟨domain,grammar,read⟩ := Match42.tight_domain scope
    (readings.valid host.clock clock input.length) parsed sized remaining
  have nested := (NestedMatch.full_return c.live.parser.frame domain).2
  obtain ⟨tree,graph,model,out,obs,detail,closed,_⟩ := nested.admitted.mp grammar
  have sameTree := Except.ok.inj (detail.parsed.symm.trans read)
  subst tree
  have sameGraph := Option.some.inj (detail.built.symm.trans built)
  subst graph
  obtain ⟨actual,analyzed2,closed2⟩ := nestedAnalysis c.live.parser.frame width read built closed
  have sameActual : actual = a := Option.some.inj (analyzed2.symm.trans analyzed)
  subst actual
  rw [Match42.finish,closed2,Guarded.restore] at returned
  have eqRecord : record =
      {resultRecord w time.measured b.graph time.worker input model with cfg := cfg.settings} := by
    injection returned with wireEq
    injection wireEq with outEq
    injection outEq with reportEq
    injection reportEq with recordEq
    exact (Sum.inl.inj recordEq).symm
  obtain ⟨model2,actual,ran,workerRun,checked⟩ := forwardWorker c.live.parser.frame.base
    (ArenaPlan.reserve b.tree) time w b.graph input detail.layout.wf domain.scalarWidth
  have sameModel := Option.some.inj (ran.symm.trans detail.worker.model)
  subst model2
  have actualSeen := (ForwardMatch.analyzed c.live.parser.frame.base
    (ArenaPlan.reserve b.tree) time w b.graph input analyzed).1
  rw [workerRun] at actualSeen
  have actualEq : actual = a.worker := Option.some.inj actualSeen
  subst actual
  have selected := worker.trans (worker_clock_shape checked)
  have samples := matchSamples_valid host.clock clock
  have elapsed : MatchSource.clock time.worker model.polls =
      Clock.millis (host.clock.read 4) (host.clock.read (5 + model.polls)) := by
    change MatchSource.clock (matchSamples host.clock) model.polls = _
    simp [MatchSource.clock,MatchSource.nanos,MatchSource.elapsed,Clock.millis,
      MatchSource.millis,samples.1,samples.2]
  let replay := match model.stop with | .decided _ => true | _ => false
  refine ⟨model.polls,replay,reads.trans selected,?_,?_⟩
  · have chosen : readings = .worker model.polls replay := selected
    have builtClock := readings.frontend_exact host.clock
    rw [eqRecord]
    change (resultRecord w time.measured b.graph time.worker input model).phases = _
    rw [detail.phases, builtClock.1, builtClock.2, elapsed]
    have measured := (match_validation_readings host.clock clock model.polls).2.2
    change ((MatchReadings.worker model.polls true).time host.clock).measured.validationMs = _ at measured
    cases stop : model.stop with
    | decided ans =>
      have selectedTime : time = (MatchReadings.worker model.polls true).time host.clock :=
        congrArg (fun (r : MatchReadings) => r.time host.clock) (by simpa [replay,stop] using chosen)
      simp [MatchJSON.validationCost,replay,stop]
      exact (congrArg (fun (t : Public.Time) => t.measured.validationMs) selectedTime).trans measured
    | stateLimit key | timeout => simp [MatchJSON.validationCost,replay,stop]
  · rw [eqRecord]
    change (replay = true ↔ (resultRecord w time.measured b.graph time.worker input model).verdict = .yes ∨
      (resultRecord w time.measured b.graph time.worker input model).verdict = .no)
    have status := MatchRelG3RawNfa.report_status w time.measured b.graph time.worker input model
    rw [status.1,status.2.1]
    cases stop : model.stop with
    | decided ans => cases ans <;> simp [replay,stop]
    | stateLimit key | timeout => simp [replay,stop]

theorem measuredMatch_worker (c : Match42.Certificate files)
    (scope : Scope.Canonical cfg [text,input]) (clock : host.clock.valid = true)
    {record : MatchReport.Record} {draft : Draft}
    (measured : MeasuredMatch c cfg text input host time
      (.worker (some (.ok (.inl record),[.graph,.expression]))) draft) :
    ∃ polls replay span,
      draft = .report (matchFields record) span ∧
      (let start := 5 + polls + if replay then 3 else 1
       span = ⟨host.clock.read start, host.clock.read (start + 1)⟩) ∧
      record.phases = ⟨host.clock.frontend.parsing.millis, host.clock.frontend.building.millis,
        Clock.millis (host.clock.read 4) (host.clock.read (5 + polls)), 0,
        if replay then Clock.millis (host.clock.read (5 + polls + 1))
          (host.clock.read (5 + polls + 2)) else 0⟩ ∧
      (replay = true ↔ record.verdict = .yes ∨ record.verdict = .no) := by
  obtain ⟨_,returned,rendered⟩ := measured
  obtain ⟨polls,replay,reads,phases,validates⟩ := match_worker_phases c scope clock returned
  let span := (MatchReadings.worker polls replay).span host.clock
  have report : draft = .report (matchFields record) span := by
    rw [reads] at rendered
    exact (Option.some.inj rendered).symm
  exact ⟨polls,replay,span,report,(match_worker_render_readings host.clock clock polls replay).2.2.1,
    phases,validates⟩


end RegexRel.SourceRelation.Checked.Command42
