module

public import RegexRel.SourceRelation.Checked.CommandFields

/-! The Match command uses the actual worker's terminal read to locate the
validator and formatter readings in the same absolute clock stream. The
suspended analysis pays the original Match42 journal. -/
@[expose] public section
namespace RegexRel.SourceRelation.Checked.Command42

open SourceMatch SourceMatch.Trust
open MatchRelG3RawNfa (NativeConfig)
open LiveBuild (Plan Receipt FirstDenial)
open Match42 (Cut Reply)
open Relation42 (Time)

set_option maxRecDepth 15000
set_option maxHeartbeats 3500000

structure MatchHost where
  clock : Time
  limits : Match42.Site → Nat
  bytes : Nat

inductive MatchReadings where
  | syntaxFault
  | parsed
  | built
  | worker (polls : Nat) (validate : Bool)
  deriving DecidableEq, Repr

def MatchReadings.renderIndex : MatchReadings → Nat
  | .syntaxFault => 0
  | .parsed => 2
  | .built => 4
  | .worker polls validate => 5 + polls + if validate then 3 else 1

def MatchReadings.span (r : MatchReadings) (t : Time) : Clock.Span :=
  ⟨t.read r.renderIndex, t.read (if r = .syntaxFault then 0 else r.renderIndex + 1)⟩

def matchSamples (t : Time) : MatchSource.Samples :=
  if valid : t.valid = true then
    ⟨t.read 4, (fun i => t.read (5 + i)),
      (fun {_ _} h => t.ordered valid (by omega)), (fun _ => t.ordered valid (by omega))⟩
  else ⟨t.read 4, (fun _ => t.read 4), (fun {_ _} _ => le_rfl), (fun _ => le_rfl)⟩

def MatchReadings.time (r : MatchReadings) (t : Time) : Public.Time :=
  let gap := match r with
    | .worker polls true => t.read (5 + polls + 1) - t.read (5 + polls)
    | _ => 0
  let duration := match r with
    | .worker polls true => t.read (5 + polls + 2) - t.read (5 + polls + 1)
    | _ => 0
  ⟨t.read 0, t.read 1, t.read 2, t.read 3, matchSamples t, gap, duration⟩

theorem matchSamples_valid (t : Time) (valid : t.valid = true) :
    (matchSamples t).start = t.read 4 ∧
      ∀ i, (matchSamples t).stamps i = t.read (5 + i) := by
  simp [matchSamples, valid]

theorem MatchReadings.valid (r : MatchReadings) (t : Time) (valid : t.valid = true) (n : Nat) :
    (r.time t).Valid n := by
  have samples := matchSamples_valid t valid
  refine ⟨?_, t.duration valid 0 1, t.duration valid 2 3, ?_, ?_⟩
  · exact ⟨t.ordered valid (by decide : 0 ≤ 1), t.ordered valid (by decide : 1 ≤ 2),
      t.ordered valid (by decide : 2 ≤ 3), by
        change t.read 3 ≤ (matchSamples t).start
        rw [samples.1]
        exact t.ordered valid (by decide : 3 ≤ 4)⟩
  · cases r with
    | worker polls replay =>
      cases replay
      · exact (by decide : 0 < 2 ^ 64 * 1000000000)
      · exact t.duration valid (5 + polls + 1) (5 + polls + 2)
    | syntaxFault | parsed | built => exact (by decide : 0 < 2 ^ 64 * 1000000000)
  · intro i _
    simpa [MatchReadings.time, MatchSource.nanos, MatchSource.elapsed, samples.1, samples.2]
      using t.duration valid 4 (5 + i)

theorem match_validation_readings (t : Time) (valid : t.valid = true) (polls : Nat) :
    let time := (MatchReadings.worker polls true).time t
    time.validationStart polls = t.read (5 + polls + 1) ∧
    time.validationEnd polls = t.read (5 + polls + 2) ∧
    time.measured.validationMs = Clock.millis (t.read (5 + polls + 1)) (t.read (5 + polls + 2)) := by
  have samples := (matchSamples_valid t valid).2 polls
  have first := t.ordered valid (show 5 + polls ≤ 5 + polls + 1 by omega)
  have next := t.ordered valid (show 5 + polls + 1 ≤ 5 + polls + 2 by omega)
  dsimp [MatchReadings.time, Public.Time.validationStart, Public.Time.validationEnd,
    Public.Time.measured, Clock.millis, MatchSource.millis]
  rw [samples]
  omega

theorem MatchReadings.frontend_exact (r : MatchReadings) (t : Time) :
    let time := r.time t
    time.measured.parsingMs = t.frontend.parsing.millis ∧
    time.measured.buildMs = t.frontend.building.millis := ⟨rfl,rfl⟩

theorem MatchReadings.span_ordered (r : MatchReadings) (t : Time) (clock : t.valid = true) :
    (r.span t).origin ≤ (r.span t).read := by
  apply t.ordered clock
  cases r <;> simp [MatchReadings.renderIndex]

theorem match_worker_render_readings (t : Time) (clock : t.valid = true)
    (polls : Nat) (replay : Bool) :
    let reading := MatchReadings.worker polls replay
    let time := reading.time t
    let span := reading.span t
    time.worker.stamps polls = t.read (5 + polls) ∧
    (if replay then time.validationEnd polls else time.worker.stamps polls) ≤ span.origin ∧
    span = ⟨t.read (5 + polls + if replay then 3 else 1),
      t.read (5 + polls + (if replay then 3 else 1) + 1)⟩ ∧ span.origin ≤ span.read := by
  have polls_exact := (matchSamples_valid t clock).2 polls
  refine ⟨polls_exact,?_,?_,(MatchReadings.worker polls replay).span_ordered t clock⟩
  · cases replay
    · change (matchSamples t).stamps polls ≤ t.read (5 + polls + 1)
      rw [polls_exact]
      exact t.ordered clock (by omega)
    · change ((MatchReadings.worker polls true).time t).validationEnd polls ≤ t.read (5 + polls + 3)
      rw [(match_validation_readings t clock polls).2.1]
      exact t.ordered clock (by omega)
  · cases replay <;> rfl


structure MatchObservation where
  readings : MatchReadings
  receipt : Receipt Cut Reply

def workerReadings (actual : ForwardMatch.Worker) : MatchReadings :=
  .worker (actual.live.elapsedReads - 1) (MatchReport.claim actual.live.report.raw.code).isSome

variable {files : PublicPin.Files}

def matchAfter (c : Match42.Certificate files) (cfg : NativeConfig) (input : String)
    (host : MatchHost) (front : Match42.Front) : MatchObservation :=
  let deny := Match42.denied cfg host.limits host.bytes
  let early := fun (reads : MatchReadings) =>
    (⟨reads, (Match42.after c.live (reads.time host.clock) cfg input front).run deny⟩ : MatchObservation)
  match front with
  | .syntaxResult e => early (if e.kind = .unsupported then .parsed else .syntaxFault)
  | .sizeResult _ => early .parsed
  | .ready _ b =>
    let pre := MatchReadings.built.time host.clock
    match c.live.guards.build.remaining cfg pre.measured.buildMs with
    | none => early .built
    | some w =>
      let found := ((Match42.search c.live pre w input b).mapCuts (Cut.search b)).run deny
      match found.output with
      | .error e => ⟨.built, ⟨found.paid, .error e⟩⟩
      | .ok actual =>
        let reads := workerReadings actual
        let plan := (Match42.checkReport c.live (reads.time host.clock) cfg w input b actual).mapCuts
          (Cut.report b actual)
        ⟨reads, ((plan.mapValue (Match42.finish c.live cfg b)).run deny).prepend found.paid⟩

theorem matchAfter_exact (c : Match42.Certificate files) (cfg : NativeConfig) (input : String)
    (host : MatchHost) (front : Match42.Front) :
    let obs := matchAfter c cfg input host front
    obs.receipt = (Match42.after c.live (obs.readings.time host.clock) cfg input front).run
      (Match42.denied cfg host.limits host.bytes) := by
  cases front with
  | syntaxResult e => rfl
  | sizeResult e => rfl
  | ready n b =>
    cases left : c.live.guards.build.remaining cfg (MatchReadings.built.time host.clock).measured.buildMs with
    | none => simp only [matchAfter, left]
    | some w =>
      let deny := Match42.denied cfg host.limits host.bytes
      let pre := MatchReadings.built.time host.clock
      have step :
          let obs := matchAfter c cfg input host (.ready n b)
          obs.receipt = (Match42.after c.live (obs.readings.time host.clock) cfg input (.ready n b)).run deny := by
        simp only [matchAfter, left]
        generalize ran : ((Match42.search c.live pre w input b).mapCuts (Cut.search b)).run deny = found
        rcases found with ⟨paid, error | actual⟩
        · simp only [Match42.after, left, Match42.analyze, Plan.run_mapValue, Plan.run_bind]
          rw [ran]
          rfl
        · have remaining : c.live.guards.build.remaining cfg
                ((workerReadings actual).time host.clock).measured.buildMs = some w := left
          simp only [Match42.after, remaining, Match42.analyze, Plan.run_mapValue, Plan.run_bind]
          have searched : ((Match42.search c.live ((workerReadings actual).time host.clock) w input b).mapCuts
                (Cut.search b)).run deny = ⟨paid, .ok actual⟩ := ran
          rw [searched]
          rfl
      exact step

private theorem result_of_paid {p : Plan C A} {deny : C → Bool} {a : A}
    (paid : (p.run deny).output = .ok a) : p.result = some a := by
  rcases p.run_result deny with ⟨_,_,failed,_⟩ | ⟨finished,_⟩
  · rw [failed] at paid
    contradiction
  · rw [finished] at paid
    cases h : p.result <;> simp [h] at paid ⊢
    exact paid

theorem matchAfter_worker (c : Match42.Certificate files) (cfg : NativeConfig) (input : String)
    (host : MatchHost) (front : Match42.Front) {wire : MatchRelG3Lift.Wire}
    (ok : (matchAfter c cfg input host front).receipt.output = .ok (.worker wire)) :
    ∃ n b w a,
      front = .ready n b ∧
      let reads := (matchAfter c cfg input host front).readings
      reads = workerReadings a.worker ∧
      Guarded.remaining cfg (reads.time host.clock).measured.buildMs = some w ∧
      ForwardMatch.analyze c.live.parser.frame.base (ArenaPlan.reserve b.tree)
        (reads.time host.clock) w b.graph input = some a ∧
      Match42.finish c.live cfg b a = .worker wire := by
  let deny := Match42.denied cfg host.limits host.bytes
  cases front with
  | syntaxResult e =>
    have value := result_of_paid ok
    change (Match42.after c.live _ cfg input (.syntaxResult e)).result = _ at value
    cases Option.some.inj value
  | sizeResult reason =>
    have value := result_of_paid ok
    change (Match42.after c.live _ cfg input (.sizeResult reason)).result = _ at value
    cases Option.some.inj value
  | ready n b =>
    let pre := MatchReadings.built.time host.clock
    have unfolding : (MatchReadings.built.time host.clock).measured.buildMs = pre.measured.buildMs := rfl
    cases left : c.live.guards.build.remaining cfg pre.measured.buildMs with
    | none =>
      have out := (congrArg Receipt.output (matchAfter_exact c cfg input host (.ready n b))).symm.trans ok
      have value := result_of_paid out
      simp only [Match42.after, matchAfter, unfolding, left, Match42.notifyBuild, Plan.result] at value
      cases Option.some.inj value
    | some w =>
      simp only [matchAfter, unfolding, left] at ok ⊢
      generalize found : ((Match42.search c.live pre w input b).mapCuts (Cut.search b)).run deny = worker
      have observed : ((Match42.search c.live pre w input b).mapCuts (Cut.search b)).run deny = worker := found
      rw [observed] at ok
      rcases worker with ⟨paid, fault | actual⟩
      · cases ok
      · have observed : (((Match42.search c.live pre w input b).mapCuts (Cut.search b)).run deny).output =
            .ok actual := congrArg Receipt.output found
        have searched : (Match42.search c.live pre w input b).result = some actual := by
          simpa only [Plan.result_mapCuts] using result_of_paid observed
        let time := (workerReadings actual).time host.clock
        have ready : c.live.guards.build.remaining cfg time.measured.buildMs = some w := left
        have returned :
            (((Match42.checkReport c.live time cfg w input b actual).mapCuts (Cut.report b actual)).mapValue
              (Match42.finish c.live cfg b)).result = some (.worker wire) := result_of_paid ok
        rw [Plan.result_mapValue, Plan.result_mapCuts] at returned
        obtain ⟨a, built, reply⟩ := Option.map_eq_some_iff.mp returned
        have checked : a.worker = actual := by
          change (RunReport.plan c.live.parser.frame.base (ArenaPlan.reserve b.tree) time cfg w b.graph input
            actual).result = some a at built
          have passes := built
          rw [RunReport.result_exact] at passes
          obtain ⟨draft,_,passes⟩ := Option.bind_eq_some_iff.mp passes
          obtain ⟨confirmed,_,passes⟩ := Option.bind_eq_some_iff.mp passes
          exact (congrArg PublicMatchExecution.Analysis.worker (Option.some.inj passes)).symm
        have analyzed : (Match42.analyze c.live time cfg w input b).result = some a := by
          have same : Match42.search c.live time w input b = Match42.search c.live pre w input b := rfl
          simp [Match42.analyze, Plan.result_bind, Plan.result_mapCuts, same, searched, built]
        rw [Match42.analyze_exact] at analyzed
        exact ⟨n,b,w,a,rfl,congrArg workerReadings checked.symm,
          (BuildGuard.Program.remaining_eq ..).symm.trans ready,analyzed,reply⟩

def measureMatch (c : Match42.Certificate files) (cfg : NativeConfig) (text input : String)
    (host : MatchHost) : MatchObservation :=
  let front := (Match42.front c.live (Match42.parserLimits host.limits) host.bytes
    (Match42.policy cfg host.bytes) cfg text).tag Cut.prepare
  match front.output with
  | .error e => ⟨.syntaxFault, ⟨front.paid,.error e⟩⟩
  | .ok f =>
    let next := matchAfter c cfg input host f
    ⟨next.readings, next.receipt.prepend front.paid⟩

theorem measureMatch_exact (c : Match42.Certificate files) (cfg : NativeConfig) (text input : String)
    (host : MatchHost) :
    let obs := measureMatch c cfg text input host
    obs.receipt = Match42.run c.live host.limits host.bytes (obs.readings.time host.clock) cfg text input := by
  unfold measureMatch Match42.run
  generalize (Match42.front c.live (Match42.parserLimits host.limits) host.bytes
    (Match42.policy cfg host.bytes) cfg text).tag Cut.prepare = front
  cases front with
  | mk paid out =>
    cases out with
    | error e => rfl
    | ok f =>
      exact congrArg (Receipt.prepend paid) (matchAfter_exact c cfg input host f)

def timedMatch (c : Match42.Certificate files) (cfg : NativeConfig) (text input : String)
    (host : MatchHost) : Option (Reply × Draft) := do
  guard host.clock.valid
  let obs := measureMatch c cfg text input host
  let reply ← obs.receipt.output.toOption
  let draft ← matchDraft cfg (obs.readings.time host.clock) (obs.readings.span host.clock) reply
  return (reply,draft)

/-- The memory contract covers each allocation in the reference request
sequence, using the execution-selected clock and the actual site and live
payload tested at the cut. -/
def MatchMemory (c : Match42.Certificate files) (cfg : NativeConfig) (text input : String)
    (host : MatchHost) : Prop :=
  let time := (measureMatch c cfg text input host).readings.time host.clock
  ∀ cut ∈ Match42.reference c.live host.bytes time cfg text input,
    Match42.denied cfg host.limits host.bytes cut = false

def MeasuredMatch (c : Match42.Certificate files) (cfg : NativeConfig) (text input : String)
    (host : MatchHost) (time : Public.Time) (reply : Reply) (draft : Draft) : Prop :=
  let obs := measureMatch c cfg text input host
  time = obs.readings.time host.clock ∧
  obs.receipt.output = .ok reply ∧
  matchDraft cfg time (obs.readings.span host.clock) reply = some draft

variable {cfg : NativeConfig} {text input : String} {host : MatchHost}

theorem timedMatch_cases (c : Match42.Certificate files) (scope : Scope.Canonical cfg [text,input])
    (clock : host.clock.valid = true) :
    let obs := measureMatch c cfg text input host
    let time := obs.readings.time host.clock
    (∃ paid cut, obs.receipt = ⟨paid,.error (.denied cut)⟩ ∧
      FirstDenial (Match42.denied cfg host.limits host.bytes)
        (Match42.reference c.live host.bytes time cfg text input) paid cut ∧
      Match42.LiveOwners c.live host.limits host.bytes cfg text paid cut ∧
      Match42.AtCut (Match42.policy cfg host.bytes) text paid cut ∧
      timedMatch c cfg text input host = none) ∨
    (∃ reply draft, timedMatch c cfg text input host = some (reply,draft) ∧
      (Match42.run c.live host.limits host.bytes time cfg text input).output = .ok reply ∧
      Match42.Decision cfg text input time reply ∧ MeasuredMatch c cfg text input host time reply draft) := by
  let obs := measureMatch c cfg text input host
  let time := obs.readings.time host.clock
  change (∃ paid cut, obs.receipt = ⟨paid,.error (.denied cut)⟩ ∧ _) ∨ _
  have ran := measureMatch_exact c cfg text input host
  change obs.receipt = Match42.run c.live host.limits host.bytes time cfg text input at ran
  rcases (Match42.complete c scope (obs.readings.valid host.clock clock input.length)
    host.limits host.bytes).2 with ⟨paid,cut,stop,first,own,atCut⟩ | ⟨reply,done,_,decision⟩
  · have stopped := ran.trans stop
    refine .inl ⟨paid,cut,stopped,first,own,atCut,?_⟩
    have out : obs.receipt.output = .error (.denied cut) := congrArg Receipt.output stopped
    have stoppedRun : (measureMatch c cfg text input host).receipt.output = .error (.denied cut) := out
    simp [timedMatch, guard, clock, stoppedRun, Except.toOption]
  · obtain ⟨draft, rendered⟩ := matchDraft_complete (obs.readings.span host.clock) decision
    have out : obs.receipt.output = .ok reply := congrArg Receipt.output (ran.trans done)
    refine .inr ⟨reply,draft,?_,congrArg Receipt.output done,decision,rfl,out,rendered⟩
    simp [timedMatch, guard, clock, Except.toOption, obs, out, rendered]

theorem timedMatch_complete (c : Match42.Certificate files) (scope : Scope.Canonical cfg [text,input])
    (clock : host.clock.valid = true) (mem : MatchMemory c cfg text input host) :
    ∃ reply draft time, timedMatch c cfg text input host = some (reply,draft) ∧
      (Match42.run c.live host.limits host.bytes time cfg text input).output = .ok reply ∧
      Match42.Decision cfg text input time reply ∧ MeasuredMatch c cfg text input host time reply draft := by
  rcases timedMatch_cases c scope clock with ⟨paid,cut,_,first,_⟩ | ⟨reply,draft,rest⟩
  · obtain ⟨tail,split⟩ := first.1
    have member : cut ∈ Match42.reference c.live host.bytes
        ((measureMatch c cfg text input host).readings.time host.clock) cfg text input := by
      rw [split]
      exact List.mem_append_right _ (by simp)
    have pays := mem cut member
    exact False.elim (Bool.noConfusion (pays.symm.trans first.2.2))
  · exact ⟨reply,draft,_,rest⟩

theorem timedMatch_memory_iff (c : Match42.Certificate files) (scope : Scope.Canonical cfg [text,input])
    (clock : host.clock.valid = true) :
    MatchMemory c cfg text input host ↔ ∃ reply draft,
      timedMatch c cfg text input host = some (reply,draft) := by
  constructor
  · intro mem
    obtain ⟨reply,draft,_,done,_⟩ := timedMatch_complete c scope clock mem
    exact ⟨reply,draft,done⟩
  · rintro ⟨reply,draft,returned⟩
    let obs := measureMatch c cfg text input host
    have clockValid := obs.readings.valid host.clock clock input.length
    rcases (Match42.complete c scope clockValid host.limits host.bytes).2 with
      ⟨paid,cut,stopped,_,_,_⟩ | ⟨_,_,sufficient,_⟩
    · have full := (measureMatch_exact c cfg text input host).trans stopped
      have out := congrArg LiveBuild.Receipt.output full
      have fault : (measureMatch c cfg text input host).receipt.output = .error (.denied cut) := out
      simp [timedMatch, guard, clock, fault, Except.toOption] at returned
    · exact sufficient


end RegexRel.SourceRelation.Checked.Command42
