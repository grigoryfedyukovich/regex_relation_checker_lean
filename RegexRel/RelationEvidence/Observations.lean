module

public import RegexRel.RelationEvidence.Wire
public import RegexRel.SourceRelation.Checked.ClockSites

/-! External clock binding for relation evidence.

Rows record elapsed milliseconds at reached FIFO and iterator guards.
They cannot identify absolute timestamps, submillisecond changes or the
formatting spans. A separate, trusted reading stream can bind all those
facts, including the origin register of each elapsed read. No wall-clock
measurement or authenticity of this external stream follows from replay.
The checker uses only local verification and never emits a search record. -/

@[expose] public section
namespace RegexRel.RelationEvidence.Observations

open RustSearchMachine (Query)
open RustSearchDriver (Report)
open RustSearchExpand (ObservationSupply)
open RegexAbsenceCertificate (Prepared)
open SourceRelation.Checked
open Clock (Event Trace)
open ClockSites (Reading readings)

section Local

variable {q : Query} {i : Input q} {rows : List Row} {report : Report q}

/-- A row without elapsed time imposes no clock condition. -/
def Matches (clock : ObservationSupply) (rows : List Row) : Prop :=
  ∀ row ∈ rows, ∀ ms, row.elapsed = some ms → clock row.index = ms

theorem matches_cons (clock : ObservationSupply) (row : Row) :
    Matches clock (row :: rows) ↔
      (∀ ms, row.elapsed = some ms → clock row.index = ms) ∧ Matches clock rows := by
  simp [Matches]

theorem step_clock (i : Input q) (cursor : Cursor q) (ms : Nat)
    (h : (recordStep i cursor).elapsed = some ms) :
    i.clock (recordStep i cursor).index = ms := by
  cases cursor with
  | head _ s =>
    cases s.store.queue.isEmpty <;> simp_all [recordStep,snapshot]
  | edges _ _ letters s =>
    cases letters <;> simp_all [recordStep,snapshot]

theorem accepted_values {cursor : Cursor q} (ok : verify i rows cursor = some report) :
    Matches i.clock rows := by
  induction rows generalizing cursor with
  | nil => contradiction
  | cons row rest ih =>
    rw [verify] at ok
    split at ok
    · rename_i same
      subst row
      refine (matches_cons ..).mpr ⟨step_clock i cursor,?_⟩
      cases step : next i cursor with
      | none => simp [step] at ok
      | some result =>
        cases result with
        | inl final =>
          simp only [step] at ok
          split at ok
          · rename_i tail
            simp [tail,Matches,terminal,snapshot]
          · contradiction
        | inr later => exact ih (cursor := later) (by simpa [step] using ok)
    · contradiction

/-- The guard is unreachable on an empty FIFO or exhausted iterator, so
changing its putative time cannot affect that local transition. -/
theorem same_transition (i : Input q) (cursor : Cursor q) (clock : ObservationSupply)
    (same : ∀ ms, (recordStep i cursor).elapsed = some ms →
      clock (recordStep i cursor).index = ms) :
    recordStep {i with clock} cursor = recordStep i cursor ∧
      next {i with clock} cursor = next i cursor := by
  cases cursor with
  | head fuel s =>
    cases queue : s.store.queue with
    | nil =>
      simp [recordStep,queue,next,headSpec,RustSearchStorage.queuePop]
    | cons id rest =>
      have eq : clock s.observations = i.clock s.observations :=
        same _ (by simp [recordStep,snapshot,queue])
      simp only [recordStep,snapshot,eq,next,headSpec,and_self]
  | edges fuel parent letters s =>
    cases letters with
    | nil => exact ⟨rfl,rfl⟩
    | cons letter later =>
      have eq : clock s.observations = i.clock s.observations := same _ rfl
      simp only [recordStep,snapshot,eq,next,and_self]

theorem verify_replay {cursor : Cursor q} (ok : verify i rows cursor = some report)
    {clock : ObservationSupply} (reads : Matches clock rows) :
    verify {i with clock} rows cursor = some report := by
  induction rows generalizing cursor with
  | nil => contradiction
  | cons row rest ih =>
    rw [verify] at ok ⊢
    split at ok
    · rename_i same
      subst row
      obtain ⟨head,tail⟩ := (matches_cons ..).mp reads
      obtain ⟨sameRow,sameStep⟩ := same_transition i cursor clock head
      rw [sameRow,sameStep,ite_eq_left rfl]
      cases step : next i cursor with
      | none => simp [step] at ok
      | some result =>
        cases result with
        | inl final =>
          rw [step] at ok
          exact ok
        | inr later => exact ih (cursor := later) (by simpa [step] using ok) tail
    · contradiction

theorem check_matches (ok : check i rows = some report) : Matches i.clock rows := by
  unfold check at ok
  split at ok
  · obtain ⟨_,_,verified⟩ := Option.bind_eq_some_iff.mp ok
    exact accepted_values verified
  · contradiction

/-- A second local replay succeeds exactly when every recorded read agrees.
The replay must return the original report, including the complete state. -/
theorem check_again (ok : check i rows = some report) (clock : ObservationSupply)
    (other : Report q) :
    check {i with clock} rows = some other ↔ Matches clock rows ∧ other = report := by
  have back : Matches clock rows → check {i with clock} rows = some report := by
    intro reads
    unfold check at ok ⊢
    split at ok
    · rename_i pos
      obtain ⟨cursor,start,verified⟩ := Option.bind_eq_some_iff.mp ok
      have same : first {i with clock} = some cursor := start
      rw [ite_eq_left pos,same]
      exact verify_replay verified reads
    · contradiction
  constructor
  · intro accepted
    have reads : Matches clock rows := check_matches accepted
    exact ⟨reads,Option.some.inj (accepted.symm.trans (back reads))⟩
  · rintro ⟨reads,rfl⟩
    exact back reads

theorem changed_read (ok : check i rows = some report) (clock : ObservationSupply)
    (row : Row) (used : row ∈ rows) (polled : row.elapsed ≠ none)
    (changed : clock row.index ≠ i.clock row.index) :
    check {i with clock} rows = none := by
  cases h : check {i with clock} rows with
  | none => rfl
  | some result =>
    obtain ⟨ms,time⟩ := Option.ne_none_iff_exists'.mp polled
    have other := (check_again ok clock result).mp h
    exact (changed ((other.1 row used ms time).trans (check_matches ok row used ms time).symm)).elim

theorem bound_again {ctx : Context} {record : Schema.Envelope (List Row)}
    (ok : checkBound ctx i record = some report) (clock : ObservationSupply) (other : Report q) :
    checkBound ctx {i with clock} record = some other ↔
      Matches clock record.payload ∧ other = report := by
  obtain ⟨bound,checked⟩ := bound_exact.mp ok
  rw [bound_exact,check_again checked]
  exact and_iff_right bound

end Local

abbrev Record := Schema.Envelope (List Row)

variable {ctx : Context} {b : Prepared} {cap deadline : Nat} {events : List Event}
  {record : Record} {result : Clock.Result b.query} {raw : List Reading}

/-- A single record must account for every event, including rendering. -/
def replay (ctx : Context) (b : Prepared) (cap deadline : Nat)
    (events : List Event) (record : Record) : Option (Clock.Result b.query) := do
  let run ← checkTimed ctx b cap deadline events record
  if run.remaining = [] then some run else none

/-- Bind a candidate transcript to *independent* raw observations before
erasing their origin fields. Equality includes order, lengths and ticks. -/
def pinned (ctx : Context) (b : Prepared) (cap deadline : Nat)
    (raw : List Reading) (events : List Event) (record : Record) : Option (Clock.Result b.query) := do
  let run ← replay ctx b cap deadline events record
  if raw = readings run.trace then some run else none

theorem replay_exact :
    replay ctx b cap deadline events record = some result ↔
    checkTimed ctx b cap deadline events record = some result ∧ result.remaining = [] := by
  constructor
  · intro ok
    obtain ⟨run,done,last⟩ := Option.bind_eq_some_iff.mp ok
    split at last
    · cases last; exact ⟨done,by assumption⟩
    · contradiction
  · rintro ⟨done,last⟩
    simp [replay,done,last]

theorem pinned_exact :
    pinned ctx b cap deadline raw events record = some result ↔
    replay ctx b cap deadline events record = some result ∧ raw = readings result.trace := by
  constructor
  · intro ok
    obtain ⟨run,done,last⟩ := Option.bind_eq_some_iff.mp ok
    split at last
    · cases last; exact ⟨done,by assumption⟩
    · contradiction
  · rintro ⟨done,last⟩
    simp [pinned,done,last]

theorem replay_iff :
    replay ctx b cap deadline events record = some result ↔
      events = result.trace.events ∧ result.remaining = [] ∧ result.trace.valid = true ∧
      result.worker.after.observations = result.trace.polls.length ∧
      Clock.Stop.hasWitness result.worker.reason = result.trace.terminal.witness.isSome ∧
      record.payload.filterMap Observed.pollOf = Observed.pollsOf result.trace ∧
      checkBound ctx (inputFor b cap deadline result.trace.clock) record = some result.worker := by
  rw [replay_exact,timed_exact]
  constructor
  · rintro ⟨⟨ran,tags⟩,last⟩
    obtain ⟨consumed,verified,count,branch,valid⟩ := Clock.run_exact ran
    exact ⟨by simpa [last] using consumed,last,valid,count,branch,tags,verified⟩
  · rintro ⟨rfl,last,valid,count,branch,tags,verified⟩
    refine ⟨⟨?_,tags⟩,last⟩
    have run := Clock.phase_trace_agrees result.trace result.remaining
      (fun clock => checkBound ctx (inputFor b cap deadline clock) record)
      result.worker verified count branch valid
    rwa [show result.trace.events ++ result.remaining = result.trace.events by simp [last]] at run

theorem agrees_with_sites {lib cli : String} {p : ClockSites.Program}
    (decoded : ClockSites.decode lib cli = some p) (json : Bool) :
    pinned ctx b cap deadline raw events record = some result ↔
      replay ctx b cap deadline events record = some result ∧
      ClockSites.checkReadings p ctx.request json raw = some result.trace := by
  rw [pinned_exact,ClockSites.check_iff decoded]
  exact ⟨fun h => ⟨h.1,(replay_iff.mp h.1).2.2.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

theorem pinned_erasure (ok : pinned ctx b cap deadline raw events record = some result) :
    raw.map Reading.event = events := by
  obtain ⟨ran,rfl⟩ := pinned_exact.mp ok
  rw [ClockSites.erase,(replay_iff.mp ran).1]

theorem changed_events (ok : pinned ctx b cap deadline raw events record = some result)
    {altered : List Event} (bad : altered ≠ events) :
    pinned ctx b cap deadline raw altered record = none := by
  cases h : pinned ctx b cap deadline raw altered record with
  | none => rfl
  | some other => exact (bad ((pinned_erasure h).symm.trans (pinned_erasure ok))).elim

theorem changed_raw (ok : pinned ctx b cap deadline raw events record = some result)
    {altered : List Reading} (bad : altered ≠ raw) :
    pinned ctx b cap deadline altered events record = none := by
  obtain ⟨ran,rfl⟩ := pinned_exact.mp ok
  simp [pinned,ran,bad]


theorem no_suffix (ok : replay ctx b cap deadline events record = some result)
    {tail : List Event} (extra : tail ≠ []) :
    replay ctx b cap deadline (events ++ tail) record = none := by
  cases h : replay ctx b cap deadline (events ++ tail) record with
  | none => rfl
  | some other =>
    have both := (replay_iff.mp h).1
    rw [(replay_iff.mp ok).1] at both
    have eq := congrArg ClockSites.splitEvents both
    have endOf := ClockSites.split_events other.trace []
    rw [List.append_nil] at endOf
    rw [ClockSites.split_events,endOf] at eq
    exact (extra (Prod.mk.inj (Option.some.inj eq)).2).elim

theorem poll_at (t : Trace) (k : Nat) :
    (Observed.pollsOf t)[k]? =
      t.polls[k]?.map (fun p => (p.site,Clock.millis t.frontend.searchOrigin p.ticks)) := by
  simp [Observed.pollsOf]

theorem clock_at (t : Trace) (k : Nat) :
    t.clock k = ((Observed.pollsOf t)[k]?.map Prod.snd).getD 0 := by
  rw [poll_at]
  unfold Clock.Trace.clock Clock.supply
  cases t.polls[k]? <;> rfl

theorem supply_eq {t u : Trace} (same : Observed.pollsOf t = Observed.pollsOf u) :
    t.clock = u.clock := by
  funext k
  rw [clock_at,clock_at,same]

/-- Raw times are quotiented by the actual poll sites and millisecond
subtractions. The event grammar and monotonicity checks remain mandatory. -/
def Compatible (first second : Trace) : Prop :=
  second.valid = true ∧ first.terminal.witness.isSome = second.terminal.witness.isSome ∧
    Observed.pollsOf first = Observed.pollsOf second

theorem replay_again (ok : replay ctx b cap deadline events record = some result)
    (candidate : List Event) (other : Clock.Result b.query) :
    replay ctx b cap deadline candidate record = some other ↔
      candidate = other.trace.events ∧ other.remaining = [] ∧
      Compatible result.trace other.trace ∧ other.worker = result.worker := by
  obtain ⟨_,_,_,count,branch,tags,checked⟩ := replay_iff.mp ok
  rw [replay_iff]
  constructor
  · rintro ⟨same,last,valid,_,witness,labels,otherChecked⟩
    have eq := tags.symm.trans labels
    rw [← supply_eq eq] at otherChecked
    have report := Option.some.inj (otherChecked.symm.trans checked)
    rw [report,branch] at witness
    exact ⟨same,last,⟨valid,witness,eq⟩,report⟩
  · rintro ⟨same,last,⟨valid,witness,eq⟩,report⟩
    have length := congrArg List.length eq
    simp only [Observed.pollsOf,List.length_map] at length
    rw [report,← supply_eq eq]
    exact ⟨same,last,valid,count.trans length,branch.trans witness,tags.trans eq,checked⟩

theorem replay_trace (ok : replay ctx b cap deadline events record = some result) (candidate : Trace) :
    replay ctx b cap deadline candidate.events record =
      some ⟨result.worker,candidate,[]⟩ ↔ Compatible result.trace candidate := by
  rw [replay_again ok]
  simp

theorem rejected_trace (ok : replay ctx b cap deadline events record = some result) (candidate : Trace) :
    replay ctx b cap deadline candidate.events record = none ↔ ¬Compatible result.trace candidate := by
  constructor
  · intro rejected same
    rw [(replay_trace ok candidate).mpr same] at rejected
    contradiction
  · intro changed
    cases h : replay ctx b cap deadline candidate.events record with
    | none => rfl
    | some other =>
      obtain ⟨eq,_,same,_⟩ := (replay_again ok _ _).mp h
      exact (changed ((ClockSites.events_injective eq).symm ▸ same)).elim

theorem rejected_guard (ok : replay ctx b cap deadline events record = some result)
    (candidate : Trace) (k : Nat)
    (changed : (Observed.pollsOf result.trace)[k]? ≠ (Observed.pollsOf candidate)[k]?) :
    replay ctx b cap deadline candidate.events record = none := by
  apply (rejected_trace ok candidate).mpr
  intro same
  exact changed (by rw [same.2.2])

theorem rejected_tick_or_site (ok : replay ctx b cap deadline events record = some result)
    (candidate : Trace) (k : Nat) (a b' : Clock.Poll)
    (prior : result.trace.polls[k]? = some a) (later : candidate.polls[k]? = some b')
    (changed : a.site ≠ b'.site ∨
      Clock.millis result.trace.frontend.searchOrigin a.ticks ≠
        Clock.millis candidate.frontend.searchOrigin b'.ticks) :
    replay ctx b cap deadline candidate.events record = none := by
  apply rejected_guard ok candidate k
  rw [poll_at,poll_at,prior,later]
  intro eq
  obtain ⟨site,elapsed⟩ := Prod.mk.inj (Option.some.inj eq)
  exact changed.elim (· site) (· elapsed)

theorem missing_poll (ok : replay ctx b cap deadline events record = some result)
    (candidate : Trace) (changed : result.trace.polls.length ≠ candidate.polls.length) :
    replay ctx b cap deadline candidate.events record = none := by
  apply (rejected_trace ok candidate).mpr
  intro same
  exact changed (by simpa [Observed.pollsOf] using congrArg List.length same.2.2)

/-- Replacing the supplied readings *and* the claimed events together
is detectable precisely up to compatibility, when the origin fields
are correctly back-referenced. -/
theorem pinned_again (ok : pinned ctx b cap deadline raw events record = some result)
    (observed : List Reading) (candidate : List Event) (other : Clock.Result b.query) :
    pinned ctx b cap deadline observed candidate record = some other ↔
      candidate = other.trace.events ∧ other.remaining = [] ∧
      Compatible result.trace other.trace ∧ other.worker = result.worker ∧
      observed = readings other.trace := by
  rw [pinned_exact,replay_again (pinned_exact.mp ok).1]
  simp only [and_assoc]

theorem supplied_wire (ok : pinned ctx b cap deadline raw events record = some result)
    (measured : ctx.byteSize = Wire.measured) (file : ByteArray) (other : Report b.query) :
    Wire.readFile ctx (inputFor b cap deadline result.trace.clock) file = some other ↔
      file.data.toList = Wire.encode record.header record.payload ∧ other = result.worker := by
  have bound := (timed_sound (replay_exact.mp (pinned_exact.mp ok).1).1).2.2.2
  obtain ⟨⟨same,_,size,fit,count,budget,_⟩,checked⟩ := bound_exact.mp bound
  have rows : record.payload.length ≤ ctx.limits.records := by rw [count] at budget; exact budget
  have bytes : Wire.measured (expected ctx (inputFor b cap deadline result.trace.clock)).header
      record.payload ≤ ctx.limits.bytes := by
    rw [size] at fit
    simpa only [expected,measured] using fit
  rw [same,Wire.file_exact]
  constructor
  · rintro ⟨_,otherRows,_,encoded,accepted⟩
    have unique := Option.some.inj ((check_sound accepted).2.2.symm.trans
      (check_sound checked).2.2)
    subst otherRows
    exact ⟨encoded,Option.some.inj (accepted.symm.trans checked)⟩
  · rintro ⟨encoded,rfl⟩
    have len := congrArg List.length encoded
    rw [Array.length_toList] at len
    exact ⟨Nat.le_trans (Nat.le_of_eq len) bytes,record.payload,rows,encoded,checked⟩

def process (ctx : Context) (b : Prepared) (cap deadline : Nat)
    (opts : SourceRelation.Publication.Options) (result : Clock.Result b.query) : MatchCLI.Process :=
  let phases := {opts with phases := result.trace.phases,rendering := result.trace.rendering}
  let reply := RustNfaBackend.project b.profile result.worker
  ⟨SourceRelation.Publication.code phases reply,
    SourceRelation.Publication.frame ctx.policy cap deadline phases ctx.request b reply,ByteArray.empty⟩

theorem publishes (ok : replay ctx b cap deadline events record = some result)
    (opts : SourceRelation.Publication.Options) :
    checkDelivery ctx opts b cap deadline events record = some (process ctx b cap deadline opts result) := by
  rw [checkDelivery,(replay_exact.mp ok).1]
  rfl

theorem publication_agreement (ok : replay ctx b cap deadline events record = some result)
    {candidate : List Event} {other : Clock.Result b.query}
    (again : replay ctx b cap deadline candidate record = some other)
    (phases : other.trace.phases = result.trace.phases)
    (rendering : other.trace.rendering = result.trace.rendering)
    (opts : SourceRelation.Publication.Options) :
    checkDelivery ctx opts b cap deadline candidate record =
      checkDelivery ctx opts b cap deadline events record := by
  have workers := ((replay_again ok _ _).mp again).2.2.2
  rw [publishes ok,publishes again]
  simp only [process,workers,phases,rendering]


/-! Express the earliest missed deadline in the *raw* absolute nanoseconds,
including equality, without using the backend end or rendering time as a
substitute for the final poll. -/

def cutoff (t : Trace) (deadline : Nat) := t.frontend.searchOrigin + deadline * 1000000

theorem timely_iff (t : Trace) (valid : t.valid = true) {k : Nat} {p : Clock.Poll}
    (observed : t.polls[k]? = some p) (deadline : Nat) :
    t.clock k < deadline ↔ p.ticks < cutoff t deadline := by
  have origin := (ClockSites.poll_range t valid observed).1
  rw [Clock.poll_observation _ _ _ observed,Clock.millis,Nat.div_lt_iff_lt_mul (by decide)]
  unfold cutoff
  omega

theorem raw_timeout (ok : replay ctx b cap deadline events record = some result)
    (late : Stop.timedOut result.worker.reason = true) :
    (∀ k p, result.trace.polls[k]? = some p →
      k + 1 < result.trace.polls.length → p.ticks < cutoff result.trace deadline) ∧
    ∃ p, result.trace.polls[result.trace.polls.length - 1]? = some p ∧
      cutoff result.trace deadline ≤ p.ticks ∧ p.ticks ≤ result.trace.terminal.backendRead ∧
      (RustNfaBackend.project b.profile result.worker).verdict = none := by
  obtain ⟨_,_,valid,count,_,_,accepted⟩ := replay_iff.mp ok
  obtain ⟨positive,early,final,unknown,_⟩ := first_deadline (bound_exact.mp accepted).2 late
  rw [count] at positive early final
  constructor
  · intro k p used earlier
    exact (timely_iff result.trace valid used deadline).mp (early k (by omega))
  · have last : result.trace.polls.length - 1 < result.trace.polls.length := by omega
    have atLast := List.getElem?_eq_getElem last
    refine ⟨_,atLast,?_,(ClockSites.poll_range _ valid atLast).2.1,unknown⟩
    exact Nat.le_of_not_gt (fun lt => Nat.not_lt_of_ge final
      ((timely_iff _ valid atLast deadline).mpr lt))

theorem raw_timely (ok : replay ctx b cap deadline events record = some result)
    (notLate : Stop.timedOut result.worker.reason = false) :
    ∀ (k : Nat) (p : Clock.Poll), result.trace.polls[k]? = some p → p.ticks < cutoff result.trace deadline := by
  obtain ⟨_,_,valid,count,_,_,accepted⟩ := replay_iff.mp ok
  have timely := (observations (bound_exact.mp accepted).2).2.1
  rw [count,notLate] at timely
  intro k p used
  obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp used
  exact (timely_iff _ valid used deadline).mp (timely k (Nat.zero_le _) (by simpa using h))

theorem timeout_iff (ok : replay ctx b cap deadline events record = some result) :
    Stop.timedOut result.worker.reason = true ↔
      ∃ (k : Nat) (p : Clock.Poll), result.trace.polls[k]? = some p ∧ cutoff result.trace deadline ≤ p.ticks := by
  constructor
  · intro late
    obtain ⟨p,used,delayed,_⟩ := (raw_timeout ok late).2
    exact ⟨_,p,used,delayed⟩
  · rintro ⟨k,p,used,delayed⟩
    cases h : Stop.timedOut result.worker.reason with
    | true => rfl
    | false => exact (Nat.not_lt_of_ge delayed (raw_timely ok h k p used)).elim

/-! Translation of the absolute epoch preserves every relative measurement
and guard. This supplies a constructive family of distinct transcripts
accepted against the same record, even with identical publication. -/

def shiftSpan (n : Nat) (s : Clock.Span) : Clock.Span := ⟨s.origin+n,s.read+n⟩

def shiftWitness (n : Nat) (w : Clock.WitnessSpans) : Clock.WitnessSpans :=
  ⟨shiftSpan n w.extract,shiftSpan n w.validate⟩

def shiftEvent (n : Nat) (e : Event) : Event := ⟨e.site,e.ticks+n⟩

def shift (n : Nat) (t : Trace) : Trace :=
  ⟨⟨shiftSpan n t.frontend.parsing,shiftSpan n t.frontend.building,t.frontend.searchOrigin+n⟩,
    t.polls.map fun p => ⟨p.site,p.ticks+n⟩,
    ⟨t.terminal.backendRead+n,t.terminal.witness.map (shiftWitness n),shiftSpan n t.terminal.render⟩⟩

theorem shift_events (n : Nat) (t : Trace) :
    (shift n t).events = t.events.map (shiftEvent n) := by
  cases w : t.terminal.witness <;>
    simp [shift,Clock.Trace.events,Clock.Prefix.events,Clock.Terminal.events,
      Clock.witnessEvents,w,shiftWitness,shiftSpan,List.map_map,Function.comp_def,shiftEvent,Clock.Poll.event]

theorem shift_polls (n : Nat) (t : Trace) :
    Observed.pollsOf (shift n t) = Observed.pollsOf t := by
  have diff (a b : Nat) : a+n-(b+n) = a-b := by omega
  simp [Observed.pollsOf,shift,List.map_map,Function.comp_def,Clock.millis,diff]

theorem shift_phases (n : Nat) (t : Trace) :
    (shift n t).phases = t.phases ∧ (shift n t).rendering = t.rendering := by
  have diff (a b : Nat) : a+n-(b+n) = a-b := by omega
  cases w : t.terminal.witness <;>
    simp [shift,Clock.Trace.phases,Clock.Trace.rendering,Clock.Span.millis,Clock.millis,
      w,shiftSpan,shiftWitness,diff]

theorem shift_valid (n : Nat) (t : Trace) : (shift n t).valid = t.valid := by
  apply Bool.eq_iff_iff.mpr
  obtain ⟨phases,rendering⟩ := shift_phases n t
  simp [Clock.Trace.valid,Clock.Trace.total,phases,rendering,shift_events,List.map_map,
    Function.comp_def,shiftEvent,List.pairwise_map]
  intro _
  exact ⟨fun h => decide_eq_true h,of_decide_eq_true⟩

theorem shifted_replay (ok : replay ctx b cap deadline events record = some result)
    (n : Nat) :
    replay ctx b cap deadline (events.map (shiftEvent n)) record =
      some ⟨result.worker,shift n result.trace,[]⟩ := by
  obtain ⟨rfl,_,valid,_⟩ := replay_iff.mp ok
  rw [← shift_events,replay_trace ok]
  exact ⟨(shift_valid n result.trace).trans valid,by simp [shift],(shift_polls n result.trace).symm⟩

theorem shifted_publication (ok : replay ctx b cap deadline events record = some result)
    (n : Nat) (opts : SourceRelation.Publication.Options) :
    checkDelivery ctx opts b cap deadline (events.map (shiftEvent n)) record =
      checkDelivery ctx opts b cap deadline events record :=
  publication_agreement ok (shifted_replay ok n)
    (shift_phases n result.trace).1 (shift_phases n result.trace).2 opts

theorem shifted_pinned (ok : pinned ctx b cap deadline raw events record = some result)
    (n : Nat) (positive : 0 < n) :
    pinned ctx b cap deadline raw (events.map (shiftEvent n)) record = none ∧
    pinned ctx b cap deadline (readings (shift n result.trace)) (events.map (shiftEvent n)) record =
      some ⟨result.worker,shift n result.trace,[]⟩ := by
  have accepted := (pinned_exact.mp ok).1
  refine ⟨changed_events ok ?_,pinned_exact.mpr ⟨shifted_replay accepted n,rfl⟩⟩
  rw [(replay_iff.mp accepted).1,← shift_events]
  intro same
  have origin := congrArg (fun t => t.frontend.searchOrigin) (ClockSites.events_injective same)
  simp only [shift] at origin
  omega


/-! The evidence producer is used only on the specification side of this
equivalence. The verifier accepts exactly its matching envelope under the
externally fixed transcript, including first stops and inconclusive runs. -/

theorem pinned_iff_emitted {mir : String} {image : Image}
    (admitted : decode mir = some image) :
    let i := inputFor b cap deadline result.trace.clock
    pinned ctx b cap deadline raw events record = some result ↔
      raw = readings result.trace ∧ events = result.trace.events ∧ result.remaining = [] ∧
      result.trace.valid = true ∧ result.worker.after.observations = result.trace.polls.length ∧
      Clock.Stop.hasWitness result.worker.reason = result.trace.terminal.witness.isSome ∧
      record.payload.filterMap Observed.pollOf = Observed.pollsOf result.trace ∧
      Schema.Bound (expected ctx i) record ∧ 0 < cap ∧
      execute image b.profile cap deadline result.trace.clock = some result.worker ∧
      emit i = some record.payload := by
  dsimp only
  rw [pinned_exact,replay_iff,bound_exact]
  constructor
  · rintro ⟨⟨eventsEq,last,valid,count,branch,tags,bound,localRun⟩,rawEq⟩
    obtain ⟨positive,_,emitted⟩ := check_sound localRun
    exact ⟨rawEq,eventsEq,last,valid,count,branch,tags,bound,positive,
      worker_agreement admitted localRun,emitted⟩
  · rintro ⟨rawEq,eventsEq,last,valid,count,branch,tags,bound,positive,ran,emitted⟩
    obtain ⟨rows,generated,checked⟩ :=
      worker_emits (i := inputFor b cap deadline result.trace.clock) admitted positive ran
    have same : rows = record.payload := Option.some.inj (generated.symm.trans emitted)
    exact ⟨⟨eventsEq,last,valid,count,branch,tags,bound,same ▸ checked⟩,rawEq⟩

theorem canonical_envelope {trusted : Schema.Trusted (List Row)}
    (bound : Schema.Bound trusted record) :
    record = Schema.wrap trusted record.payload := by
  obtain ⟨header,payload,bytes,count,tail⟩ := record
  obtain ⟨same,_,size,_,length,_,empty⟩ := bound
  have emptyBytes : tail = ByteArray.empty := ByteArray.size_eq_zero_iff.mp empty
  change header = trusted.header at same
  change bytes = trusted.byteSize trusted.header payload at size
  change count = trusted.recordCount payload at length
  subst header bytes count tail
  rfl

theorem unique_record (ok : pinned ctx b cap deadline raw events record = some result)
    {candidate : List Event} {otherRecord : Record} {other : Clock.Result b.query}
    (second : pinned ctx b cap deadline raw candidate otherRecord = some other) :
    events = candidate ∧ record = otherRecord ∧ result = other := by
  have eventEq := (pinned_erasure ok).symm.trans (pinned_erasure second)
  obtain ⟨original,_,_,_,_,_,one⟩ := replay_iff.mp (pinned_exact.mp ok).1
  obtain ⟨changed,_,_,_,_,_,two⟩ := replay_iff.mp (pinned_exact.mp second).1
  have traceEq := ClockSites.events_injective (original.symm.trans (eventEq.trans changed))
  rw [← traceEq] at two
  obtain ⟨a,checked⟩ := bound_exact.mp one
  obtain ⟨b',also⟩ := bound_exact.mp two
  have payload := Option.some.inj ((check_sound checked).2.2.symm.trans (check_sound also).2.2)
  have recordEq := (canonical_envelope a).trans
    ((congrArg (Schema.wrap _) payload).trans (canonical_envelope b').symm)
  subst candidate otherRecord
  exact ⟨rfl,rfl,Option.some.inj (ok.symm.trans second)⟩

theorem changed_record (ok : pinned ctx b cap deadline raw events record = some result)
    {other : Record} (changed : other ≠ record) (candidate : List Event) :
    pinned ctx b cap deadline raw candidate other = none := by
  cases h : pinned ctx b cap deadline raw candidate other with
  | none => rfl
  | some => exact (changed (unique_record ok h).2.1.symm).elim

/-- Single-input clock interface. The checker itself projects the candidate
events and independently checks the back-references in the original readings. -/
def read (ctx : Context) (b : Prepared) (cap deadline : Nat)
    (raw : List Reading) (record : Record) : Option (Clock.Result b.query) :=
  pinned ctx b cap deadline raw (raw.map Reading.event) record

theorem read_iff :
    read ctx b cap deadline raw record = some result ↔
      ∃ events, pinned ctx b cap deadline raw events record = some result := by
  constructor
  · intro ok; exact ⟨_,ok⟩
  · rintro ⟨events,ok⟩
    rw [read,pinned_erasure ok]
    exact ok

def publish (ctx : Context) (b : Prepared) (cap deadline : Nat)
    (raw : List Reading) (record : Record) (opts : SourceRelation.Publication.Options) :
    Option MatchCLI.Process :=
  (read ctx b cap deadline raw record).map (process ctx b cap deadline opts)

theorem publish_exact (ok : read ctx b cap deadline raw record = some result)
    (opts : SourceRelation.Publication.Options) :
    publish ctx b cap deadline raw record opts =
      checkDelivery ctx opts b cap deadline (raw.map Reading.event) record := by
  have checked := (pinned_exact.mp ok).1
  rw [publish,ok,publishes checked]
  rfl

theorem publish_iff (opts : SourceRelation.Publication.Options) (out : MatchCLI.Process) :
    publish ctx b cap deadline raw record opts = some out ↔
      ∃ checked, read ctx b cap deadline raw record = some checked ∧
        checkDelivery ctx opts b cap deadline (raw.map Reading.event) record = some out := by
  cases h : read ctx b cap deadline raw record with
  | none => simp [publish,h]
  | some checked => simp [publish_exact h]

/-- Parsing and building each occupy an origin and elapsed read. The
fifth field is the origin used by every subsequent deadline comparison. -/
theorem search_origin (ok : read ctx b cap deadline raw record = some result) :
    raw[4]? = some ⟨.searchStart,result.trace.frontend.searchOrigin,none⟩ := by
  rw [(pinned_exact.mp ok).2]
  rfl

theorem poll_reading (ok : read ctx b cap deadline raw record = some result)
    {k : Nat} {p : Clock.Poll} (atPoll : result.trace.polls[k]? = some p) :
    raw[k + 5]? = some ⟨.poll p.site,p.ticks,some result.trace.frontend.searchOrigin⟩ ∧
    (record.payload.filterMap Observed.pollOf)[k]? =
      some (p.site,Clock.millis result.trace.frontend.searchOrigin p.ticks) := by
  obtain ⟨ran,source⟩ := pinned_exact.mp ok
  obtain ⟨_,_,_,_,_,tags,_⟩ := replay_iff.mp ran
  constructor
  · obtain ⟨inside,_⟩ := List.getElem?_eq_some_iff.mp atPoll
    rw [source,readings,List.getElem?_map,Clock.Trace.events,List.append_assoc]
    rw [List.getElem?_append_right (by simp [Clock.Prefix.events])]
    simp only [Clock.Prefix.events,List.length_cons,List.length_nil,Nat.reduceAdd,Nat.add_sub_cancel]
    rw [List.getElem?_append_left (by simpa using inside),List.getElem?_map,atPoll]
    cases p with
    | mk site ticks => cases site <;> rfl
  · rw [tags,poll_at,atPoll]
    rfl

/-- The final expired poll can be located in the original stream and in
the independent record. All prior reached polls were strictly timely. -/
theorem deadline_reading (ok : read ctx b cap deadline raw record = some result)
    (late : Stop.timedOut result.worker.reason = true) :
    ∃ k site ticks, k + 1 = result.worker.after.observations ∧
      raw[k + 5]? = some ⟨.poll site,ticks,some result.trace.frontend.searchOrigin⟩ ∧
      (record.payload.filterMap Observed.pollOf)[k]? =
        some (site,Clock.millis result.trace.frontend.searchOrigin ticks) ∧
      cutoff result.trace deadline ≤ ticks ∧
      (∀ j, j < k → ∃ earlier time,
        raw[j + 5]? = some ⟨.poll earlier,time,some result.trace.frontend.searchOrigin⟩ ∧
        time < cutoff result.trace deadline) := by
  have ran := (pinned_exact.mp ok).1
  obtain ⟨_,_,_,count,_⟩ := replay_iff.mp ran
  obtain ⟨timely,p,used,expired,_⟩ := raw_timeout ran late
  obtain ⟨inBounds,_⟩ := List.getElem?_eq_some_iff.mp used
  obtain ⟨whereRaw,whereRows⟩ := poll_reading ok used
  refine ⟨result.trace.polls.length - 1,p.site,p.ticks,by omega,whereRaw,whereRows,expired,?_⟩
  intro j prior
  have inside : j < result.trace.polls.length := by omega
  have earlier := List.getElem?_eq_getElem inside
  exact ⟨_,_,(poll_reading ok earlier).1,timely _ _ earlier (by omega)⟩

end RegexRel.RelationEvidence.Observations
