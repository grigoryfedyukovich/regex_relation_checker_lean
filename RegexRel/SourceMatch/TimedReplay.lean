module

public import RegexRel.SourceMatch.Timed
public import RegexRel.SourceMatch.Clock

/-!
# Invariance under a change of unused clock samples

This is a direct simulation of the byte loop. It preserves the physical
table and every branch tag as well as the status and duration. It applies
even to arbitrary deterministic collection and method implementations.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Timed

open MatchRelA4Matches (Methods)
open MatchRelC3Seen (Calls Laws LiveRunning)
open MatchRelC3Timed (Invocation Fault)
open MatchSource (nanos asNanos Samples)
open RustNfaMatch (Key Report)

variable {T : Type} {seen : Calls T} {m : Methods} {x : Invocation}

def Preserves (old new : Samples) (reads : Nat) :=
  ∀ i < reads, nanos old i = nanos new i

def Replay (x : Invocation) (old : Except Fault (Output T)) (i : Nat)
    (new : Samples → Except Fault (Output T)) : Prop :=
  ∀ out, old = .ok out → i < out.live.elapsedReads ∧
    ∀ t, Preserves x.samples t out.live.elapsedReads → new t = .ok out

theorem Replay.prepend {old : Except Fault (Output T)} {i : Nat}
    {new : Samples → Except Fault (Output T)} (h : Replay x old i new) (a : Action) :
    Replay x (old.map (Output.prepend a)) i (fun t => (new t).map (Output.prepend a)) := by
  intro out ok
  cases ran : old with
  | error e => simp [ran, Except.map] at ok
  | ok more =>
    simp only [ran, Except.map, Except.ok.injEq] at ok
    subst out
    obtain ⟨lt, replay⟩ := h more ran
    refine ⟨lt, fun t same => ?_⟩
    dsimp only
    rw [replay t same]
    rfl

theorem eof_replay (seen : Calls T) (m : Methods) (x : Invocation) (offset : Nat)
    (s : LiveRunning T) :
    Replay x (eof seen m x offset s) s.reads (fun t => eof seen m {x with samples := t} offset s) := by
  intro out ok
  cases ans : m.accept x.graph s.subset with
  | none => simp [eof, ans] at ok
  | some b =>
    simp only [eof, ans, Except.ok.injEq] at ok
    subst out
    refine ⟨Nat.lt_succ_self _, fun t same => ?_⟩
    simp only [eof, ans, ← same s.reads (Nat.lt_succ_self _)]

theorem abort_replay (seen : Calls T) (x : Invocation) (offset : Nat)
    (s : LiveRunning T) (ch : Scalar) (p : Nat) (refused : Option Key) :
    Replay x (.ok (abortLoop seen x offset s ch p refused)) s.reads
      (fun t => .ok (abortLoop seen {x with samples := t} offset s ch p refused)) := by
  rintro out ok
  obtain rfl := Except.ok.inj ok
  refine ⟨Nat.lt_succ_self _, fun t same => ?_⟩
  simp only [abortLoop, ← same s.reads (Nat.lt_succ_self _)]

theorem admit_replay (seen : Calls T) (x : Invocation) (offset : Nat)
    (s : LiveRunning T) (ch : Scalar) (p : Nat) (next : Key)
    (k : LiveRunning T → Except Fault (Output T))
    (new : Samples → LiveRunning T → Except Fault (Output T))
    (replay : ∀ u, Replay x (k u) u.reads (fun t => new t u)) :
    Replay x (retainKey seen x offset s ch p next k) s.reads
      (fun t => retainKey seen {x with samples := t} offset s ch p next (new t)) := by
  by_cases hit : seen.contains s.seen next = true
  · simp only [retainKey, hit, ite_true]
    exact (replay _).prepend _
  · by_cases full : seen.len s.seen ≥ x.cap
    · simp only [retainKey, ite_eq_right hit, ite_eq_left full]
      exact abort_replay seen x _ _ _ _ _
    · simp only [retainKey, ite_eq_right hit, ite_eq_right full]
      exact (replay _).prepend _

theorem attempt_replay (seen : Calls T) (m : Methods) (x : Invocation) (offset : Nat)
    (s : LiveRunning T) (ch : Scalar) (k : LiveRunning T → Except Fault (Output T))
    (new : Samples → LiveRunning T → Except Fault (Output T))
    (replay : ∀ u, Replay x (k u) u.reads (fun t => new t u)) :
    Replay x (attempt seen m x offset s ch k) s.reads
      (fun t => attempt seen m {x with samples := t} offset s ch (new t)) := by
  intro out ran
  let sample := nanos x.samples s.reads
  let polled := {s with reads := s.reads+1}
  by_cases late : nanos x.samples s.reads ≥ asNanos x.deadlineMs
  · rw [late_before_add seen m x _ _ _ _ late] at ran
    obtain ⟨lt, more⟩ := abort_replay seen x offset polled ch sample none out ran
    have used := Nat.lt_trans (Nat.lt_succ_self s.reads) lt
    refine ⟨used, fun t same => ?_⟩
    simp only [attempt, ← same _ used, ite_eq_left late]
    exact more t same
  · simp only [attempt, ite_eq_right late] at ran
    by_cases overflow : (addOne s.generated).2 = true
    · simp [overflow] at ran
    cases step : m.advance x.graph x.slots s.subset ch with
    | none => simp [overflow, step] at ran
    | some next =>
      simp only [ite_eq_right overflow, step] at ran
      let chargedState := {polled with generated := (addOne s.generated).1}
      obtain ⟨lt, more⟩ := admit_replay seen x offset chargedState ch sample next k new replay out ran
      have used := Nat.lt_trans (Nat.lt_succ_self s.reads) lt
      refine ⟨used, fun t same => ?_⟩
      simp only [attempt, ← same _ used, ite_eq_right late, ite_eq_right overflow, step]
      exact more t same

theorem drive_replay (seen : Calls T) (m : Methods) (x : Invocation)
    (fuel offset : Nat) (s : LiveRunning T) :
    Replay x (drive seen m x fuel offset s) s.reads
      (fun t => drive seen m {x with samples := t} fuel offset s) := by
  induction fuel generalizing offset s with
  | zero => simp [Replay, drive]
  | succ n ih =>
    cases read : Subject.read x.subject.toByteArray offset with
    | none => simp [Replay, drive, read]
    | some result =>
      cases result with
      | none =>
        simp only [drive, read]
        exact eof_replay seen m x _ _
      | some pair =>
        obtain ⟨ch, after⟩ := pair
        simp only [drive, read]
        exact attempt_replay seen m x after s ch _ (fun t => drive seen m {x with samples := t} n after)
          (ih after)

theorem run_extension {out : Output T} (ran : run seen m x = .ok out)
    {t : Samples} (same : Preserves x.samples t out.live.elapsedReads) :
    run seen m {x with samples := t} = .ok out := by
  cases first : m.start x.graph x.slots with
  | none => simp [run, first] at ran
  | some initial =>
    let beginState : LiveRunning T := ⟨initial, MatchRelC3Seen.seed seen initial, 0, 0, 0⟩
    simp only [run, first] at ran ⊢
    exact (drive_replay seen m x (x.subject.length + 1) 0 beginState out ran).2 t same

theorem finite_replay {out : Output T} (ran : run seen m x = .ok out)
    {laws : Laws seen} {r : Report} (good : Correct laws x 0 r out)
    {events : Clock.Reads r.polls} (source : events.Agrees x.samples)
    {t : Samples} (target : events.Agrees t) :
    run seen m {x with samples := t} = .ok out := by
  apply run_extension ran
  intro i lt
  rw [good.observations.2.1] at lt
  by_cases poll : i < r.polls
  · exact (Clock.Reads.poll_exact source ⟨i, poll⟩ (d := 0) (by decide)).1.symm.trans
      (Clock.Reads.poll_exact target ⟨i, poll⟩ (d := 0) (by decide)).1
  · have eq : i = r.polls := by omega
    rw [eq, ← (Clock.Reads.terminal_exact source).1, ← (Clock.Reads.terminal_exact target).1]

end RegexRel.SourceMatch.Timed
