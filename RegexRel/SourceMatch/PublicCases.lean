module

public import RegexRel.SourceMatch.PublicRun

/-!
# Timing and validation controls for the public differential test

The control clock spends a fraction less than one millisecond before its
deadline index, hits equality at that index, then advances by two milliseconds
per call. This distinguishes a terminal elapsed read from a deciding poll.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Public.Cases

open MatchSource (Samples nanos clock)
open MatchRelA4ValidateRefine (recordServices ofRecord mismatch captured_mismatch)

def tick (tie i : Nat) : Nat :=
  if i < tie then 999999 else 1000000 + (i - tie) * 2000000

def tape (tie : Nat) : Samples :=
  ⟨0, tick tie, by
    intro i j h
    unfold tick
    split_ifs <;> omega, fun _ => Nat.zero_le _⟩

def time (tie : Nat) : Time :=
  Time.fixed (tape tie) 2999999 3999999 7999999

theorem elapsed (tie i : Nat) : nanos (time tie).worker i = tick tie i := by
  simp [nanos, time, Time.fixed, tape, MatchSource.elapsed]

theorem valid (tie n : Nat) (width : n < 2^64) : (time tie).Valid n := by
  apply (Time.fixed_valid (s := tape tie) (a := 2999999) (b := 3999999) (v := 7999999)
    (n := n) (by decide) (by decide) (by decide) ?_).1
  intro i hi
  change tick tie i - 0 < _
  unfold tick
  split <;> omega

theorem measured (tie : Nat) : (time tie).measured = ⟨2,3,7,0⟩ := by
  simp [time, Time.fixed, Time.measured, MatchSource.millis]

theorem timely (tie i : Nat) : clock (time tie).worker i < 1 ↔ i < tie := by
  rw [clock, elapsed]
  unfold MatchSource.millis tick
  split <;> omega

theorem at_tie (tie : Nat) :
    nanos (time tie).worker tie = 1000000 ∧ clock (time tie).worker (tie + 1) = 3 := by
  rw [elapsed, clock, elapsed]
  simp [tick, MatchSource.millis]

/-- Each event has a timestamp, including the failed timeout poll and the
subsequent terminal read. A nondefinitive outcome has no validation sample. -/
theorem paired (t : Time) (n : Nat) (stop : RustNfaMatch.Stop) :
    (events n stop).length = (instants t n stop).length := by
  simp [events, instants]

def mismatchText (subject : String) (actual : Bool) : String :=
  "match(" ++ MatchRelG3Diagnostic.debugString subject ++ ") reported " ++
    toString (!actual) ++ " but independent NFA replay says " ++ toString actual

/-- Inject a wrong claim at the validation boundary. The independent replay
returns the diagnostic and leaves the draft untouched, for either Boolean. -/
theorem inverted (methods : MatchRelA4Matches.Methods) (timing : MatchJSON.Measured)
    (graph : RustNfaArena.Nfa) (slots : Nat) (subject : String) (r : MatchReport.Record)
    (actual : Bool) (observed : Report.replay methods slots graph subject = some actual)
    (wrong : r.verdict = if actual then .no else .yes) :
    Report.validate methods timing graph slots subject r =
      some (r, .error (.internal (mismatchText subject actual))) := by
  have claim : MatchReportValidation.claim (ofRecord r).verdict = some (!actual) := by
    cases actual <;> simp only [ofRecord, wrong] <;> rfl
  unfold Report.validate MatchRelA4ValidateRefine.checkRecordWithDebug
  rw [captured_mismatch _ _ _ _ _ 0 (!actual) actual claim rfl observed (by cases actual <;> decide)]
  simp only [Option.map_some, MatchRelA4ValidateRefine.record_round_trip]
  rfl

end RegexRel.SourceMatch.Public.Cases
