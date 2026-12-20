module

public import RegexRel.SourceMatch.Subject
public import RegexRel.MatchRelA4MatchesRefinement

/-!
The byte iterator is polled in the loop. In particular the input is never
converted to a complete scalar list by this implementation. The trace is
instrumentation of actual calls, including a possible EOF observation.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Validator

open RustPublicParsedMatch (sourceWord)
open RustParserStream (currentOffset)
open RustNfaArena (Nfa)
open MatchRelA4 (Observation Exit)
open MatchRelA4Matches (Methods scanMethods replayMethods pinnedMatches execute resultOf)

structure Trace where
  result : Observation
  calls : List (Option Scalar)
  stop : Nat
  deriving DecidableEq

def Trace.prepend (ch : Scalar) (t : Trace) : Trace :=
  ⟨t.result.tick, some ch :: t.calls, t.stop⟩

/-- Source control for the pinned NFA validator, blocks 4–16. Fuel counts
available iterations, including the final poll. Invalid reads and failed
callees propagate as failure, separate from a negative match. The slice
borrow ends before the old subset drops at block 10. -/
def walk (m : Methods) (g : Nfa) (slots : Nat) (bytes : ByteArray) :
    Nat → Nat → Array Nat → Option Trace
  | 0, _, _ => none
  | fuel + 1, offset, subset => do
    match ← Subject.read bytes offset with
    | none =>
      let found ← m.accept g subset.toList
      return ⟨⟨.tested found, 0⟩, [none], offset⟩
    | some (ch, after) =>
      let target ← m.advance g slots subset.toList ch
      let updated := target.toArray
      if updated.isEmpty then return ⟨⟨.emptied, 1⟩, [some ch], after⟩
      else (walk m g slots bytes fuel after updated).map (Trace.prepend ch)

/-- Start the subset, borrow the input bytes and initialize the iterator
at zero, corresponding to blocks 0–3. -/
def traced (m : Methods) (g : Nfa) (slots : Nat) (s : String) : Option Trace := do
  let initial ← m.start g slots
  walk m g slots s.toByteArray (s.utf8ByteSize + 1) 0 initial.toArray

def run (m : Methods) (g : Nfa) (slots : Nat) (s : String) : Option Observation :=
  (traced m g slots s).map Trace.result

def terminal : Exit → List (Option Scalar)
  | .emptied => []
  | .tested _ => [none]

/-- Expected observations at a loop head, stated independently of the
byte-indexed evaluator. -/
def record (s : String) (i : Nat) (w : List Scalar) (o : Observation) : Trace :=
  ⟨o, (w.take o.visits).map some ++ terminal o.exit, currentOffset s (i + o.visits)⟩

theorem prepend_record (s : String) (i : Nat) (ch : Scalar) (w : List Scalar) (o : Observation) :
    Trace.prepend ch (record s (i + 1) w o) = record s i (ch :: w) o.tick := by
  simp [Trace.prepend, record, Observation.tick, Nat.add_assoc, Nat.add_comm 1]

theorem walk_record (m : Methods) (g : Nfa) (slots : Nat) (s : String) (w : List Scalar)
    (i fuel : Nat) (ids : Array Nat) (suffix : (sourceWord s).drop i = w)
    (room : w.length ≤ fuel) :
    walk m g slots s.toByteArray (fuel + 1) (currentOffset s i) ids =
      (scanMethods m g slots w ids.toList).map (record s i w) := by
  induction w generalizing i fuel ids with
  | nil =>
    rw [walk, Subject.read_nil suffix, scanMethods]
    cases m.accept g ids.toList <;> rfl
  | cons ch tail ih =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      have next : (sourceWord s).drop (i + 1) = tail := by
        rw [← List.drop_drop, suffix]
        rfl
      rw [walk, Subject.read_cons suffix, scanMethods]
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases moved : m.advance g slots ids.toList ch with
      | none => rfl
      | some remaining =>
        have empty := (MatchRelA3ValidatorCalls.vec_slice_empty
          remaining.toArray remaining (by simp)).2.1
        simp only [Option.bind_some, empty]
        split
        · rfl
        · rw [ih (i + 1) fuel remaining.toArray next (Nat.le_of_succ_le_succ room)]
          cases scanMethods m g slots tail remaining with
          | none => rfl
          | some o => exact congrArg some (prepend_record s i ch tail o)

/-- This simulation is independent of the graph and all three callees.
It covers failing calls, without a hypothesis that the source returns. -/
theorem traced_record (m : Methods) (g : Nfa) (slots : Nat) (s : String) :
    traced m g slots s =
      (replayMethods m g slots (sourceWord s)).map (record s 0 (sourceWord s)) := by
  rw [traced, replayMethods]
  cases m.start g slots with
  | none => rfl
  | some ids =>
    have eq := walk_record m g slots s (sourceWord s) 0 s.utf8ByteSize ids.toArray
      (List.drop_zero) (MatchRelA3Counters.scalar_count_le_utf8_bytes s)
    rw [(MatchRelA3ValidatorCalls.chars_start s).1, List.toList_toArray] at eq
    exact eq

theorem run_record (m : Methods) (g : Nfa) (slots : Nat) (s : String) :
    run m g slots s = replayMethods m g slots (sourceWord s) := by
  rw [run, traced_record]
  cases replayMethods m g slots (sourceWord s) <;> rfl

theorem execution_record (m : Methods) (g : Nfa) (slots : Nat) (s : String) :
    traced m g slots s = (run m g slots s).map (record s 0 (sourceWord s)) ∧
    execute pinnedMatches m g slots (sourceWord s) =
      (run m g slots s).map (resultOf 0) := by
  rw [run_record]
  exact ⟨traced_record m g slots s, MatchRelA4Matches.execute_matches_refines m g slots _⟩

/-- The decoded register machine and the source byte loop agree on the
branch, outcome and scalar visit count, even on failure. -/
theorem run_from_mir (m : Methods) (g : Nfa) (slots : Nat) (s : String) :
    run m g slots s =
      (execute pinnedMatches m g slots (sourceWord s)).bind MatchRelA4Matches.Result.observe := by
  rw [(execution_record m g slots s).2]
  cases run m g slots s with
  | none => rfl
  | some o => exact (MatchRelA4Matches.result_observes o).symm

end RegexRel.SourceMatch.Validator
