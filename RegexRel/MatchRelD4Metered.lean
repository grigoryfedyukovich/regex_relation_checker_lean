module

public import RegexRel.MatchRelD4Terminal

@[expose] public section

namespace RegexRel.MatchRelD4Metered

open RustAstAdapter (Expr)
open RustNfaArena (Nfa Resources)
open RustPublicMembership (Implementation)
open RustPublicParsedMatch (sourceWord)
open RustResidualAlgebra (Reg)
open RustResidualMatch
open MatchOrient MatchReport
open MatchRelD4Exact (Exact routeProfile)
open MatchRelD4FirstStop (rawCursor terminalIndex codeOutcome routeTests raw_earliest_stop)
open MatchRelD4Terminal (routeTerminal timed_residual_invoke_exact)
open AnalysisFirstStop (first)

def prefixNeed [DecidableEq K] (m : Model K) (start : K) (word : List Scalar) (i : Nat) : Nat :=
  (prefixes m start (word.take i)).toFinset.card

def routePrefixNeed (impl : Implementation) (residualWorker : impl ≠ .nfa) (mode : Mode)
    (source : Expr) (subject : String) : Nat → Nat :=
  let input := sourceWord (send mode subject)
  match impl with
  | .nfa => False.elim (residualWorker rfl)
  | .derivative => prefixNeed brzozowski (Reg.fromExpr (orient mode source)) input
  | .antimirov => prefixNeed antimirov (RustAntimirovSearch.sourceForm (orient mode source)) input

structure Metered (raw : RawResult) (lim : Limits) (tests : List AnalysisFirstStop.Test)
    (need : Nat → Nat) : Prop where
  first : AnalysisFirstStop.first lim.maxStates lim.deadline 0 tests = (rawCursor raw, codeOutcome raw.code)
  timeout_at_first : raw.code = .timeout ↔
    (AnalysisFirstStop.first lim.maxStates lim.deadline 0 tests).2 = .timedOut
  refusal_at_first : raw.code = .limit ↔
    (AnalysisFirstStop.first lim.maxStates lim.deadline 0 tests).2 = .atCapacity
  visits : raw.visited = need (rawCursor raw)
  transitions : raw.generated = rawCursor raw + if raw.code = .limit then 1 else 0
  polls : terminalIndex raw = rawCursor raw + if raw.code = .limit ∨ raw.code = .timeout then 1 else 0

private theorem model_metered {K : Type} [DecidableEq K] (m : Model K) (start : K)
    (mode : Mode) (lim : Limits) (subject : String) (ms : Nat) :
    let raw := receive mode (MatchOrient.residual m start lim (send mode subject) ms)
    let input := sourceWord (send mode subject)
    raw.visited = prefixNeed m start input (rawCursor raw) ∧
      raw.generated = rawCursor raw + if raw.code = .limit then 1 else 0 := by
  let word := sourceWord (send mode subject)
  let out := run m lim start word
  let raw := receive mode (MatchOrient.residual m start lim (send mode subject) ms)
  change raw.visited = prefixNeed m start word (rawCursor raw) ∧
    raw.generated = rawCursor raw + if raw.code = .limit then 1 else 0
  have displayed : raw = emit subject (residualCode out.stop) out.after.states.length out.after.generated ms :=
    receive_emit mode subject _ _ _ _
  have extra : (if raw.code = .limit then 1 else 0) = out.stop.TriedExtra := by
    rw [displayed]
    change (if residualCode out.stop = .limit then 1 else 0) = out.stop.TriedExtra
    cases stop : out.stop with
    | decided b => cases b <;> rfl
    | timeout | stateLimit | invalidStorage => rfl
  have result := walk_contract m lim (seed start) start word (start_good m start) rfl
  obtain ⟨used, _, set, steps⟩ := result.visits
  have count : raw.generated = used + out.stop.TriedExtra := by
    rw [displayed]
    change out.after.generated = used + out.stop.TriedExtra
    change out.after.generated = (seed start).generated + used + out.stop.TriedExtra at steps
    simpa only [show (seed start).generated = 0 from rfl, Nat.zero_add] using steps
  have committed : rawCursor raw = used := by rw [rawCursor, count, extra, Nat.add_sub_cancel]
  refine ⟨?_, by rw [committed, extra, count]⟩
  rw [committed, displayed]
  have included := List.mem_toFinset.mpr (prefixes_seed m start (word.take used))
  have initial : (seed start).states.toFinset = {start} := by simp [seed]
  have seen : out.after.states.toFinset = (prefixes m start (word.take used)).toFinset := by
    change out.after.states.toFinset = (seed start).states.toFinset ∪
      (prefixes m start (word.take used)).toFinset at set
    simpa [initial, included] using set
  change out.after.states.length = (prefixes m start (word.take used)).toFinset.card
  rw [← seen]
  exact (List.toFinset_card_of_nodup result.nodup).symm

/-- Determines every counter and the first stopping branch on the raw
invoke API, including inconclusive reports. -/
theorem invoke_metered {rs : Resources} {g : Nfa} {source : Expr} {impl : Implementation}
    (residualWorker : impl ≠ .nfa) {mode : Mode} {lim : Limits} {subject : String} {ms : Nat}
    {raw : RawResult} (ran : MatchArena.invoke rs g source impl mode lim subject ms = some raw) :
    Metered raw lim (routeTests impl residualWorker mode source subject lim)
      (routePrefixNeed impl residualWorker mode source subject) := by
  have earliest := raw_earliest_stop residualWorker ran
  have atFirst := AnalysisFirstStop.unique earliest
  have meters : raw.visited = routePrefixNeed impl residualWorker mode source subject (rawCursor raw) ∧
      raw.generated = rawCursor raw + if raw.code = .limit then 1 else 0 := by
    cases impl with
    | nfa => exact False.elim (residualWorker rfl)
    | derivative =>
        unfold MatchArena.invoke at ran
        obtain rfl := Option.some.inj ran
        exact model_metered brzozowski (Reg.fromExpr (orient mode source)) mode lim subject ms
    | antimirov =>
        unfold MatchArena.invoke at ran
        obtain rfl := Option.some.inj ran
        exact model_metered antimirov (RustAntimirovSearch.sourceForm (orient mode source)) mode lim subject ms
  refine ⟨atFirst, ?_, ?_, meters.1, meters.2, ?_⟩
  · rw [atFirst]
    cases raw.code <;> simp [codeOutcome]
  · rw [atFirst]
    cases raw.code <;> simp [codeOutcome]
  · rw [terminalIndex, meters.2]
    cases raw.code <;> simp

/-- The public raw result gets the exact terminal sample as well as its
definitive admission criterion and counters for every stopping branch. -/
theorem timed_residual_receipt (rs : Resources) (g : Nfa) (source : Expr)
    (impl : Implementation) (residualWorker : impl ≠ .nfa) (mode : Mode)
    (subject : String) (samples : MatchSource.Samples) (cap deadline : Nat) :
    let lim := MatchSource.limits cap deadline samples
    let ms := MatchSource.clock samples (routeTerminal impl residualWorker mode source subject lim)
    ∃ raw, MatchArena.invoke rs g source impl mode lim subject ms = some raw ∧
      raw.analysis = (samples.stamps (terminalIndex raw) - samples.start) / 1000000 ∧
      Exact source subject raw (routeProfile impl residualWorker mode source subject) lim ∧
      Metered raw lim (routeTests impl residualWorker mode source subject lim)
        (routePrefixNeed impl residualWorker mode source subject) := by
  obtain ⟨raw, ran, timed, exactResult⟩ :=
    timed_residual_invoke_exact rs g source impl residualWorker mode subject samples cap deadline
  exact ⟨raw, ran, timed, exactResult, invoke_metered residualWorker ran⟩

end RegexRel.MatchRelD4Metered
