module

public import RegexRel.MatchRelD4Exact
public import RegexRel.AnalysisFirstStop

@[expose] public section

namespace RegexRel.MatchRelD4FirstStop

open RustResidualMatch
open RustResidualAlgebra (Reg)
open MatchOrient MatchReport
open RustPublicMembership (Implementation)
open RustPublicParsedMatch (sourceWord)
open RustAstAdapter (Expr)
open RustNfaArena (Nfa Resources)
open AnalysisFirstStop (Test first Earliest)
open AnalysisAttempt (Outcome)

variable {K : Type} [DecidableEq K]

def stopOutcome : Stop → Outcome
  | .timeout => .timedOut
  | .stateLimit => .atCapacity
  | _ => .proceed

def codeOutcome : Code → Outcome
  | .timeout => .timedOut
  | .limit => .atCapacity
  | _ => .proceed

/-- Interpret resource tests from independent structural keys, including
the first dead successor and excluding its suffix. -/
def testsFor (clock : Nat → Nat) : Nat → Finset K → List K → List Test
  | _, _, [] => []
  | i, seen, k :: ks =>
      ⟨clock i, seen.card, decide (k ∈ seen)⟩ :: testsFor clock (i + 1) (insert k seen) ks

omit [DecidableEq K] in
private theorem ideal_head (m : Model K) (key : K) (word : List Scalar) :
    MatchRelE2.idealKeys m key word = key :: (MatchRelE2.idealKeys m key word).drop 1 := by
  cases word with
  | nil => rfl
  | cons c cs => rw [MatchRelE2.attempted_cons]; rfl

/-- Compare the generic first-stop procedure with the actual modeled worker.
The capacity refusal is charged and the timeout is only observed. -/
theorem walk_first_stop (m : Model K) (lim : Limits) (word : List Scalar)
    (s : State K) (key : K) (good : Good m s) (known : keyAt s s.current = some key) :
    let out := walk m lim word s
    first lim.maxStates lim.deadline s.generated
      (testsFor lim.clock s.generated s.states.toFinset ((MatchRelE2.idealKeys m key word).drop 1)) =
      (out.after.generated - out.stop.TriedExtra, stopOutcome out.stop) := by
  induction word generalizing s key with
  | nil => simp [MatchRelE2.idealKeys, MatchRelE2.attempted, prefixes, testsFor, first, walk,
      finish, known, Stop.TriedExtra, stopOutcome]
  | cons c cs ih =>
      let charged := {s with generated := s.generated + 1}
      have advanceSpec := advances m lim.maxStates charged key c good known
      have commits : (MatchRelE2.idealKeys m key (c :: cs)).drop 1 =
          (m.step key c) :: (if m.dead (m.step key c) then [] else (MatchRelE2.idealKeys m (m.step key c) cs).drop 1) := by
        rw [MatchRelE2.attempted_cons]
        change (if m.dead (m.step key c) then [(m.step key c)] else MatchRelE2.idealKeys m (m.step key c) cs) = _
        split
        · rfl
        · exact ideal_head m (m.step key c) cs
      simp only [commits, testsFor, walk]
      by_cases expired : lim.deadline ≤ lim.clock s.generated
      · simp only [first, ite_eq_left expired, Stop.TriedExtra, Nat.sub_zero, stopOutcome]
      · simp only [first, ite_eq_right expired]
        have existing : (m.step key c) ∈ s.states.toFinset ↔ (m.step key c) ∈ s.states := List.mem_toFinset
        have card : s.states.toFinset.card = s.states.length := List.toFinset_card_of_nodup good.1
        cases moved : advance m lim.maxStates charged c with
        | none =>
            have noSpace := advanceSpec.1.mp moved
            have blocked : decide (m.step key c ∈ s.states.toFinset) = false ∧
                lim.maxStates ≤ s.states.toFinset.card :=
              ⟨decide_eq_false (fun found => noSpace.1 (existing.mp found)), card.symm ▸ noSpace.2⟩
            simp only [ite_eq_left blocked, stopOutcome, Stop.TriedExtra, Nat.add_sub_cancel]
        | some t =>
            have skipLimit : ¬ (decide ((m.step key c) ∈ s.states.toFinset) = false ∧
                lim.maxStates ≤ s.states.toFinset.card) := by
              intro blocked
              have refused := advanceSpec.1.mpr
                ⟨fun mem => of_decide_eq_false blocked.1 (existing.mpr mem), card ▸ blocked.2⟩
              rw [moved] at refused
              contradiction
            obtain ⟨valid, read, inserted, count⟩ := advanceSpec.2 t moved
            change t.generated = s.generated + 1 at count
            change t.states.toFinset = insert (m.step key c) s.states.toFinset at inserted
            simp only [ite_eq_right skipLimit, read]
            by_cases dead : m.dead (m.step key c) = true
            · simp only [dead, ite_true, testsFor, first, finish, read, Stop.TriedExtra, stopOutcome, count,
                Nat.sub_zero]
            · simp only [ite_eq_right dead, ← inserted, ← count]
              exact ih t (m.step key c) valid read

/-- The first blocking cursor is the generated count less the additional
charge on a state-limit report. It is independent of publication timing. -/
def rawCursor (raw : RawResult) : Nat :=
  raw.generated - if raw.code = .limit then 1 else 0

/-- The terminal observation is indexed after the attempted polls. A timeout
poll itself advances the observation stream but contributes no move charge. -/
def terminalIndex (raw : RawResult) : Nat :=
  raw.generated + if raw.code = .timeout then 1 else 0

def routeTests (impl : Implementation) (residualWorker : impl ≠ .nfa) (mode : Mode)
    (source : Expr) (subject : String) (lim : Limits) : List Test :=
  let input := sourceWord (send mode subject)
  match impl with
  | .nfa => False.elim (residualWorker rfl)
  | .derivative =>
      let start := Reg.fromExpr (orient mode source)
      testsFor lim.clock 0 {start} ((MatchRelE2.idealKeys brzozowski start input).drop 1)
  | .antimirov =>
      let start := RustAntimirovSearch.sourceForm (orient mode source)
      testsFor lim.clock 0 {start} ((MatchRelE2.idealKeys antimirov start input).drop 1)

private theorem first_raw_model (m : Model K) (start : K) (mode : Mode) (subject : String)
    (lim : Limits) (ms : Nat) :
    let raw := receive mode (MatchOrient.residual m start lim (send mode subject) ms)
    first lim.maxStates lim.deadline 0
      (testsFor lim.clock 0 {start} ((MatchRelE2.idealKeys m start (sourceWord (send mode subject))).drop 1)) =
      (rawCursor raw, codeOutcome raw.code) := by
  dsimp only
  unfold MatchOrient.residual residualRaw
  rw [receive_emit]
  let word := sourceWord (send mode subject)
  let out := run m lim start word
  have model := walk_first_stop m lim word (seed start) start (start_good m start) rfl
  have initial : (seed start).states.toFinset = {start} := by simp [seed]
  simp only [initial, show (seed start).generated = 0 from rfl] at model
  change _ = (rawCursor (emit subject (residualCode out.stop) out.after.states.length out.after.generated ms),
    codeOutcome (residualCode out.stop))
  rw [show first lim.maxStates lim.deadline 0
    (testsFor lim.clock 0 {start} ((MatchRelE2.idealKeys m start word).drop 1)) =
      (out.after.generated - out.stop.TriedExtra, stopOutcome out.stop) from model]
  cases stop : out.stop with
  | decided a => cases a <;> rfl
  | timeout | stateLimit | invalidStorage => rfl

theorem raw_earliest_stop {rs : Resources} {g : Nfa} {source : Expr} {impl : Implementation}
    (residualWorker : impl ≠ .nfa) {mode : Mode} {lim : Limits} {subject : String} {ms : Nat}
    {raw : RawResult} (ran : MatchArena.invoke rs g source impl mode lim subject ms = some raw) :
    Earliest lim.maxStates lim.deadline 0 (routeTests impl residualWorker mode source subject lim)
      (rawCursor raw) (codeOutcome raw.code) := by
  apply (AnalysisFirstStop.first_iff ..).mp
  cases impl with
  | nfa => exact False.elim (residualWorker rfl)
  | derivative =>
      unfold MatchArena.invoke at ran
      obtain rfl := Option.some.inj ran
      exact first_raw_model brzozowski (Reg.fromExpr (orient mode source)) mode subject lim ms
  | antimirov =>
      unfold MatchArena.invoke at ran
      obtain rfl := Option.some.inj ran
      exact first_raw_model antimirov (RustAntimirovSearch.sourceForm (orient mode source))
        mode subject lim ms

end RegexRel.MatchRelD4FirstStop
