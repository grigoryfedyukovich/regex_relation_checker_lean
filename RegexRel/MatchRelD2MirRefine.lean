module

public import RegexRel.MatchRelD2MirCaptured
public import RegexRel.MatchRelD1MirInternRefinement
public import RegexRel.MatchRelD4MemoBinding

@[expose] public section
namespace RegexRel.MatchRelD2MirRefine

open MatchRelD2MirWorker MatchRelD2MirCaptured
open RustResidualMatch MatchRelD2MemoWalk
open RustResidualAlgebra (Reg)
open RustPublicParsedMatch (sourceWord)
open RustDerivativeSearch (Limits)

def limits (cap deadline : Nat) (nanos : Nat → Nat) : Limits :=
  ⟨cap, deadline, fun i => nanos i / 1000000⟩

theorem finish_polls {m : Model K} (state : State K) {key : K}
    (known : keyAt state state.current = some key) :
    MatchSource.residualPolls (finish m state) = state.generated := by
  simp [MatchSource.residualPolls, RustResidualMatch.finish, known]

/-- The independent poll index stays aligned with the charge count on live
    iterations. It gets one additional observation on the timeout branch. -/
theorem standard_walk_exact [DecidableEq K] {m : Model K} (ops : PrivateMemo m Memo)
    (store : StorageCalls K) (storage : StorageExact store) (cap deadline : Nat) (nanos : Nat → Nat)
    (word : List Scalar) (s : State K) (memo : Memo) (key : K)
    (validMemo : ops.Valid memo) (good : Good m s) (known : keyAt s s.current = some key)
    (width : s.generated + word.length < 2^64) :
    ∃ t, standard.walk ops store cap deadline nanos word s memo s.generated = some t ∧
      t.report = walk m (limits cap deadline nanos) word s ∧
      t.polls = MatchSource.residualPolls t.report ∧ ops.Valid t.memo := by
  induction word generalizing s memo key with
  | nil =>
    exact ⟨⟨finish m s, memo, s.generated⟩, standard_finish s memo known, rfl,
      (finish_polls s known).symm, validMemo⟩
  | cons c tail ih =>
    by_cases timed : deadline ≤ nanos s.generated / 1000000
    · have polled := (standard_poll deadline _).mpr timed
      refine ⟨⟨⟨.timeout, s⟩, memo, s.generated + 1⟩, ?_, ?_, ?_, validMemo⟩
      · simp [Plan.walk, polled]
      · simp [RustResidualMatch.walk, limits, timed]
      · rfl
    · have timely : standard.timedOut deadline (nanos s.generated) = false := by
        cases polled : standard.timedOut deadline (nanos s.generated)
        · rfl
        · exact False.elim (timed ((standard_poll deadline _).mp polled))
      let charged := { s with generated := s.generated + 1 }
      have chargeFits : s.generated + standard.increment < 2^64 := by
        change s.generated + 1 < 2^64
        simp only [List.length_cons] at width
        omega
      have loop : standard.walk ops store cap deadline nanos (c :: tail) s memo s.generated = (do
          let (result, nextMemo) ← executeAdvance ops store cap charged c memo
          match result with
          | none => some ⟨⟨.stateLimit, charged⟩, nextMemo, s.generated + 1⟩
          | some next => do
            let k ← keyAt next next.current
            if m.dead k == standard.breakOnDead then standard.finish m next nextMemo (s.generated + 1)
            else standard.walk ops store cap deadline nanos tail next nextMemo (s.generated + 1)) := by
        rw [Plan.walk, timely]
        simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_left chargeFits]
        rfl
      have moved := move_exact ops store storage cap charged c memo known
      have moveRefines := advance_with_exact ops cap charged c memo validMemo
      cases movedCall : advanceWith ops cap charged c memo with
      | mk candidate memoNext =>
        have exactMove : candidate = advance m cap charged c ∧ ops.Valid memoNext := by
          simpa only [movedCall] using moveRefines
        have executed : executeAdvance ops store cap charged c memo = some (candidate, memoNext) :=
          moved.trans (congrArg some movedCall)
        cases candidate with
        | none =>
          refine ⟨⟨⟨.stateLimit, charged⟩, memoNext, s.generated + 1⟩, ?_, ?_, rfl, exactMove.2⟩
          · rw [loop, executed]
            rfl
          · simp [RustResidualMatch.walk, limits, timed, ← exactMove.1, charged]
        | some next =>
          have accepted : advance m cap charged c = some next := exactMove.1.symm
          obtain ⟨nextGood, nextKnown, _, count⟩ := (advances m cap charged key c good known).2 next accepted
          have nextCount : next.generated = s.generated + 1 := count
          have tailFits : next.generated + tail.length < 2^64 := by
            rw [nextCount]
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using width
          have stepExec : standard.walk ops store cap deadline nanos (c :: tail) s memo s.generated =
              if m.dead (m.step key c) then standard.finish m next memoNext (s.generated + 1)
              else standard.walk ops store cap deadline nanos tail next memoNext (s.generated + 1) := by
            rw [loop, executed]
            simp [nextKnown, show standard.breakOnDead = true from rfl]
          have stepModel : walk m (limits cap deadline nanos) (c :: tail) s =
              if m.dead (m.step key c) then finish m next else walk m (limits cap deadline nanos) tail next := by
            simp [RustResidualMatch.walk, limits, timed, accepted, nextKnown, charged]
          rw [stepExec, stepModel, ← nextCount]
          cases dead : m.dead (m.step key c) with
          | false => simpa only [Bool.false_eq_true, ↓reduceIte] using ih next memoNext _ exactMove.2 nextGood nextKnown tailFits
          | true =>
            exact ⟨⟨finish m next, memoNext, next.generated⟩, standard_finish next memoNext nextKnown,
              rfl, (finish_polls next nextKnown).symm, exactMove.2⟩


end RegexRel.MatchRelD2MirRefine
