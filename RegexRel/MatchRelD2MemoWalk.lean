module

public import RegexRel.MatchRelD2Steps

@[expose] public section

namespace RegexRel.MatchRelD2MemoWalk

open RustResidualMatch
open RustDerivativeSearch (Limits)
open RustResidualAlgebra (Reg)

variable {K Memo : Type} [DecidableEq K]

/-- The worker-private derivative memo sits below the ID transition table.
Its miss computation must agree with the structural step. -/
structure PrivateMemo (m : Model K) (Memo : Type) where
  Valid : Memo → Prop
  resolve : Memo → K → Scalar → K × Memo
  exact : ∀ memo key c, Valid memo →
    (resolve memo key c).1 = m.step key c ∧ Valid (resolve memo key c).2

def advanceWith {m : Model K} (ops : PrivateMemo m Memo) (cap : Nat)
    (state : State K) (c : Scalar) (memo : Memo) : Option (State K) × Memo :=
  match lookup state.current c state.cache with
  | some id => (some {state with current := id}, memo)
  | none =>
      match keyAt state state.current with
      | none => (none, memo)
      | some current =>
          let (next, memo') := ops.resolve memo current c
          let updated := (intern state.states next cap).map fun (id, states) =>
            {state with states, current := id, cache := ⟨state.current, c, id⟩ :: state.cache}
          (updated, memo')

theorem advance_with_exact {m : Model K} (ops : PrivateMemo m Memo) (cap : Nat)
    (state : State K) (c : Scalar) (memo : Memo) (valid : ops.Valid memo) :
    (advanceWith ops cap state c memo).1 = advance m cap state c ∧
      ops.Valid (advanceWith ops cap state c memo).2 := by
  cases hit : lookup state.current c state.cache with
  | some id => simpa only [advanceWith, advance, hit, true_and] using valid
  | none =>
      cases read : keyAt state state.current with
      | none => exact ⟨by simp [advanceWith, advance, hit, read], by simpa [advanceWith, hit, read] using valid⟩
      | some key =>
          have computed := ops.exact memo key c valid
          cases evaluated : ops.resolve memo key c with
          | mk next memoNext =>
              have outcome : next = m.step key c ∧ ops.Valid memoNext := by
                simpa only [evaluated] using computed
              simp only [advanceWith, advance, hit, read, evaluated, outcome.1]
              refine ⟨?_, outcome.2⟩
              change (intern state.states (m.step key c) cap).map _ =
                (intern state.states (m.step key c) cap >>= _)
              cases intern state.states (m.step key c) cap with
              | none => rfl
              | some pair => cases pair; rfl

/-- An ID hit bypasses the private memo completely, including at full cap. -/
theorem id_hit_skips_memo {m : Model K} (ops : PrivateMemo m Memo) (cap : Nat)
    (state : State K) (c : Scalar) (memo : Memo) (id : Nat)
    (hit : lookup state.current c state.cache = some id) :
    advanceWith ops cap state c memo = (some {state with current := id}, memo) := by
  simp only [advanceWith, hit]

/-- Capacity refusal follows the private memo operation. It discards the
computed candidate for installation but retains the memo's poststate. -/
theorem refused_candidate_retains_memo {m : Model K} (ops : PrivateMemo m Memo) (cap : Nat)
    (state : State K) (c : Scalar) (memo : Memo) (key : K)
    (miss : lookup state.current c state.cache = none) (read : keyAt state state.current = some key)
    (refused : intern state.states (ops.resolve memo key c).1 cap = none) :
    advanceWith ops cap state c memo = (none, (ops.resolve memo key c).2) := by
  cases result : ops.resolve memo key c with
  | mk next updated =>
      have denied : intern state.states next cap = none := by simpa only [result] using refused
      simp [advanceWith, miss, read, result, denied]

def walkWith {m : Model K} (ops : PrivateMemo m Memo) (limits : Limits) :
    List Scalar → State K → Memo → Report K × Memo
  | [], state, memo => (finish m state, memo)
  | c :: cs, state, memo =>
      if limits.deadline ≤ limits.clock state.generated then (⟨.timeout, state⟩, memo)
      else
        let charged := {state with generated := state.generated + 1}
        let (attempt, memo') := advanceWith ops limits.maxStates charged c memo
        match attempt with
        | none => (⟨.stateLimit, charged⟩, memo')
        | some t =>
            match keyAt t t.current with
            | none => (⟨.invalidStorage, t⟩, memo')
            | some k =>
                if m.dead k then (finish m t, memo') else walkWith ops limits cs t memo'

/-- Whole-report equality gives exact agreement on every stop, installed
vector, current ID, ID cache and charge count. The threaded memo remains valid. -/
theorem walk_with_exact {m : Model K} (ops : PrivateMemo m Memo) (lim : Limits) (word : List Scalar)
    (state : State K) (memo : Memo) (valid : ops.Valid memo) :
    (walkWith ops lim word state memo).1 = walk m lim word state ∧
      ops.Valid (walkWith ops lim word state memo).2 := by
  induction word generalizing state memo with
  | nil => exact ⟨rfl, valid⟩
  | cons c cs ih =>
      simp only [walkWith, walk]
      split
      · exact ⟨rfl, valid⟩
      · let charged := {state with generated := state.generated + 1}
        have projection := advance_with_exact ops lim.maxStates charged c memo valid
        cases step : advanceWith ops lim.maxStates charged c memo with
        | mk candidate memoNext =>
          have outcome : candidate = advance m lim.maxStates charged c ∧ ops.Valid memoNext := by
            simpa only [step] using projection
          rw [show advance m lim.maxStates {state with generated := state.generated + 1} c =
            candidate from outcome.1.symm]
          cases candidate with
          | none => exact ⟨rfl, outcome.2⟩
          | some t =>
            dsimp only
            cases read : keyAt t t.current with
            | none => simpa only [read, true_and] using outcome.2
            | some key =>
                dsimp only
                split
                · exact ⟨rfl, outcome.2⟩
                · exact ih t memoNext outcome.2

open MatchRelD2Steps (MemoKey compute)

def brzozowskiMemo (hash : MemoKey → UInt64) : PrivateMemo brzozowski MatchRelD2Steps.Memo where
  Valid := RustResidualCache.Valid hash compute
  resolve := fun memo key c => RustResidualCache.memo hash compute (key, c) memo
  exact := fun memo key c valid => RustResidualCache.cache_transparency hash compute (key, c) memo valid

theorem brzozowski_memo_run_exact (hash : MemoKey → UInt64) (e : RustAstAdapter.Expr)
    (lim : Limits) (word : List Scalar) :
    let cached := walkWith (brzozowskiMemo hash) lim word (seed (Reg.fromExpr e)) []
    cached.1 = run brzozowski lim (Reg.fromExpr e) word ∧
      (brzozowskiMemo hash).Valid cached.2 ∧
      cached.1.stop ≠ .invalidStorage ∧
      (∃ used, MatchRelD2Worker.PrefixResult e word cached.1 used) ∧
      (∀ answer, cached.1.stop = .decided answer → (answer = true ↔ word ∈ e.denote)) := by
  let cached := walkWith (brzozowskiMemo hash) lim word (seed (Reg.fromExpr e)) []
  have exactProjection : cached.1 = run brzozowski lim (Reg.fromExpr e) word ∧
      (brzozowskiMemo hash).Valid cached.2 :=
    walk_with_exact (brzozowskiMemo hash) lim word _ [] (by
      intro entry h
      cases h)
  refine ⟨exactProjection.1, exactProjection.2, ?_⟩
  change cached.1.stop ≠ .invalidStorage ∧
    (∃ used, MatchRelD2Worker.PrefixResult e word cached.1 used) ∧
    (∀ answer, cached.1.stop = .decided answer → (answer = true ↔ word ∈ e.denote))
  rw [exactProjection.1]
  exact MatchRelD2Worker.brzozowski_worker_sim e lim word

end RegexRel.MatchRelD2MemoWalk
