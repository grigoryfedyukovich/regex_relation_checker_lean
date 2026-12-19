module

public import RegexRel.MatchRelM3Coverage
import all RegexRel.MatchRelM3Coverage

@[expose] public section
namespace RegexRel.MatchRelE2LiteralControls
open MatchRelM3Coverage
open RustPublicMembership (Implementation)
open MatchOrient (emit)
open MatchReport (RawResult)

def checkBA (impl : Implementation) (cap first : Nat) : Option RawResult :=
  parsedInvocation .ascii impl .forward ⟨cap, 1, fun i => first + i⟩ "ba" 1

open RustResidualMatch
open RustPublicParsedMatch (sourceWord)

private theorem reject_first {K : Type} [DecidableEq K] (m : Model K)
    (root next : K) (lim : RustDerivativeSearch.Limits) (ms : Nat)
    (step : m.step root (testedLetter .ascii false) = next)
    (fresh : next ≠ root) (dead : m.dead next = true) (no : m.accept next = false) :
    MatchOrient.residual m root lim "ba" ms = expected lim "ba" ms false := by
  have read : sourceWord "ba" = [testedLetter .ascii false,letter .ascii] := by decide +kernel
  have miss : findState [root] next = none := (findState_miss ..).mpr (by simpa using fresh)
  by_cases late : lim.deadline ≤ lim.clock 0
  · simp [MatchOrient.residual, MatchOrient.residualRaw, MatchOrient.residualCode,
      read, run, walk, seed, expected, late]
  · by_cases full : lim.maxStates ≤ 1
    · simp [MatchOrient.residual, MatchOrient.residualRaw, MatchOrient.residualCode,
        read, run, walk, seed, expected, late, full, advance, lookup, keyAt, step, intern, miss]
    · simp [MatchOrient.residual, MatchOrient.residualRaw, MatchOrient.residualCode,
        read, run, walk, seed, expected, late, full, advance, lookup, keyAt, step, intern, miss, dead, finish, no]

/-- The second poll can never affect the answer in either residual worker. -/
theorem literal_dead_prefix (lim : RustDerivativeSearch.Limits) (ms : Nat)
    (impl : Implementation) (residual : impl ≠ .nfa) :
    parsedInvocation .ascii impl .forward lim "ba" ms =
      some (expected lim "ba" ms false) := by
  simp [parsedInvocation, parser_admits_literal, exact_literal_arena]
  cases impl with
  | nfa => exact False.elim (residual rfl)
  | derivative =>
    exact congrArg some (reject_first _ _ _ lim ms (brz_step .ascii false)
      (brz_fresh .ascii false) (by simp [brzozowski, brzNext]) (brz_accepts false))
  | antimirov =>
    exact congrArg some (reject_first _ _ _ lim ms (am_step .ascii false)
      (am_fresh .ascii false) rfl (am_accepts false))

/-- Pattern "a" on "ba". The unpolled second timestamp would be late.
If the first poll is late it takes priority over the cap conflict. -/
theorem three_outcomes (impl : Implementation) (residual : impl ≠ .nfa) :
    checkBA impl 2 0 = some (emit "ba" .exhausted 2 1 1) ∧
    checkBA impl 1 0 = some (emit "ba" .limit 1 1 1) ∧
    checkBA impl 1 1 = some (emit "ba" .timeout 1 0 1) := by
  simp only [checkBA, literal_dead_prefix _ _ impl residual]
  decide +kernel

end RegexRel.MatchRelE2LiteralControls
