module

public import RegexRel.MatchRelE1Threshold
public import RegexRel.RegexConfig

@[expose] public section
namespace RegexRel.MatchRelE1

open RustNfaMatch
open RustNfaMatch.Controls (one result snow)
open RustNfaStep.Controls (ascii)
open MatchSource (millis)

/-- Each of the two moves returns to the sole installed key. A cap of one
is sufficient and is below the three-key bound from length alone. -/
theorem loop_sharp_cap :
    prefixStates one 1 [snow, snow] [0] = some [[0], [0], [0]] ∧
    ([[0], [0], [0]] : List Key).toFinset.card = 1 ∧
    1 < ([snow, snow] : List Scalar).length + 1 ∧
    result 1 1 [snow, snow] = some (.decided true, 1, 2, 2) := by
  decide +kernel

/-- A revisit at cap one executes normally. A fresh key at that same cap
is refused after its scalar is charged. -/
theorem cap_one_boundary :
    result 1 1 [snow] = some (.decided true, 1, 1, 1) ∧
    result 1 1 [ascii] = some (.stateLimit [], 1, 1, 1) := by
  decide +kernel

def pollResult (elapsedNanos : Nat) (c : Scalar) :=
  (run one 1 1 1 (fun _ => millis elapsedNanos) [c]).map
    (fun r => (r.stop, r.position.seen.card, r.polls, r.transitions))

theorem nanosecond_boundary :
    pollResult 999999 snow = some (.decided true, 1, 1, 1) ∧
    pollResult 1000000 snow = some (.timeout, 1, 1, 0) ∧
    pollResult 1000001 snow = some (.timeout, 1, 1, 0) ∧
    pollResult 999999 ascii = some (.stateLimit [], 1, 1, 1) ∧
    pollResult 1000000 ascii = some (.timeout, 1, 1, 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem zero_limit_boundary :
    result 1 0 [] = some (.decided true, 1, 0, 0) ∧
    result 0 1 [] = some (.decided true, 1, 0, 0) ∧
    result 1 0 [snow] = some (.timeout, 1, 1, 0) ∧
    RegexConfig.validate {RegexConfig.defaults with maxProductStates := 0} = .error .stateLimit ∧
    RegexConfig.validate {RegexConfig.defaults with timeoutMs := 0} = .error .timeout := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | decide +kernel | simp [RegexConfig.validate, RegexConfig.defaults]

end RegexRel.MatchRelE1
