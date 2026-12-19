module

public import RegexRel.MatchRelE1FirstStop
public import RegexRel.MatchRelE1Controls

@[expose] public section
namespace RegexRel.MatchRelE1

open RustNfaMatch
open RustNfaMatch.Controls (one snow)
open RustNfaStep.Controls (ascii)

def mixedResult (clock : Nat → Nat) (word : List Scalar) : Option (Stop × Nat × Nat × Nat) :=
  (run one 1 1 1 clock word).map
    (fun r => (r.stop,r.position.seen.card,r.polls,r.transitions))

/-- A cap violation before the deadline wins even when the next observation
is late. A timeout on the first scalar wins over a would-be capacity
failure on the second scalar. The all-timely run exhibits that latter
capacity failure at its original index. -/
theorem mixed_first_stop_controls :
    mixedResult (fun i => i) [ascii,snow] = some (.stateLimit [],1,1,1) ∧
      mixedResult (fun _ => 1) [snow,ascii] = some (.timeout,1,1,0) ∧
      mixedResult (fun _ => 0) [snow,ascii] = some (.stateLimit [],1,2,2) := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

end RegexRel.MatchRelE1
