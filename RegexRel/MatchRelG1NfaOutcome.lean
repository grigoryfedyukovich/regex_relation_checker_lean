module

public import RegexRel.MatchOrient
public import RegexRel.MatchOrient

@[expose] public section
namespace RegexRel.MatchRelG1Nfa

open MatchOrient MatchReport
open RustNfaArena (Nfa)

/-- Publication preserves the worker's stop and the original subject in
both definitive cases, including a reversed invocation. -/
theorem observed_nfa_stop (b : RegexConfig.Backend) (m : Mode) (q : MatchCLI.Request)
    (g : Nfa) (t : MatchJSON.Measured) (ms : Nat) (r : RustNfaMatch.Report) :
    let raw := receive m (nfaRaw (send m q.subject) ms r)
    let x := observed b m q g t raw
    (x.data.verdict = .yes ↔ r.stop = .decided true) ∧
    (x.data.verdict = .no ↔ r.stop = .decided false) ∧
    (x.data.verdict = .unknown ↔ r.stop = .timeout ∨ ∃ key, r.stop = .stateLimit key) ∧
    (x.data.verdict ≠ .unsupported) := by
  dsimp only [observed, nfaRaw]
  rw [receive_emit, (kept ..).2.2]
  cases r.stop with
  | decided a => cases a <;> simp [emit, nfaCode, decision, verdictOf]
  | timeout => simp [emit, nfaCode, verdictOf]
  | stateLimit key => simp [emit, nfaCode, verdictOf]

/-- A positive result and a negative result cannot both describe a
definitive Match on the same source language. -/
theorem observed_definite_agrees {L : Prop} {x y : Observation}
    (xYes : x.data.verdict = .yes → L) (xNo : x.data.verdict = .no → ¬ L)
    (yYes : y.data.verdict = .yes → L) (yNo : y.data.verdict = .no → ¬ L)
    (dx : x.data.verdict = .yes ∨ x.data.verdict = .no)
    (dy : y.data.verdict = .yes ∨ y.data.verdict = .no) :
    x.data.verdict = y.data.verdict := by
  rcases dx with p | n <;> rcases dy with q | m
  · exact p.trans q.symm
  · exact False.elim (yNo m (xYes p))
  · exact False.elim (xNo n (yYes q))
  · exact n.trans m.symm

end RegexRel.MatchRelG1Nfa
