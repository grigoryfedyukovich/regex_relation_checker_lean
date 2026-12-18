module

public import RegexRel.MatchClosureStep

@[expose] public section
namespace RegexRel.MatchEarlyExit

open RustNfaArena MatchClosureStep

/-- The second field counts input scalars visited by the independent replay. -/
def walk (g : Nfa) (slots : Nat) : List Scalar → List Nat → Option (Bool × Nat)
  | [], ids => (RustNfaSubset.accepting g ids).map (fun answer => (answer, 0))
  | c :: more, ids => do
    let next ← move g slots ids c
    if next.isEmpty then some (false, 1)
    else (walk g slots more next).map (fun v => (v.1, v.2+1))

def replay (g : Nfa) (slots : Nat) (word : List Scalar) : Option (Bool × Nat) :=
  (close g slots [g.start]).bind (walk g slots word)

theorem walk_answer (g : Nfa) (slots : Nat) (word : List Scalar) (ids : List Nat) :
    (walk g slots word ids).map Prod.fst = RustNfaStep.matchesFrom g slots word ids := by
  induction word generalizing ids with
  | nil =>
    rw [walk, RustNfaStep.matchesFrom]
    cases RustNfaSubset.accepting g ids <;> rfl
  | cons c more ih =>
    rw [walk, move_eq, RustNfaStep.matchesFrom]
    cases RustNfaStep.step g slots ids c with
    | none => rfl
    | some next =>
      cases next with
      | nil => rfl
      | cons i rest =>
        simp only [Option.bind_eq_bind, Option.bind_some, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte]
        rw [← ih]
        cases walk g slots more (i :: rest) <;> rfl

theorem walk_cost {g slots word ids b k}
    (ran : walk g slots word ids = some (b,k)) :
    k ≤ word.length ∧ (k < word.length → b = false) := by
  induction word generalizing ids k with
  | nil =>
    rw [walk] at ran
    obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp ran
    cases eq
    simp
  | cons c more ih =>
    rw [walk] at ran
    obtain ⟨next, _, h⟩ := Option.bind_eq_some_iff.mp ran
    split at h
    · cases h
      simp
    · obtain ⟨⟨a,j⟩, hj, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      simpa using ih hj

theorem replay_answer (g : Nfa) (slots : Nat) (word : List Scalar) :
    (replay g slots word).map Prod.fst = RustNfaStep.«matches» g slots word := by
  rw [replay, close_eq, RustNfaStep.«matches», RustNfaStep.startSubset]
  cases RustNfaSubset.closureSubset g slots [g.start] with
  | none => rfl
  | some ids => exact walk_answer g slots word ids

theorem replay_total {r g} (wf : NfaWF r g) (slots : Nat) (room : g.states.length ≤ slots)
    (word : List Scalar) :
    ∃ b k, replay g slots word = some (b,k) ∧
      (b = true ↔ word ∈ (interpret g wf).toMathlib.accepts) ∧
      k ≤ word.length ∧ (k < word.length → b = false) := by
  obtain ⟨b, h, semantic⟩ := RustNfaStep.matches_correct wf slots room word
  rw [← replay_answer] at h
  obtain ⟨⟨answer,k⟩, ran, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨ids, _, hw⟩ := Option.bind_eq_some_iff.mp ran
  exact ⟨answer, k, ran, semantic, walk_cost hw⟩

open RustNfaStep.Controls in
theorem early_miss_control : replay graph 3 [ascii,snow] = some (false,1) ∧
    replay graph 3 [snow,snow] = some (true,2) := by decide +kernel

end RegexRel.MatchEarlyExit
