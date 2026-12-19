module

public import RegexRel.MatchRelA3Maps
public import RegexRel.MatchRelD2Worker
public import RegexRel.MatchRelE2DeadStop

@[expose] public section

namespace RegexRel.MatchRelD2Steps

open RustResidualAlgebra RustResidualFrontier RustResidualMatch

abbrev MemoKey := Reg × Scalar
abbrev Memo := List (RustResidualCache.Entry MemoKey Reg)

def compute (key : MemoKey) : Reg := derive key.2 key.1

/-- At the memo boundary, a hit returns the same exact normalized value as
the independent recurrence. Either branch maintains the memo interpretation. -/
theorem derivative_memo_exact (hash : MemoKey → UInt64) (r : Reg) (c : Scalar)
    (entries : Memo) (valid : RustResidualCache.Valid hash compute entries) (normal : r.Normal) :
    let answer := RustResidualCache.memo hash compute (r, c) entries
    answer.1 = derive c r ∧ answer.1.Normal ∧ RustResidualCache.Valid hash compute answer.2 := by
  obtain ⟨same, validNext⟩ := RustResidualCache.cache_transparency hash compute (r, c) entries valid
  refine ⟨same, ?_, validNext⟩
  rw [same]
  exact derive_normal _ _ normal

/-- On a normalized concat, the split at index 1 makes the same exact key
as the recurrence, including the independent nullable test on the head. -/
theorem normalized_concat_step (c : Scalar) (head : Reg) (tail : List Reg)
    (normal : (Reg.concat (head :: tail)).Normal) :
    let suffix := Reg.mkConcat tail
    let branch := Reg.mkConcat [derive c head, suffix]
    derive c (.concat (head :: tail)) =
      if nullable head then Reg.mkAlt [branch, derive c suffix] else branch := by
  cases normal with
  | concat _ _ clean =>
      exact concat_exact_recurrence c head tail (fun r h => clean r (List.mem_cons_of_mem _ h))

/-- Null is classified only after the charged successor is looked up and
installed. The refused Null path returns the old table, while an admitted
Null has a valid slot and decides without needing later observations. -/
theorem null_move_order (limits : RustDerivativeSearch.Limits) {s : State Reg} {key : Reg}
    (c : Scalar) (tail : List Scalar) (good : Good brzozowski s)
    (known : keyAt s s.current = some key) (timely : limits.clock s.generated < limits.deadline)
    (dead : derive c key = .null) :
    let charged := {s with generated := s.generated + 1}
    (advance brzozowski limits.maxStates charged c = none ↔
      Reg.null ∉ s.states ∧ limits.maxStates ≤ s.states.length) ∧
    (Reg.null ∉ s.states → limits.maxStates ≤ s.states.length →
      walk brzozowski limits (c :: tail) s = ⟨.stateLimit, charged⟩) ∧
    ∀ t, advance brzozowski limits.maxStates charged c = some t →
      walk brzozowski limits (c :: tail) s = ⟨.decided false, t⟩ ∧
        keyAt t t.current = some Reg.null ∧
        t.states.toFinset = insert Reg.null s.states.toFinset ∧
        t.generated = s.generated + 1 := by
  let charged := {s with generated := s.generated + 1}
  have step : brzozowski.step key c = .null := dead
  have transitions := advances brzozowski limits.maxStates charged key c good known
  refine ⟨by simpa only [step] using transitions.1, ?_, ?_⟩
  · intro fresh full
    exact MatchRelD1Updates.refused_fresh_retains_store brzozowski limits c tail good known timely
      (by simpa only [step] using fresh) full
  · intro t moved
    obtain ⟨_, located, kept, count⟩ := transitions.2 t moved
    have isDead : brzozowski.dead (brzozowski.step key c) = true := by rw [step]; simp [brzozowski]
    exact ⟨MatchRelE2.walk_dead_suffix good known timely moved isDead tail,
      by simpa only [step] using located, by simpa only [step] using kept, count⟩

end RegexRel.MatchRelD2Steps
