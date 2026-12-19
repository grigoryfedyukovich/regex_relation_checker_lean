module

public import RegexRel.MatchRelE2Admission

@[expose] public section
namespace RegexRel.MatchRelE2

open RustResidualMatch
open RustDerivativeSearch (Limits)

variable {K : Type} [DecidableEq K]

/-- The exact observation and capacity tests at the next scalar. Timeout
leaves the state and counters intact. A state refusal charges one move
and otherwise leaves the store and cache intact. -/
inductive ResourceStop (m : Model K) (lim : Limits) (s : State K) (k : K) (c : Scalar) :
    Report K → Prop
  | timeout (late : lim.deadline ≤ lim.clock s.generated) : ResourceStop m lim s k c ⟨.timeout,s⟩
  | refusal (early : lim.clock s.generated < lim.deadline) (fresh : m.step k c ∉ s.states)
      (full : lim.maxStates ≤ s.states.length) :
      ResourceStop m lim s k c ⟨.stateLimit,{s with generated := s.generated + 1}⟩

def FirstResourceStop (m : Model K) (lim : Limits) (s : State K) (k : K)
    (w : List Scalar) (r : Report K) : Prop :=
  ∃ pre c suffix state, w = pre ++ c :: suffix ∧ ReadyPrefix m lim s k pre state ∧
    ResourceStop m lim state (pre.foldl m.step k) c r

theorem first_resource_stop_exact {m : Model K} {lim : Limits} {s : State K} {k : K}
    {w : List Scalar} {r : Report K} (good : Good m s) (known : keyAt s s.current = some k) :
    FirstResourceStop m lim s k w r ↔
      walk m lim w s = r ∧ (r.stop = .timeout ∨ r.stop = .stateLimit) := by
  constructor
  · rintro ⟨pre,c,suffix,state,rfl,ready,stopped⟩
    obtain ⟨wf, found, _⟩ := ready_prefix_ids ready good known
    rw [walk_ready_prefix ready good known]
    cases stopped with
    | timeout late => simp [walk,late]
    | refusal early fresh full =>
      have refuse := (advances m lim.maxStates {state with generated := state.generated + 1}
        (pre.foldl m.step k) c wf found).1.mpr ⟨fresh,full⟩
      simp [walk, Nat.not_le_of_gt early, refuse]
  · intro result
    induction w generalizing s k with
    | nil =>
      rcases result with ⟨eq, reason⟩
      rw [← eq] at reason
      simp [walk,finish,known] at reason
    | cons c cs ih =>
      by_cases late : lim.deadline ≤ lim.clock s.generated
      · have eq : ⟨.timeout,s⟩ = r := by simpa [walk,late] using result.1
        exact ⟨[],c,cs,s,rfl,.initial s k,eq ▸ .timeout late⟩
      cases moved : advance m lim.maxStates {s with generated := s.generated + 1} c with
      | none =>
        have eq : ⟨.stateLimit,{s with generated := s.generated+1}⟩ = r := by
          simpa [walk,late,moved] using result.1
        obtain ⟨fresh,full⟩ := (advances m lim.maxStates {s with generated := s.generated + 1}
          k c good known).1.mp moved
        exact ⟨[],c,cs,s,rfl,.initial s k,eq ▸ .refusal (Nat.lt_of_not_le late) fresh full⟩
      | some t =>
        obtain ⟨wf,found,_,_⟩ := (advances m lim.maxStates {s with generated := s.generated + 1}
          k c good known).2 t moved
        by_cases dead : m.dead (m.step k c) = true
        · obtain ⟨eq,reason⟩ := result
          rw [← eq] at reason
          simp [walk,late,moved,found,dead,finish] at reason
        · have next : walk m lim (c :: cs) s = walk m lim cs t := by
            simp [walk,late,moved,found,dead]
          obtain ⟨pre,x,suffix,state,parts,ready,blocked⟩ :=
            ih wf found ⟨next.symm.trans result.1,result.2⟩
          have live : m.dead (m.step k c) = false := Bool.eq_false_iff.mpr dead
          exact ⟨c :: pre,x,suffix,state,congrArg (List.cons c) parts,
            .move (Nat.lt_of_not_le late) moved live ready,blocked⟩

end RegexRel.MatchRelE2
