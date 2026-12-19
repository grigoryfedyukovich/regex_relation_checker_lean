module

public import RegexRel.MatchRelD1MirTwoMapsWidth

@[expose] public section
namespace RegexRel.MatchRelD1MirInit

open RustResidualMatch (Model State Report advance lookup intern keyAt walk finish run seed)
open RustDerivativeSearch (Limits)

theorem advance_edge_count [DecidableEq K] (m : Model K) (cap : Nat) (s t : State K)
    (c : Scalar) (ran : advance m cap s c = some t) :
    t.cache.length ≤ s.cache.length + 1 ∧ t.generated = s.generated := by
  unfold advance at ran
  cases cached : lookup s.current c s.cache with
  | some id =>
    simp only [cached,Option.some.injEq] at ran
    subst t
    exact ⟨Nat.le_succ _,rfl⟩
  | none =>
    simp only [cached] at ran
    cases known : keyAt s s.current with
    | none => simp [known] at ran
    | some key =>
      cases admitted : intern s.states (m.step key c) cap with
      | none => simp [known,admitted] at ran
      | some pair =>
        obtain ⟨id,states⟩ := pair
        simp [known,admitted] at ran
        subst t
        exact ⟨rfl.le,rfl⟩

def TracksCharges (s t : State K) (scalars : Nat) : Prop :=
  s.generated ≤ t.generated ∧ t.generated ≤ s.generated + scalars ∧
    t.cache.length + s.generated ≤ s.cache.length + t.generated

theorem finish_after (m : Model K) (s : State K) : (finish m s).after = s := by
  unfold finish
  cases keyAt s s.current <;> rfl

/-- Each installed tuple needs one charged scalar. A repeated cache hit,
cap refusal, and timed exit cannot contribute additional table entries. -/
theorem walk_edge_count [DecidableEq K] (m : Model K) (lim : Limits)
    (word : List Scalar) (s : State K) :
    TracksCharges s (walk m lim word s).after word.length := by
  induction word generalizing s with
  | nil => simp [TracksCharges,walk,finish_after]
  | cons c cs ih =>
    rw [walk]
    by_cases late : lim.deadline ≤ lim.clock s.generated
    · simp [TracksCharges,late]
    · simp only [late,ite_false,List.length_cons]
      let charged := {s with generated := s.generated + 1}
      change TracksCharges s ((match advance m lim.maxStates charged c with
        | none => Report.mk .stateLimit charged
        | some t => match keyAt t t.current with
          | none => Report.mk .invalidStorage t
          | some key => if m.dead key then finish m t else walk m lim cs t).after) (cs.length + 1)
      cases ran : advance m lim.maxStates charged c with
      | none => simp [TracksCharges,charged]
      | some t =>
        have ⟨count,steps⟩ := advance_edge_count m lim.maxStates charged t c ran
        change t.cache.length ≤ s.cache.length + 1 at count
        change t.generated = s.generated + 1 at steps
        have immediate : TracksCharges s t (cs.length + 1) := by
          unfold TracksCharges
          omega
        cases known : keyAt t t.current with
        | none => simpa only [known] using immediate
        | some key =>
          by_cases dead : m.dead key = true
          · simpa only [known,dead,ite_true,finish_after] using immediate
          · have alive := Bool.eq_false_iff.mpr dead
            simp only [known,alive,Bool.false_eq_true,ite_false]
            obtain ⟨lo,hi,inserted⟩ := ih t
            unfold TracksCharges
            omega

theorem initialized_counts [DecidableEq K] (m : Model K) (lim : Limits) (start : K) (word : List Scalar) :
    let out := (run m lim start word).after
    out.states.length ≤ min (max 1 lim.maxStates) (word.length + 1) ∧
      out.cache.length ≤ out.generated ∧ out.generated ≤ word.length := by
  obtain ⟨_,_,cap⟩ := walk_storage_safe m lim word (seed start) start (RustResidualMatch.start_good m start) rfl
  obtain ⟨_,steps,edges⟩ := walk_edge_count m lim word (seed start)
  obtain ⟨used,within,states,_⟩ := (RustResidualMatch.interner_match_correct m lim start word).2.2.1
  apply And.intro
  · apply le_min cap
    exact states.trans_le ((RustResidualMatch.scalar_cap_bound m start (word.take used)).trans (by simp))
  · exact ⟨by simpa [run,seed] using edges,by simpa [run,seed] using steps⟩

end RegexRel.MatchRelD1MirInit
