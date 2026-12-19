module

public import RegexRel.MatchRelE3LiveStorage

@[expose] public section
namespace RegexRel.MatchRelE3

open RustResidualMatch
open RustDerivativeSearch (Limits)

variable {K : Type} [DecidableEq K]

theorem ready_prefix_capacity {m : Model K} {lim : Limits} {s t : State K} {k : K}
    {w : List Scalar} (path : MatchRelE2.ReadyPrefix m lim s k w t)
    (good : Good m s) (known : keyAt s s.current = some k) :
    t.states.length ≤ max s.states.length lim.maxStates := by
  induction path with
  | initial => exact Nat.le_max_left ..
  | @move s t u k c cs timely moved live rest ih =>
    have eq := MatchRelE2.advance_capacity good known moved
    obtain ⟨wf,found,_,_⟩ :=
      (advances m lim.maxStates {s with generated := s.generated+1} k c good known).2 t moved
    exact (ih wf found).trans_eq eq

/-- At each reached residual poll, a key slot and a cache entry can use
different fixed logical sizes. The bound applies to every such instant
and charges scratch separately. -/
theorem residual_prefix_slots {Id : Type} [DecidableEq Id] {model : Model K} {lim : Limits}
    {start : K} {state : State K} {pre : List Scalar}
    (path : MatchRelE2.ReadyPrefix model lim (seed start) start pre state)
    (after : List Scalar) (shared current : Finset Id) (perState perEdge scratch : Nat)
    (occupancy : (current \ shared).card ≤
      state.states.length * perState + state.cache.length * perEdge + scratch) :
    (shared ∪ current).card ≤
      shared.card + (max 1 lim.maxStates * perState + (pre ++ after).length * perEdge + scratch) := by
  have keys : state.states.length ≤ max 1 lim.maxStates :=
    ready_prefix_capacity path (start_good model start) rfl
  have cache : state.cache.length ≤ (pre ++ after).length := by
    have preBound := ready_prefix_storage path
    simp only [seed, List.length_nil, Nat.zero_add, List.length_append] at *
    omega
  have slots := occupancy.trans (Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul_right _ keys) (Nat.mul_le_mul_right _ cache)) _)
  have eq := (LiveStorage.peak_exact (Id := Id) ⟨shared,current,current,current,current⟩)
  have actual : (shared ∪ current).card = shared.card + (current \ shared).card := by
    simpa [LiveStorage.peak] using eq
  exact actual.trans_le (Nat.add_le_add_left slots shared.card)

theorem nfa_worker_slots {Id : Type} [DecidableEq Id] {rs g slots cap d clock w r}
    (wf : RustNfaArena.NfaWF rs g) (room : g.states.length ≤ slots)
    (ran : RustNfaMatch.run g slots cap d clock w = some r)
    (positive : 0 < cap) (shared current : Finset Id) (perKey scratch : Nat)
    (occupancy : (current \ shared).card ≤ r.position.seen.card * perKey + scratch) :
    (shared ∪ current).card ≤ shared.card + (cap * perKey + scratch) := by
  have fits := (RustNfaMatch.match_input_contract wf room ran).2.2.1 positive
  have slotsBound := occupancy.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ fits) _)
  have eq := (LiveStorage.peak_exact (Id := Id) ⟨shared,current,current,current,current⟩)
  have actual : (shared ∪ current).card = shared.card + (current \ shared).card := by
    simpa [LiveStorage.peak] using eq
  exact actual.trans_le (Nat.add_le_add_left slotsBound shared.card)

end RegexRel.MatchRelE3
