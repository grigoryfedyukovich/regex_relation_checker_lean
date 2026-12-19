module

public import RegexRel.MatchRelD1Store

@[expose] public section

namespace RegexRel.MatchRelD1Updates

open RustResidualMatch MatchRelD1Store

variable {K : Type} [DecidableEq K]

theorem intern_fresh {states : List K} {key : K} {cap : Nat}
    (fresh : key ∉ states) (fits : states.length < cap) :
    intern states key cap = some (states.length, states ++ [key]) := by
  simp [intern, (findState_miss states key).mpr fresh, Nat.not_le_of_gt fits]

/-- The vector and the ID map retain the original index for every old key.
This applies to both successful allocation and a revisit. -/
theorem intern_preserves_lookup {s : State K} {key : K} {cap id : Nat} {out : List K}
    (nodup : s.states.Nodup) (ran : intern s.states key cap = some (id, out))
    (old : K) (index : Nat) (found : findState s.states old = some index) :
    out[index]? = some old ∧ findState out old = some index := by
  obtain ⟨_, nodupOut, _, frame⟩ := intern_hit s.states key cap id out nodup ran
  let next := {s with states := out}
  have read := frameLookup (t := next) frame index old (findState_hits _ _ _ found)
  exact ⟨read, (findState_exact (s := next) nodupOut old index).mpr read⟩

/-- The old index is returned before checking the cap. In particular, when
the cap equals the vector length the vector and its cardinality stay fixed. -/
theorem intern_revisit {s : State K} {key : K} {id : Nat}
    (nodup : s.states.Nodup) (found : keyAt s id = some key) (cap : Nat) :
    intern s.states key cap = some (id, s.states) := by
  rw [intern, (findState_exact nodup key id).mpr found]

/-- An unaffordable fresh key produces a limit report whose state table and
ID-transition cache are exactly those before the attempted move. -/
theorem refused_fresh_retains_store (m : Model K) (limits : RustDerivativeSearch.Limits)
    {s : State K} {key : K} (c : Scalar) (rest : List Scalar)
    (good : Good m s) (known : keyAt s s.current = some key)
    (timely : limits.clock s.generated < limits.deadline)
    (fresh : m.step key c ∉ s.states) (full : limits.maxStates ≤ s.states.length) :
    walk m limits (c :: rest) s = ⟨.stateLimit, {s with generated := s.generated + 1}⟩ := by
  let charged := {s with generated := s.generated + 1}
  have refused := (advances m limits.maxStates charged key c good known).1.mpr ⟨fresh, full⟩
  simp only [walk, ite_eq_right (Nat.not_le_of_gt timely), show
    advance m limits.maxStates {s with generated := s.generated + 1} c = none from refused]

omit [DecidableEq K] in
theorem cached_edge_registered {m : Model K} {ids : K → Option Nat} {s : State K} {key : K}
    (rep : StoreRep m ids s key) (edge : Edge) (stored : edge ∈ s.cache) :
    ∃ origin, ids origin = some edge.source ∧
      ids (m.step origin edge.letter) = some edge.target := by
  obtain ⟨origin, readOrigin, readTarget⟩ := rep.good.2 edge stored
  exact ⟨origin, (rep.indexed _ _).mpr readOrigin, (rep.indexed _ _).mpr readTarget⟩

/-- A hit changes only the current slot, whose key is exactly what a fresh
application of the modeled step computes. -/
theorem cached_step_exact {m : Model K} {s : State K} {key : K}
    (good : Good m s) (known : keyAt s s.current = some key) (cap : Nat) (c : Scalar)
    (id : Nat) (hit : lookup s.current c s.cache = some id) :
    advance m cap s c = some {s with current := id} ∧
      keyAt s id = some (m.step key c) := by
  obtain ⟨edge, mem, originId, letter, targetId⟩ := lookup_sound s.current c s.cache id hit
  obtain ⟨origin, sourceRead, targetRead⟩ := good.2 edge mem
  rw [originId, known] at sourceRead
  obtain rfl := Option.some.inj sourceRead
  rw [targetId, letter] at targetRead
  exact ⟨by simp only [advance, hit], targetRead⟩

omit [DecidableEq K] in
theorem charge_preserves_store {m : Model K} {ids : K → Option Nat} {s : State K} {key : K}
    (rep : StoreRep m ids s key) :
    let charged := {s with generated := s.generated + 1}
    StoreRep m ids charged key ∧ charged.cache = s.cache ∧
      ∀ id c, lookup id c charged.cache = lookup id c s.cache :=
  ⟨⟨rep.good, rep.current, rep.indexed⟩, rfl, fun _ _ => rfl⟩

end RegexRel.MatchRelD1Updates
