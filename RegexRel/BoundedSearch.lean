module

public import RegexRel.Search
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-!
# Bounded breadth-by-word search with shortest witnesses

Each frontier is a queue-like list of `(state, word)` nodes at one depth.
Successors append one symbol and update the stored state by one transition.
The algorithm enumerates words, without a visited-state optimization.  The fuel
counts complete word-length layers; it does not model the Rust state counter or
wall-clock deadline.  Found witnesses have minimum length.  No lexical-order
theorem is claimed.

A separate checked closed invariant can produce `exhausted`; failure of the
witness search alone only produces `unknown`.
-/

namespace RegexRel.BoundedSearch

universe u v

variable {α : Type u} {σ : Type v}

abbrev Node (α : Type u) (σ : Type v) := σ × List α

def extend (M : Machine α σ) (alphabet : List α) (frontier : List (Node α σ)) :
    List (Node α σ) :=
  frontier.flatMap fun node =>
    alphabet.map fun a => (M.step node.1 a, node.2 ++ [a])

def LayerSpec (M : Machine α σ) (depth : Nat) (frontier : List (Node α σ)) : Prop :=
  (∀ node ∈ frontier, node.2.length = depth ∧ node.1 = M.run node.2) ∧
  (∀ word : List α, word.length = depth → ∃ node ∈ frontier, node.2 = word)

def NoShortBad (M : Machine α σ) (bad : σ → Bool) (depth : Nat) : Prop :=
  ∀ word : List α, word.length < depth → bad (M.run word) = false

private theorem nil_or_append_singleton (word : List α) :
    word = [] ∨ ∃ stem a, word = stem ++ [a] := by
  induction word using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton word a _ => exact Or.inr ⟨word, a, rfl⟩

theorem extend_layerSpec (M : Machine α σ) (alphabet : List α)
    (covers : ∀ a, a ∈ alphabet) {depth : Nat} {frontier : List (Node α σ)}
    (hfront : LayerSpec M depth frontier) :
    LayerSpec M (depth + 1) (extend M alphabet frontier) := by
  constructor
  · intro next hnext
    obtain ⟨node, hnode, hnext⟩ := List.mem_flatMap.mp hnext
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hnext
    obtain ⟨hlen, hstate⟩ := hfront.1 node hnode
    refine ⟨by simpa using hlen, ?_⟩
    rw [hstate]
    simp [Machine.run, Machine.runFrom_append]
  · intro word hlen
    rcases nil_or_append_singleton word with rfl | ⟨stem, a, rfl⟩
    · simp at hlen
    · have hp : stem.length = depth := by simpa using hlen
      obtain ⟨node, hnode, hnword⟩ := hfront.2 stem hp
      refine ⟨(M.step node.1 a, node.2 ++ [a]), ?_, ?_⟩
      · exact List.mem_flatMap.mpr
          ⟨node, hnode, List.mem_map.mpr ⟨a, covers a, rfl⟩⟩
      · simp only [hnword]

theorem initial_layerSpec (M : Machine α σ) :
    LayerSpec M 0 [(M.start, [])] := by
  constructor
  · intro node hnode
    have hn := List.mem_singleton.mp hnode
    subst node
    exact ⟨rfl, rfl⟩
  · intro word hlen
    have hw := List.eq_nil_of_length_eq_zero hlen
    subst word
    exact ⟨(M.start, []), by simp, rfl⟩

theorem noShortBad_zero (M : Machine α σ) (bad : σ → Bool) : NoShortBad M bad 0 := by
  intro word h
  omega

theorem no_hit_next (M : Machine α σ) (bad : σ → Bool)
    {depth : Nat} {frontier : List (Node α σ)}
    (hfront : LayerSpec M depth frontier) (hpast : NoShortBad M bad depth)
    (hnone : frontier.find? (fun node => bad node.1) = none) :
    NoShortBad M bad (depth + 1) := by
  intro word hlen
  by_cases hshort : word.length < depth
  · exact hpast word hshort
  · have heq : word.length = depth := by omega
    obtain ⟨node, hnode, hnword⟩ := hfront.2 word heq
    have hstate := (hfront.1 node hnode).2
    have hn := List.find?_eq_none.mp hnone node hnode
    apply Bool.eq_false_iff.mpr
    intro hbad
    apply hn
    simpa only [hstate, hnword] using hbad

/-- Inspect at most `fuel` complete breadth layers, starting with `frontier`. -/
def searchFrom (M : Machine α σ) (bad : σ → Bool) (alphabet : List α) :
    Nat → List (Node α σ) → Option (Node α σ)
  | 0, _ => none
  | fuel + 1, frontier =>
      match frontier.find? (fun node => bad node.1) with
      | some node => some node
      | none => searchFrom M bad alphabet fuel (extend M alphabet frontier)

theorem searchFrom_found (M : Machine α σ) (bad : σ → Bool) (alphabet : List α)
    (covers : ∀ a, a ∈ alphabet) (fuel depth : Nat) (frontier : List (Node α σ))
    (hfront : LayerSpec M depth frontier) (hpast : NoShortBad M bad depth)
    (hit : Node α σ) (found : searchFrom M bad alphabet fuel frontier = some hit) :
    bad (M.run hit.2) = true ∧ hit.2.length < depth + fuel ∧
      ∀ word, bad (M.run word) = true → hit.2.length ≤ word.length := by
  induction fuel generalizing depth frontier with
  | zero => simp [searchFrom] at found
  | succ fuel ih =>
      cases hfind : frontier.find? (fun node => bad node.1) with
      | none =>
          rw [searchFrom, hfind] at found
          obtain ⟨hbad, hlen, hmin⟩ := ih (depth + 1) (extend M alphabet frontier)
            (extend_layerSpec M alphabet covers hfront) (no_hit_next M bad hfront hpast hfind)
            found
          exact ⟨hbad, by omega, hmin⟩
      | some node =>
          rw [searchFrom, hfind] at found
          have heq := Option.some.inj found
          subst node
          have hmem := List.mem_of_find?_eq_some hfind
          obtain ⟨hlen, hstate⟩ := hfront.1 hit hmem
          have hbad : bad (M.run hit.2) = true := by
            simpa only [hstate] using List.find?_some hfind
          refine ⟨hbad, by omega, ?_⟩
          intro word hw
          by_contra hnot
          have hshort : word.length < depth := by omega
          have hfalse := hpast word hshort
          simp [hw] at hfalse

theorem searchFrom_none (M : Machine α σ) (bad : σ → Bool) (alphabet : List α)
    (covers : ∀ a, a ∈ alphabet) (fuel depth : Nat) (frontier : List (Node α σ))
    (hfront : LayerSpec M depth frontier) (hpast : NoShortBad M bad depth)
    (hnone : searchFrom M bad alphabet fuel frontier = none) :
    NoShortBad M bad (depth + fuel) := by
  induction fuel generalizing depth frontier with
  | zero => simpa using hpast
  | succ fuel ih =>
      cases hfind : frontier.find? (fun node => bad node.1) with
      | some node => simp [searchFrom, hfind] at hnone
      | none =>
          rw [searchFrom, hfind] at hnone
          have h := ih (depth + 1) (extend M alphabet frontier)
            (extend_layerSpec M alphabet covers hfront) (no_hit_next M bad hfront hpast hfind)
            hnone
          simpa only [Nat.add_assoc, Nat.add_comm 1 fuel] using h

section FiniteAlphabet

variable [Fintype α] [LinearOrder α]

/-- Sorting supplies a computable list representative of the finite alphabet. -/
def alphabet : List α := (Finset.univ : Finset α).sort (· ≤ ·)

theorem alphabet_covers (a : α) : a ∈ alphabet := by simp [alphabet]

def findWitness (M : Machine α σ) (bad : σ → Bool) (fuel : Nat) : Option (Node α σ) :=
  searchFrom M bad alphabet fuel [(M.start, [])]

theorem findWitness_found (M : Machine α σ) (bad : σ → Bool) (fuel : Nat)
    (hit : Node α σ) (found : findWitness M bad fuel = some hit) :
    bad (M.run hit.2) = true ∧ hit.2.length < fuel ∧
      ∀ word, bad (M.run word) = true → hit.2.length ≤ word.length := by
  simpa only [Nat.zero_add] using searchFrom_found M bad alphabet alphabet_covers fuel 0
    [(M.start, [])] (initial_layerSpec M) (noShortBad_zero M bad) hit found

/-- An unsuccessful witness search rules out only words shorter than its
layer budget.  It is not an unbounded negative verdict. -/
theorem findWitness_none (M : Machine α σ) (bad : σ → Bool) (fuel : Nat)
    (hnone : findWitness M bad fuel = none) : NoShortBad M bad fuel := by
  simpa only [Nat.zero_add] using searchFrom_none M bad alphabet alphabet_covers fuel 0
    [(M.start, [])] (initial_layerSpec M) (noShortBad_zero M bad) hnone

inductive Result (α : Type u) where
  | found (word : List α)
  | exhausted
  | unknown
  deriving DecidableEq, Repr

variable [DecidableEq σ]

/-- Witness and invariant budgets are explicit and have different meanings. -/
def run (M : Machine α σ) (bad : σ → Bool) (witnessFuel closureFuel : Nat) : Result α :=
  match findWitness M bad witnessFuel with
  | some hit => .found hit.2
  | none =>
      if Search.verifyWithFuel M (fun q => !(bad q)) closureFuel then .exhausted else .unknown

theorem run_found_shortest (M : Machine α σ) (bad : σ → Bool)
    (witnessFuel closureFuel : Nat) (word : List α)
    (h : run M bad witnessFuel closureFuel = .found word) :
    bad (M.run word) = true ∧
      ∀ other, bad (M.run other) = true → word.length ≤ other.length := by
  cases hfind : findWitness M bad witnessFuel with
  | none =>
      simp only [run, hfind] at h
      split at h <;> cases h
  | some hit =>
      simp only [run, hfind, Result.found.injEq] at h
      subst word
      have hs := findWitness_found M bad witnessFuel hit hfind
      exact ⟨hs.1, hs.2.2⟩

theorem run_exhausted_sound (M : Machine α σ) (bad : σ → Bool)
    (witnessFuel closureFuel : Nat)
    (h : run M bad witnessFuel closureFuel = .exhausted) :
    ∀ word, bad (M.run word) = false := by
  cases hfind : findWitness M bad witnessFuel with
  | some hit => simp [run, hfind] at h
  | none =>
      simp only [run, hfind] at h
      split at h
      · rename_i hchecked
        intro word
        have hs := Search.verifyWithFuel_sound M (fun q => !(bad q)) closureFuel hchecked word
        simpa using hs
      · cases h

end FiniteAlphabet
end RegexRel.BoundedSearch
