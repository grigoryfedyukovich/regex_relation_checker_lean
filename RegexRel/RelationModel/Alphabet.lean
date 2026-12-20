module

public import RegexRel.RustSearchRegionComplete
public import RegexRel.RustNfaMatch

@[expose] public section

namespace RegexRel.RelationModel

open RustSearchMachine RustSearchWitness RustSearchRegion

/-- The mathematical key bound counts finite subsets of each compiled NFA.
For a binary query the bound is the product of the two subset counts. -/
def stateCap (query : Query) : Nat := RustSearchResources.keyBudget query

theorem product_stateCap (kind : ProductQuery) (lhs rhs : RustNfaArena.Nfa) :
    stateCap (.product kind lhs rhs) = 2 ^ lhs.states.length * 2 ^ rhs.states.length := by
  simp [stateCap, RustSearchResources.keyBudget, stateCount, pow_add]

theorem single_stateCap (graph : RustNfaArena.Nfa) :
    stateCap (.single graph) = 2 ^ graph.states.length := rfl

/-- The prefix scan for a prescribed Match subject has one entry per prefix,
including the empty prefix. This count applies to the prescribed subject. -/
theorem fixed_subject_prefix_count (graph : RustNfaArena.Nfa) (side : Side graph)
    (word : List Scalar) :
    ∃ initial states, start (.single graph) side = some initial ∧
      RustNfaMatch.prefixStates graph side.capacity word initial = some states ∧
      states.length = word.length + 1 := by
  obtain ⟨initial, started, valid, _⟩ := start_correct (.single graph) side
  obtain ⟨states, ran, route, _⟩ :=
    RustNfaMatch.checked_prefix_states side.wellFormed side.reserved (word := word) valid
  exact ⟨initial, states, started, ran, RustNfaMatch.route_count route⟩

/-- Equal canonical keys are exactly equal represented state sets and have
identical continuations. The product stores both sides in query order. -/
theorem canonical_continuation {query : Query} (profile : Profile query)
    {first second : Key query} (validFirst : Valid query first) (validSecond : Valid query second)
    (equal : meaning query first = meaning query second) (suffix : List Scalar) :
    advance profile first suffix = advance profile second suffix := by
  rw [(key_eq_iff_state_sets_eq query first second validFirst validSecond).mpr equal]

/-- Each state has a strictly ordered list of scalar representatives. Every
scalar either shares its successor with an earlier representative or gives
the absorbing, rejecting dead key. -/
theorem representative_partition {query : Query} (profile : Profile query) (key : Key query)
    (valid : Valid query key) :
    ∃ labels, RustSearchExpand.outgoing query key = some labels ∧
      (RustSearchExpand.representatives labels).Pairwise (fun first second => first.val < second.val) ∧
      (RustSearchExpand.representatives labels).length ≤ RustSearchResources.fanout query ∧
      ∀ letter : Scalar, (∃ rep ∈ RustSearchExpand.representatives labels,
        rep.val ≤ letter.val ∧ step query profile key rep = step query profile key letter) ∨
        step query profile key letter = some (dead query) := by
  obtain ⟨labels, emitted⟩ := RustSearchExpand.outgoing_total query key valid
  exact ⟨labels, emitted, RustSearchOrder.representatives_order labels,
    (RustSearchExpand.length_bound labels).trans (RustSearchResources.outgoing_bound query key labels valid emitted),
    RustSearchCoverage.representative_covers profile key valid labels emitted⟩

/-- A representative chosen for an ASCII-admitted scalar is itself in ASCII.
Unicode policy allows every element of the scalar subtype. -/
theorem policy_representative_coverage {query : Query} (profile : Profile query) (key : Key query)
    (valid : Valid query key) (labels : List RustAstAdapter.CheckedSet)
    (collected : RustSearchExpand.outgoing query key = some labels) (alphabet : Alphabet)
    (letter : Scalar) (admitted : alphabet.admits letter = true) :
    (∃ rep ∈ RustSearchExpand.representatives labels, alphabet.admits rep = true ∧
      step query profile key rep = step query profile key letter) ∨
      step query profile key letter = some (dead query) := by
  rcases RustSearchCoverage.representative_covers profile key valid labels collected letter with
    ⟨rep, emitted, order, same⟩ | omitted
  · refine .inl ⟨rep, emitted, ?_, same⟩
    cases alphabet with
    | ascii => exact (ascii_admits_iff rep).mpr (order.trans ((ascii_admits_iff letter).mp admitted))
    | unicode => rfl
  · exact .inr omitted

def Reachable {query : Query} (profile : Profile query) (key : Key query) : Prop :=
  ∃ word, execute query profile word = some key

theorem reachable_valid {query : Query} {profile : Profile query} {key : Key query}
    (reachable : Reachable profile key) : Valid query key := by
  obtain ⟨word, ran⟩ := reachable
  obtain ⟨actual, checked, valid, _⟩ := RustSearchFound.execute_semantic query profile word
  obtain rfl := Option.some.inj (ran.symm.trans checked)
  exact valid

theorem reachable_successor {query : Query} {profile : Profile query}
    {key next : Key query} {letter : Scalar} (reachable : Reachable profile key)
    (transition : step query profile key letter = some next) : Reachable profile next := by
  obtain ⟨word, ran⟩ := reachable
  refine ⟨word ++ [letter], ?_⟩
  simp [RustSearchCoverage.extend_execution, ran, advance, transition]

private theorem dead_valid (query : Query) : Valid query (dead query) := by
  cases query <;> simp [Valid, dead, RustNfaSubset.Canonical]

/-- The reachable keys, together with the designated dead key, admit a
checked finite cover with the mathematical state cap. -/
theorem exists_checked_cover {query : Query} (profile : Profile query) :
    ∃ cover : List (Key query), checkCover profile cover = true ∧ cover.length ≤ stateCap query ∧
      ∀ key, key ∈ cover ↔ Reachable profile key ∨ key = dead query := by
  classical
  let _ := keyFintype query
  let members : Finset {key : Key query // Valid query key} :=
    Finset.univ.filter (fun key => Reachable profile key.val ∨ key.val = dead query)
  let cover := members.toList.map Subtype.val
  have exactly (key : Key query) : key ∈ cover ↔ Reachable profile key ∨ key = dead query := by
    constructor
    · intro present
      obtain ⟨entry, listed, exactKey⟩ := List.mem_map.mp present
      have inside := Finset.mem_toList.mp listed
      simpa only [members, Finset.mem_filter, Finset.mem_univ, true_and, exactKey] using inside
    · intro available
      have valid := available.elim reachable_valid (fun same => same ▸ dead_valid query)
      refine List.mem_map.mpr ⟨⟨key, valid⟩, Finset.mem_toList.mpr ?_, rfl⟩
      simpa [members] using available
  have valid (key : Key query) (member : key ∈ cover) : Valid query key :=
    ((exactly key).mp member).elim reachable_valid (fun same => same ▸ dead_valid query)
  have size : cover.length ≤ stateCap query := by
    change (members.toList.map Subtype.val).length ≤ _
    rw [List.length_map, Finset.length_toList]
    exact (Finset.card_le_univ _).trans (finite_key_bound query)
  refine ⟨cover, (checkCover_iff_closed profile cover).mpr ⟨valid, ?_, ?_, (exactly _).mpr (.inr rfl), ?_⟩, size, exactly⟩
  · exact List.Nodup.map (fun _ _ h => Subtype.ext h) (Finset.nodup_toList members)
  · obtain ⟨key, initialized, _, _⟩ := start_correct query profile
    exact ⟨key, (exactly key).mpr (.inl ⟨[], by simp [execute, initialized, advance]⟩), initialized⟩
  · intro key listed letter
    obtain ⟨next, ran, _, _⟩ := key_step_correct query profile key (valid key listed) letter
    refine ⟨next, (exactly next).mpr ?_, ran⟩
    rcases (exactly key).mp listed with reached | rfl
    · exact .inl (reachable_successor reached ran)
    · exact .inr (Option.some.inj (ran.symm.trans ((dead_rejecting_absorbing query profile).2 letter)))

theorem sufficient_cap {query : Query} (profile : Profile query) (cap deadline wordMax : Nat)
    (clock : RustSearchExpand.ObservationSupply) (capacity : stateCap query ≤ cap)
    (arithmetic : RustSearchRegionComplete.ArithmeticFits cap (RustSearchResources.fanout query) wordMax)
    (timely : ∀ i < cap * (RustSearchResources.fanout query + 1), clock i < deadline) :
    ∃ report, RustSearchDriver.run profile cap deadline clock = some report ∧
      RustSearchResources.Definitive report := by
  obtain ⟨cover, checked, size, _⟩ := exists_checked_cover profile
  exact RustSearchRegionComplete.run_complete_of_cover profile cover cap deadline wordMax clock checked
    (size.trans capacity) arithmetic timely

/-- Explicit machine-word room for the sufficient mathematical envelope. -/
def sufficientWordMax (query : Query) : Nat :=
  stateCap query + 1 + stateCap query * RustSearchResources.fanout query +
    stateCap query * (RustSearchResources.fanout query + 1)

theorem finite_decision {query : Query} (profile : Profile query) :
    ∃ report, RustSearchDriver.run profile (stateCap query) 1 (fun _ => 0) = some report ∧
      RustSearchResources.Definitive report := by
  apply sufficient_cap profile (stateCap query) 1 (sufficientWordMax query) (fun _ => 0) le_rfl
  · constructor <;> unfold sufficientWordMax <;> omega
  · intro _ _
    decide

end RegexRel.RelationModel
