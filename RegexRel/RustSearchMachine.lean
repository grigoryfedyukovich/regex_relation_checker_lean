module

public import RegexRel.RustNfaRepresentatives

@[expose] public section

namespace RegexRel.RustSearchMachine

open RustNfaArena
open RustNfaSubset (Canonical)
open RustNfaStep (represented)

inductive ProductQuery where
  | overlap | inclusion | equivalence
  deriving DecidableEq

def ProductQuery.bad : ProductQuery → Bool → Bool → Bool
  | .overlap, a, b => a && b
  | .inclusion, a, b => a && !b
  | .equivalence, a, b => a != b

inductive Query where
  | single (nfa : Nfa)
  | product (kind : ProductQuery) (left right : Nfa)

abbrev Key : Query → Type
  | .single _ => List Nat
  | .product _ _ _ => List Nat × List Nat

def Valid : (query : Query) → Key query → Prop
  | .single nfa, key => Canonical nfa.states.length key
  | .product _ left right, (first, second) =>
    Canonical left.states.length first ∧ Canonical right.states.length second

structure Side (nfa : Nfa) where
  resources : Resources
  capacity : Nat
  wellFormed : NfaWF resources nfa
  reserved : nfa.states.length ≤ capacity

abbrev Profile : Query → Type
  | .single nfa => Side nfa
  | .product _ left right => Side left × Side right

abbrev Semantic : Query → Type
  | .single nfa => Set (Fin nfa.states.length)
  | .product _ left right => Set (Fin left.states.length) × Set (Fin right.states.length)

def meaning : (query : Query) → Key query → Semantic query
  | .single nfa, key => represented nfa key
  | .product _ left right, (first, second) => (represented left first, represented right second)

def start : (query : Query) → Profile query → Option (Key query)
  | .single nfa, profile => RustNfaStep.startSubset nfa profile.capacity
  | .product _ left right, (a, b) => do
    let first ← RustNfaStep.startSubset left a.capacity
    let second ← RustNfaStep.startSubset right b.capacity
    pure (first, second)

def step : (query : Query) → Profile query → Key query → Scalar → Option (Key query)
  | .single nfa, profile, key, letter => RustNfaStep.step nfa profile.capacity key letter
  | .product _ left right, (a, b), (first, second), letter => do
    let next ← RustNfaStep.step left a.capacity first letter
    let following ← RustNfaStep.step right b.capacity second letter
    pure (next, following)

def queryBad : (query : Query) → Key query → Option Bool
  | .single nfa, key => RustNfaSubset.accepting nfa key
  | .product kind left right, (first, second) => do
    let a ← RustNfaSubset.accepting left first
    let b ← RustNfaSubset.accepting right second
    pure (kind.bad a b)

def eNfa (nfa : Nfa) (profile : Side nfa) : εNFA Scalar (Fin nfa.states.length) :=
  (interpret nfa profile.wellFormed).toMathlib

def semanticStart : (query : Query) → Profile query → Semantic query
  | .single nfa, profile => (eNfa nfa profile).eval []
  | .product _ left right, (a, b) => ((eNfa left a).eval [], (eNfa right b).eval [])

def semanticStep : (query : Query) → Profile query → Semantic query → Scalar → Semantic query
  | .single nfa, profile, key, letter => (eNfa nfa profile).stepSet key letter
  | .product _ left right, (a, b), (first, second), letter =>
    ((eNfa left a).stepSet first letter, (eNfa right b).stepSet second letter)

noncomputable def semanticAccept (nfa : Nfa) (profile : Side nfa) (ids : Set (Fin nfa.states.length)) : Bool := by
  classical
  exact decide ((⟨nfa.accept, profile.wellFormed.acceptValid⟩ : Fin nfa.states.length) ∈ ids)

noncomputable def semanticBad : (query : Query) → Profile query → Semantic query → Bool
  | .single nfa, profile, key => semanticAccept nfa profile key
  | .product kind left right, (a, b), (first, second) =>
    kind.bad (semanticAccept left a first) (semanticAccept right b second)

theorem start_correct (query : Query) (profile : Profile query) :
    ∃ key, start query profile = some key ∧ Valid query key ∧ meaning query key = semanticStart query profile := by
  cases query with
  | single nfa =>
    exact RustNfaStep.start_semantic profile.wellFormed profile.capacity profile.reserved
  | product kind left right =>
    obtain ⟨a, b⟩ := profile
    obtain ⟨first, firstRuns, firstValid, firstExact⟩ := RustNfaStep.start_semantic a.wellFormed a.capacity a.reserved
    obtain ⟨second, secondRuns, secondValid, secondExact⟩ := RustNfaStep.start_semantic b.wellFormed b.capacity b.reserved
    exact ⟨(first, second), by simp [start, firstRuns, secondRuns], ⟨firstValid, secondValid⟩,
      Prod.ext firstExact secondExact⟩

theorem key_step_correct (query : Query) (profile : Profile query) (key : Key query)
    (valid : Valid query key) (letter : Scalar) :
    ∃ next, step query profile key letter = some next ∧ Valid query next ∧
      meaning query next = semanticStep query profile (meaning query key) letter := by
  cases query with
  | single nfa =>
    exact RustNfaStep.step_semantic profile.wellFormed profile.capacity profile.reserved key letter valid
  | product kind left right =>
    obtain ⟨a, b⟩ := profile
    obtain ⟨first, second⟩ := key
    obtain ⟨next, nextRuns, nextValid, nextExact⟩ :=
      RustNfaStep.step_semantic a.wellFormed a.capacity a.reserved first letter valid.1
    obtain ⟨following, followingRuns, followingValid, followingExact⟩ :=
      RustNfaStep.step_semantic b.wellFormed b.capacity b.reserved second letter valid.2
    exact ⟨(next, following), by simp [step, nextRuns, followingRuns], ⟨nextValid, followingValid⟩,
      Prod.ext nextExact followingExact⟩

private theorem accepting_semantic (nfa : Nfa) (profile : Side nfa) (key : List Nat)
    (valid : Canonical nfa.states.length key) :
    RustNfaSubset.accepting nfa key = some (semanticBad (.single nfa) profile (represented nfa key)) := by
  classical
  rw [RustNfaSubset.isAccepting_correct nfa key valid]
  by_cases contained : nfa.accept ∈ key <;> simp [semanticBad, semanticAccept, represented, contained]

theorem queryBad_correct (query : Query) (profile : Profile query) (key : Key query) (valid : Valid query key) :
    queryBad query key = some (semanticBad query profile (meaning query key)) := by
  classical
  cases query with
  | single nfa => exact accepting_semantic nfa profile key valid
  | product kind left right =>
    obtain ⟨a, b⟩ := profile
    obtain ⟨first, second⟩ := key
    simp [queryBad, accepting_semantic left a first valid.1, accepting_semantic right b second valid.2,
      semanticBad, meaning]

private theorem represented_injective (nfa : Nfa) (a b : List Nat)
    (ha : Canonical nfa.states.length a) (hb : Canonical nfa.states.length b)
    (same : represented nfa a = represented nfa b) : a = b := by
  apply (RustNfaSubset.canonical_eq_iff_set_eq ha hb).mpr
  intro id
  constructor
  · intro member
    let q : Fin nfa.states.length := ⟨id, ha.2 id member⟩
    change q ∈ represented nfa b
    rw [← same]
    exact member
  · intro member
    let q : Fin nfa.states.length := ⟨id, hb.2 id member⟩
    change q ∈ represented nfa a
    rw [same]
    exact member

theorem key_eq_iff_state_sets_eq (query : Query) (a b : Key query)
    (ha : Valid query a) (hb : Valid query b) : a = b ↔ meaning query a = meaning query b := by
  refine ⟨congrArg (meaning query), ?_⟩
  cases query with
  | single nfa => exact represented_injective nfa a b ha hb
  | product _ left right =>
    obtain ⟨first, second⟩ := a
    obtain ⟨later, last⟩ := b
    intro equal
    have fields := Prod.mk.inj equal
    exact Prod.ext (represented_injective left first later ha.1 hb.1 fields.1)
      (represented_injective right second last ha.2 hb.2 fields.2)

def dead : (query : Query) → Key query
  | .single _ => []
  | .product _ _ _ => ([], [])

theorem dead_rejecting_absorbing (query : Query) (profile : Profile query) :
    queryBad query (dead query) = some false ∧
      ∀ letter, step query profile (dead query) letter = some (dead query) := by
  cases query with
  | single nfa => exact ⟨rfl, RustNfaStep.step_empty nfa profile.capacity⟩
  | product kind left right =>
    obtain ⟨a, b⟩ := profile
    refine ⟨?_, ?_⟩
    · cases kind <;> rfl
    · intro letter
      simp [step, dead, RustNfaStep.step_empty]

abbrev FiniteMeaning : Query → Type
  | .single nfa => Finset (Fin nfa.states.length)
  | .product _ left right => Finset (Fin left.states.length) × Finset (Fin right.states.length)

def finiteMeaning : (query : Query) → Key query → FiniteMeaning query
  | .single _, key => Finset.univ.filter (fun q => q.val ∈ key)
  | .product _ _ _, (first, second) =>
    (Finset.univ.filter (fun q => q.val ∈ first), Finset.univ.filter (fun q => q.val ∈ second))

def forgetFinite : (query : Query) → FiniteMeaning query → Semantic query
  | .single _, ids => ↑ids
  | .product _ _ _, (first, second) => (↑first, ↑second)

theorem recover_meaning (query : Query) (key : Key query) :
    forgetFinite query (finiteMeaning query key) = meaning query key := by
  cases query with
  | single nfa =>
    ext q
    simp [forgetFinite, finiteMeaning, meaning, represented]
  | product kind left right =>
    obtain ⟨a, b⟩ := key
    apply Prod.ext
    · ext q
      simp [forgetFinite, finiteMeaning, meaning, represented]
    · ext q
      simp [forgetFinite, finiteMeaning, meaning, represented]

theorem finite_meaning_injective (query : Query) :
    Function.Injective (fun key : {key : Key query // Valid query key} => finiteMeaning query key.val) := by
  intro a b same
  apply Subtype.ext
  apply (key_eq_iff_state_sets_eq query a.val b.val a.property b.property).mpr
  exact (recover_meaning query a.val).symm.trans
    ((congrArg (forgetFinite query) same).trans (recover_meaning query b.val))

instance meaningFintype (query : Query) : Fintype (FiniteMeaning query) := by
  cases query <;> unfold FiniteMeaning <;> infer_instance

@[instance_reducible] noncomputable def keyFintype (query : Query) : Fintype {key : Key query // Valid query key} :=
  Fintype.ofInjective (fun key => finiteMeaning query key.val) (finite_meaning_injective query)

def stateCount : Query → Nat
  | .single nfa => nfa.states.length
  | .product _ left right => left.states.length + right.states.length

theorem finite_key_bound (query : Query) :
    @Fintype.card {key : Key query // Valid query key} (keyFintype query) ≤ 2 ^ stateCount query := by
  classical
  let _ := keyFintype query
  have bound := Fintype.card_le_of_injective _ (finite_meaning_injective query)
  have all : Fintype.card (FiniteMeaning query) = 2 ^ stateCount query := by
    cases query with
    | single nfa =>
      change Fintype.card (Finset (Fin nfa.states.length)) = _
      simp [stateCount]
    | product kind left right =>
      change Fintype.card (Finset (Fin left.states.length) × Finset (Fin right.states.length)) = _
      simp [stateCount, pow_add]
  exact bound.trans_eq all

namespace Controls

open RustNfaStep.Controls (graph)

theorem acceptance_polarity :
    queryBad (.product .overlap graph graph) ([2], [2]) = some true ∧
    queryBad (.product .inclusion graph graph) ([2], []) = some true ∧
    queryBad (.product .inclusion graph graph) ([], [2]) = some false ∧
    queryBad (.product .equivalence graph graph) ([], [2]) = some true ∧
    queryBad (.product .equivalence graph graph) ([], []) = some false := by decide +kernel

theorem unsorted_key_is_rejected :
    RustNfaSubset.checkExternal graph.states.length [2, 0] = false := by decide +kernel

end Controls

end RegexRel.RustSearchMachine
