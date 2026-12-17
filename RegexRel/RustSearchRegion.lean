module

public import RegexRel.RustSearchExhausted

@[expose] public section

namespace RegexRel.RustSearchRegion

open RustAstAdapter RustSearchMachine

instance keyDecidableEq (query : Query) : DecidableEq (Key query) := by
  cases query <;> exact inferInstance

def validKey : (query : Query) → Key query → Bool
  | .single nfa, key => RustNfaSubset.checkExternal nfa.states.length key
  | .product _ left right, (a, b) =>
    RustNfaSubset.checkExternal left.states.length a && RustNfaSubset.checkExternal right.states.length b

theorem valid_key_iff (query : Query) (key : Key query) :
    validKey query key = true ↔ Valid query key := by
  cases query with
  | single => exact RustNfaSubset.checkExternal_iff _ _
  | product =>
    obtain ⟨a, b⟩ := key
    simp [validKey, Valid, RustNfaSubset.checkExternal_iff]

def HasMember {α : Type} (cover : List α) (result : Option α) : Prop :=
  ∃ key ∈ cover, result = some key

def checkMember {α : Type} [DecidableEq α] (cover : List α) : Option α → Bool
  | none => false
  | some key => decide (key ∈ cover)

theorem check_member_iff {α : Type} [DecidableEq α] (cover : List α) (result : Option α) :
    checkMember cover result = true ↔ HasMember cover result := by
  cases result <;> simp [checkMember, HasMember]

def RowSpec {query : Query} (profile : Profile query) (cover : List (Key query)) (key : Key query) : Prop :=
  ∃ labels, RustSearchExpand.outgoing query key = some labels ∧
    ∀ letter ∈ RustSearchExpand.representatives labels, HasMember cover (step query profile key letter)

def checkRow {query : Query} (profile : Profile query) (cover : List (Key query)) (key : Key query) : Bool :=
  match RustSearchExpand.outgoing query key with
  | none => false
  | some labels =>
    (RustSearchExpand.representatives labels).all (fun letter => checkMember cover (step query profile key letter))

theorem check_row_iff {query : Query} (profile : Profile query) (cover : List (Key query)) (key : Key query) :
    checkRow profile cover key = true ↔ RowSpec profile cover key := by
  unfold checkRow RowSpec
  cases RustSearchExpand.outgoing query key <;> simp [List.all_eq_true, check_member_iff]

/-- The encoded list counts the rejecting dead key, including when no
representative was emitted for the omitted all-false scalar class. -/
structure CoverSpec {query : Query} (profile : Profile query) (cover : List (Key query)) : Prop where
  valid : ∀ key ∈ cover, Valid query key
  unique : cover.Nodup
  initial : HasMember cover (start query profile)
  deadMember : dead query ∈ cover
  rows : ∀ key ∈ cover, RowSpec profile cover key

def checkCover {query : Query} (profile : Profile query) (cover : List (Key query)) : Bool :=
  (cover.all (validKey query)) && (decide cover.Nodup) &&
    checkMember cover (start query profile) && (decide (dead query ∈ cover)) &&
    (cover.all (checkRow profile cover))

theorem checkCover_iff {query : Query} (profile : Profile query) (cover : List (Key query)) :
    checkCover profile cover = true ↔ CoverSpec profile cover := by
  simp only [checkCover, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, valid_key_iff,
    check_member_iff, check_row_iff]
  constructor
  · rintro ⟨⟨⟨⟨valid, unique⟩, initial⟩, deadMember⟩, rows⟩
    exact ⟨valid, unique, initial, deadMember, rows⟩
  · intro accepted
    exact ⟨⟨⟨⟨accepted.valid, accepted.unique⟩, accepted.initial⟩, accepted.deadMember⟩, accepted.rows⟩

theorem CoverSpec.closed {query : Query} {profile : Profile query} {cover : List (Key query)}
    (cert : CoverSpec profile cover) {key : Key query} (inside : key ∈ cover) (letter : Scalar) :
    HasMember cover (step query profile key letter) := by
  obtain ⟨labels, outgoing, rows⟩ := cert.rows key inside
  rcases RustSearchCoverage.representative_covers profile key (cert.valid key inside) labels outgoing letter with
    ⟨rep, member, _, same⟩ | omitted
  · rw [← same]
    exact rows rep member
  · exact ⟨dead query, cert.deadMember, omitted⟩

theorem checkCover_iff_closed {query : Query} (profile : Profile query) (cover : List (Key query)) :
    checkCover profile cover = true ↔
      (∀ key ∈ cover, Valid query key) ∧ cover.Nodup ∧ HasMember cover (start query profile) ∧
      dead query ∈ cover ∧ (∀ key ∈ cover, ∀ letter, HasMember cover (step query profile key letter)) := by
  rw [checkCover_iff]
  constructor
  · intro cert
    exact ⟨cert.valid, cert.unique, cert.initial, cert.deadMember, fun _ inside => cert.closed inside⟩
  · rintro ⟨valid, unique, initial, deadMember, closed⟩
    refine ⟨valid, unique, initial, deadMember, ?_⟩
    intro key inside
    obtain ⟨labels, outgoing⟩ := RustSearchExpand.outgoing_total query key (valid key inside)
    exact ⟨labels, outgoing, fun letter _ => closed key inside letter⟩

namespace Controls

open RustSearchExhausted.Controls (crossingEdge crossingSide)

theorem accepts_crossing_cover :
    checkCover (query := .single crossingEdge) crossingSide [[], [0], [1]] = true := by decide +kernel

theorem rejects_incomplete_or_malformed_covers :
    checkCover (query := .single crossingEdge) crossingSide [[], [0]] = false ∧
    checkCover (query := .single crossingEdge) crossingSide [[], [1]] = false ∧
    checkCover (query := .single crossingEdge) crossingSide [[0], [1]] = false ∧
    checkCover (query := .single crossingEdge) crossingSide [[], [0], [1], [1]] = false ∧
    checkCover (query := .single crossingEdge) crossingSide [[], [0], [1], [2]] = false ∧
    checkCover (query := .single crossingEdge) crossingSide [[], [0], [1], [0, 0]] = false := by
  decide +kernel

theorem surrogate_boundary_successors :
    let query := Query.single crossingEdge
    decide (IsScalar 0xD800) = false ∧ decide (IsScalar 0xDFFF) = false ∧
    step query crossingSide [0] ⟨0xD7FF, by decide⟩ = some [1] ∧
    step query crossingSide [0] ⟨0xE000, by decide⟩ = some [1] ∧
    step query crossingSide [0] ⟨0xE001, by decide⟩ = some [] := by decide +kernel

end Controls
end RegexRel.RustSearchRegion
