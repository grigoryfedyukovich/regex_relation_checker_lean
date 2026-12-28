module

public import RegexRel.RustSearchExhausted
public import RegexRel.RustSearchRegionComplete

/-! Interpret definitive Lean search results as finite-automata
    language decisions. A found word lies in the tested language and
    is least in shortlex order. Exhaustion decides the empty case. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchLanguage14

open RustSearchMachine (Key Profile Query eNfa)
open RustSearchDriver (Report)
open RustSearchFound (witnessLanguage)
open RustSearchResources (fanout)
open RustSearchRegionComplete (ArithmeticFits)

def language : (query : Query) → Profile query → Set (List Scalar)
  | .single g, profile => (eNfa g profile).accepts
  | .product kind left right, (a,b) =>
    let L : Set (List Scalar) := (eNfa left a).accepts
    let R : Set (List Scalar) := (eNfa right b).accepts
    match kind with
    | .overlap => L ∩ R
    | .inclusion => L \ R
    | .equivalence => (L \ R) ∪ (R \ L)

theorem language_exact (query : Query) (profile : Profile query) :
    witnessLanguage query profile = language query profile := by
  ext word
  cases query with
  | single g => exact RustSearchFound.single_witness_language g profile word
  | product kind left right =>
    obtain ⟨a,b⟩ := profile
    cases kind with
    | overlap => exact RustSearchFound.product_witness_language left right a b .overlap word
    | inclusion => exact RustSearchFound.product_witness_language left right a b .inclusion word
    | equivalence =>
      change word ∈ witnessLanguage _ _ ↔
        (word ∈ (eNfa left a).accepts ∧ word ∉ (eNfa right b).accepts) ∨
          (word ∈ (eNfa right b).accepts ∧ word ∉ (eNfa left a).accepts)
      rw [RustSearchFound.product_witness_language left right a b .equivalence word]
      tauto

def Holds : (query : Query) → Profile query → Prop
  | .single g, profile => @Eq (Set (List Scalar)) (eNfa g profile).accepts ∅
  | .product kind left right, (a,b) =>
    let L : Set (List Scalar) := (eNfa left a).accepts
    let R : Set (List Scalar) := (eNfa right b).accepts
    match kind with
    | .overlap => Disjoint L R
    | .inclusion => L ⊆ R
    | .equivalence => @Eq (Set (List Scalar)) L R

theorem holds_iff (query : Query) (profile : Profile query) :
    Holds query profile ↔ language query profile = ∅ := by
  cases query with
  | single g => rfl
  | product kind left right =>
    obtain ⟨a,b⟩ := profile
    cases kind with
    | overlap => exact Set.disjoint_iff_inter_eq_empty
    | inclusion => exact Set.sdiff_eq_empty.symm
    | equivalence =>
      let L : Set (List Scalar) := (eNfa left a).accepts
      let R : Set (List Scalar) := (eNfa right b).accepts
      change L = R ↔ (L \ R) ∪ (R \ L) = ∅
      constructor
      · intro same
        simp [same]
      · intro empty
        have leftEmpty : L \ R = ∅ := by
          rw [← Set.subset_empty_iff,← empty]
          exact Set.subset_union_left
        have rightEmpty : R \ L = ∅ := by
          rw [← Set.subset_empty_iff,← empty]
          exact Set.subset_union_right
        exact Set.Subset.antisymm (Set.sdiff_eq_empty.mp leftEmpty) (Set.sdiff_eq_empty.mp rightEmpty)

def Correct {query : Query} (profile : Profile query) (report : Report query) : Prop :=
  match report.reason with
  | .found word => word ∈ language query profile ∧
      ∀ other ∈ language query profile, RustSearchOrder.Shortlex word other
  | .exhausted => Holds query profile
  | .timeoutHead _ | .timeoutExpansion _ _ | .stateLimit _ _ => False

theorem definitive_correct {query : Query} (profile : Profile query)
    {cap deadline wordMax : Nat} {clock : RustSearchExpand.ObservationSupply}
    (positive : 0 < cap) (arithmetic : cap*fanout query ≤ wordMax)
    {report : Report query} (ran : RustSearchDriver.run profile cap deadline clock = some report)
    (definitive : RustSearchResources.Definitive report) : Correct profile report := by
  have bounded := RustSearchResources.outgoing_bound query
  cases reason : report.reason with
  | exhausted =>
    have empty := RustSearchExhausted.run_exhausted_no_witness profile cap deadline (fanout query)
      wordMax clock positive arithmetic bounded report ran reason
    have holds := (holds_iff query profile).mpr ((language_exact query profile).symm.trans empty)
    simpa [Correct,reason] using holds
  | found word =>
    obtain ⟨there,least,_,_⟩ := RustSearchFound.run_found_minimum profile cap deadline (fanout query)
      wordMax clock positive arithmetic bounded report word ran reason
    rw [language_exact query profile] at there least
    simpa [Correct,reason] using And.intro there least
  | timeoutHead _ | timeoutExpansion _ _ | stateLimit _ _ =>
    simp [RustSearchResources.Definitive,reason] at definitive

theorem run_correct_of_cover {query : Query} (profile : Profile query) (cover : List (Key query))
    (cap deadline wordMax : Nat) (clock : RustSearchExpand.ObservationSupply)
    (checked : RustSearchRegion.checkCover profile cover = true) (fits : cover.length ≤ cap)
    (arithmetic : ArithmeticFits cap (fanout query) wordMax)
    (timely : ∀ i < cap*(fanout query+1), clock i < deadline) :
    ∃ report, RustSearchDriver.run profile cap deadline clock = some report ∧ Correct profile report := by
  obtain ⟨report,ran,definitive⟩ := RustSearchRegionComplete.run_complete_of_cover profile cover cap
    deadline wordMax clock checked fits arithmetic timely
  have present := (RustSearchRegion.checkCover_iff profile cover).mp checked
  have positive := (List.length_pos_of_mem present.deadMember).trans_le fits
  exact ⟨report,ran,definitive_correct profile positive arithmetic.transitions ran definitive⟩

end RegexRel.SourceMatch.Trust.NativeUseSearchLanguage14
