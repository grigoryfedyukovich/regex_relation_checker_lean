module

public import RegexRel.SourceMatch.Trust.NativeUseSearchLanguage14
public import Mathlib.Data.List.Sublists

/-! Enumerate all canonical subset keys, including the empty sink.
    This constructs a checked cover for every well-formed finite NFA
    and gives a closed capacity bound for each language decision. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchFullCover14

open RustSearchMachine (Key Profile Query Valid)
open RustNfaSubset (Canonical)
open RustSearchResources (fanout)
open RustSearchRegionComplete (ArithmeticFits)

def subsets (count : Nat) : List (List Nat) :=
  (List.range count).sublists

theorem mem_subsets {count : Nat} {ids : List Nat} :
    ids ∈ subsets count ↔ Canonical count ids := by
  rw [subsets,List.mem_sublists]
  constructor
  · intro contained
    exact ⟨List.pairwise_lt_range.sublist contained,
      fun id member => List.mem_range.mp (contained.subset member)⟩
  · intro canonical
    have membership : ids ⊆ List.range count :=
      fun id member => List.mem_range.mpr (canonical.2 id member)
    have unique : ids.Nodup := canonical.1.imp Nat.ne_of_lt
    exact List.sublist_of_subperm_of_pairwise (unique.subperm membership) canonical.1 List.pairwise_lt_range

theorem subsets_nodup (count : Nat) : (subsets count).Nodup :=
  (List.nodup_range (n := count)).sublists

def cover : (query : Query) → List (Key query)
  | .single nfa => subsets nfa.states.length
  | .product _ left right => (subsets left.states.length).product (subsets right.states.length)

def capacity : Query → Nat
  | .single nfa => 2^nfa.states.length
  | .product _ left right => 2^(left.states.length+right.states.length)

theorem cover_length (query : Query) : (cover query).length = capacity query := by
  cases query with
  | single nfa => simp [cover,capacity,subsets,List.length_sublists]
  | product kind left right =>
    have productLength := List.length_product (subsets left.states.length) (subsets right.states.length)
    change ((subsets left.states.length).product (subsets right.states.length)).length = _ at productLength
    rw [cover,capacity,productLength]
    simp [subsets,List.length_sublists,Nat.pow_add]

theorem mem_cover (query : Query) (key : Key query) : key ∈ cover query ↔ Valid query key := by
  cases query with
  | single _ => exact mem_subsets
  | product _ _ _ =>
    obtain ⟨a,b⟩ := key
    exact List.mem_product.trans (and_congr mem_subsets mem_subsets)

theorem cover_nodup (query : Query) : (cover query).Nodup := by
  cases query with
  | single nfa => exact subsets_nodup nfa.states.length
  | product _ left right =>
    exact (subsets_nodup left.states.length).product (subsets_nodup right.states.length)

theorem cover_checked (query : Query) (profile : Profile query) :
    RustSearchRegion.checkCover profile (cover query) = true := by
  apply (RustSearchRegion.checkCover_iff_closed profile (cover query)).mpr
  obtain ⟨root,started,valid,_⟩ := RustSearchMachine.start_correct query profile
  have empty : Valid query (RustSearchMachine.dead query) := by
    cases query <;> simp [RustSearchMachine.Valid,RustSearchMachine.dead,Canonical]
  refine ⟨fun key member => (mem_cover query key).mp member,cover_nodup query,
    ⟨root,(mem_cover query root).mpr valid,started⟩,(mem_cover query _).mpr empty,?_⟩
  intro key member letter
  obtain ⟨next,computed,nextValid,_⟩ :=
    RustSearchMachine.key_step_correct query profile key ((mem_cover query key).mp member) letter
  exact ⟨next,(mem_cover query next).mpr nextValid,computed⟩

theorem run_correct {query : Query} (profile : Profile query)
    (cap deadline wordMax : Nat) (clock : RustSearchExpand.ObservationSupply)
    (enough : capacity query ≤ cap) (arithmetic : ArithmeticFits cap (fanout query) wordMax)
    (timely : ∀ i < cap*(fanout query+1), clock i < deadline) :
    ∃ report, RustSearchDriver.run profile cap deadline clock = some report ∧
      NativeUseSearchLanguage14.Correct profile report :=
  NativeUseSearchLanguage14.run_correct_of_cover profile (cover query) cap deadline wordMax clock
    (cover_checked query profile) ((cover_length query).trans_le enough) arithmetic timely

end RegexRel.SourceMatch.Trust.NativeUseSearchFullCover14
