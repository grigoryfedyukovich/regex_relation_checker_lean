module

public import RegexRel.MatchRelA3Storage
public import RegexRel.MatchRelC1NfaResource
public import RegexRel.SourceMatch.Seen
public import RegexRel.SourceMatch.EdgesLookup

/-!
# Storage for precompiled NFA traversal

The strides are the measured 64-bit target strides. The bounds below
concern numeric addressability. The allocation, provenance and exclusive
ownership contracts are separate from these inequalities.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Graph

open RustNfaArena (Nfa NfaWF State Resources edgeCount readState readEpsilon readTransition)
open RustNfaClosure (Worklist Invariant)
open RustNfaSubset (Canonical)
open MatchRelC1NfaResource
open MatchRelA3Storage

/-- A nonempty cell can be indexed, its trailing address stays within the
slice, and both the iterator increment and byte offset are exact words. -/
structure Cell (stride n i : Nat) : Prop where
  index : i < n
  limit : stride * (i + 1) ≤ stride * n
  fit : FitsLayout stride (i + 1)
  increment : (BitVec.ofNat 64 i + 1).toNat = i + 1
  address : (BitVec.ofNat 64 stride * BitVec.ofNat 64 i).toNat = stride * i

theorem cell {stride n i : Nat} (pos : 0 < stride) (fit : FitsLayout stride n)
    (inside : i < n) : Cell stride n i :=
  ⟨inside, Nat.mul_le_mul_left _ inside, layout_mono inside fit,
    word_increment inside (layout_capacity_word pos fit),
    word_product (layout_word (layout_mono inside.le fit))⟩

theorem vector_cell {α : Type} {stride : Nat} {xs : List α} {i : Nat} {x : α}
    (pos : 0 < stride) (fit : FitsLayout stride (requestCeiling 4 xs.length))
    (read : xs[i]? = some x) : Cell stride xs.length i ∧ xs.toArray[i]? = some x := by
  exact ⟨cell pos (layout_mono (exact_request_le_ceiling 4 _) fit)
    (List.getElem?_eq_some_iff.mp read).1, by simpa using read⟩

/-- A mutable bitmap write has no effect on other bits and preserves
the live state count. It requires a real, in-range slot. -/
def MarkSafe (g : Nfa) (target : Nat) : Prop :=
  Cell 1 g.states.length target ∧ ∀ marks : Array Bool, marks.size = g.states.length →
    ∃ bit, marks[target]? = some bit ∧
      (marks.setIfInBounds target true)[target]? = some true ∧
      (marks.setIfInBounds target true).size = g.states.length ∧
      ∀ j, j ≠ target → (marks.setIfInBounds target true)[j]? = marks[j]?

theorem mark_safe {rs : Resources} {g : Nfa} (wf : NfaWF rs g)
    (layouts : ArenaLayouts g.states) (i j target : Nat)
    (edge : readEpsilon g.states i j = some target ∨
      ∃ t, readTransition g.states i j = some t ∧ t.target = target) :
    MarkSafe g target := by
  have bound : target < g.states.length := by
    rcases edge with e | ⟨t, e, rfl⟩
    · exact RustNfaArena.read_epsilon_target_in_range wf.toArenaWF e
    · exact RustNfaArena.read_target_in_range wf.toArenaWF e
  refine ⟨cell (by decide) layouts.marks bound, ?_⟩
  intro marks size
  obtain ⟨bit, read⟩ := graph_target_bitmap_read wf marks size i j target edge
  refine ⟨bit, read, ?_⟩
  have inside : target < marks.size := by rwa [size]
  obtain ⟨same, len, rest⟩ := write_vec_slot marks target inside true
  simpa [Array.setIfInBounds, inside, size, bound] using And.intro same (And.intro len rest)

structure RowSafe (g : Nfa) (i : Nat) (row : State) : Prop where
  stored : g.states.toArray[i]? = some row
  index : Cell 48 g.states.length i
  epsilon : ∀ j target, row.epsilon[j]? = some target →
    Cell 8 row.epsilon.length j ∧ row.epsilon.toArray[j]? = some target ∧ MarkSafe g target
  labeled : ∀ j edge, row.transitions[j]? = some edge →
    Cell 32 row.transitions.length j ∧ row.transitions.toArray[j]? = some edge ∧
    MarkSafe g edge.target ∧ FitsLayout 8 edge.label.val.length

theorem row_safe {rs : Resources} {g : Nfa} (wf : NfaWF rs g)
    (layouts : ArenaLayouts g.states) (i : Nat) (inside : i < g.states.length) :
    RowSafe g i g.states[i] := by
  have found := RustNfaArena.read_state_admitted g.states i inside
  have member := List.getElem_mem inside
  refine ⟨by simp [inside], cell (by decide) layouts.states inside, ?_, ?_⟩
  · intro j target read
    obtain ⟨index, stored⟩ := vector_cell (stride := 8) (by decide)
      (layouts.epsilon _ member) read
    refine ⟨index, stored, mark_safe wf layouts i j target (.inl ?_)⟩
    simp [readEpsilon, found, read]
  · intro j e read
    obtain ⟨index, stored⟩ := vector_cell (stride := 32) (by decide)
      (layouts.transitions _ member) read
    refine ⟨index, stored, mark_safe wf layouts i j e.target (.inr ⟨e, ?_, rfl⟩),
      layouts.labels _ member _ (List.mem_of_getElem? read)⟩
    simp [readTransition, found, read]

end RegexRel.SourceMatch.Graph
