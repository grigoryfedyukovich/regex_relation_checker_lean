module

public import RegexRel.MatchRelD1Store
public import RegexRel.RustNfaClosure

@[expose] public section

namespace RegexRel.MatchRelA3Storage

theorem read_vec_slot {A : Type} (vec : Array A) (model : List A) (mirror : vec.toList = model)
    (index : Nat) (value : A) (read : model[index]? = some value) :
    ∃ h : index < vec.size, vec[index] = value := by
  apply Array.getElem?_eq_some_iff.mp
  rw [← Array.getElem?_toList, mirror, read]

/-- Successful push appends one fresh slot and retains all existing indexed values. -/
theorem push_vec {A : Type} (vec : Array A) (value : A) :
    (vec.push value).toList = vec.toList ++ [value] ∧
      (vec.push value)[vec.size]? = some value ∧
      ∀ i < vec.size, (vec.push value)[i]? = vec[i]? :=
  ⟨Array.toList_push, Array.getElem?_push_size, fun _ bound => (Array.getElem?_push_lt bound).trans (Array.getElem?_eq_getElem bound).symm⟩

/-- A valid mutable slot borrow changes no other observable slot or vector length. -/
theorem write_vec_slot {A : Type} (vec : Array A) (i : Nat) (h : i < vec.size) (value : A) :
    (vec.set i value h)[i]? = some value ∧ (vec.set i value h).size = vec.size ∧
      ∀ j, j ≠ i → (vec.set i value h)[j]? = vec[j]? :=
  ⟨Array.getElem?_set_self h, Array.size_set h, fun _ ne => Array.getElem?_set_ne h ne.symm⟩

open RustNfaArena (Nfa Resources NfaWF readEpsilon readTransition)
open RustNfaClosure (Worklist mark)

def stackView (marks : Array Bool) (stack : Array Nat) : Worklist :=
  ⟨marks.toList, stack.toList.reverse⟩

def markArray (capacity id : Nat) (marks : Array Bool) (stack : Array Nat) :
    Option (Array Bool × Array Nat) :=
  match marks[id]? with
  | none => none
  | some true => some (marks, stack)
  | some false =>
      if stack.size < capacity then some (marks.setIfInBounds id true, stack.push id) else none

theorem bitmap_seed (size : Nat) :
    stackView (Array.replicate size false) #[] = RustNfaClosure.initial size := by
  simp [stackView, RustNfaClosure.initial]

theorem bitmap_mark (capacity id : Nat) (marks : Array Bool) (stack : Array Nat) :
    (markArray capacity id marks stack).map (fun pair => stackView pair.1 pair.2) =
      mark capacity id (stackView marks stack) := by
  simp only [markArray, mark, stackView, Array.getElem?_toList, List.length_reverse,
    Array.length_toList]
  cases read : marks[id]? with
  | none => rfl
  | some seen =>
      cases seen with
      | true => rfl
      | false =>
          by_cases fits : stack.size < capacity <;>
            simp [fits, Array.toList_setIfInBounds, List.reverse_append]

/-- The last vector element is the first model stack element, and removal
preserves exactly the other stack entries. -/
theorem pop_vec_stack (stack : Array Nat) :
    stack.back? = stack.toList.reverse.head? ∧ stack.pop.toList.reverse = stack.toList.reverse.tail := by
  simp [Array.back?_eq_getElem?]

/-- Every destination loaded from a well-formed NFA gives a valid bitmap
read. The equality of bitmap size and allocated states is maintained by the
initializer and by each mark. -/
theorem graph_target_bitmap_read {resources : Resources} {g : Nfa} (wf : NfaWF resources g)
    (marks : Array Bool) (size : marks.size = g.states.length) (source slot target : Nat)
    (edge : readEpsilon g.states source slot = some target ∨
      ∃ t, readTransition g.states source slot = some t ∧ t.target = target) :
    ∃ bit, marks[target]? = some bit := by
  have bound : target < g.states.length := by
    rcases edge with e | ⟨t, e, rfl⟩
    · exact RustNfaArena.read_epsilon_target_in_range wf.toArenaWF e
    · exact RustNfaArena.read_target_in_range wf.toArenaWF e
  have valid : target < marks.size := size.symm ▸ bound
  exact ⟨marks[target], Array.getElem?_eq_getElem valid⟩

open MatchRelD1Store (StoreRep)

theorem residual_current_vec_read {K : Type} {m : RustResidualMatch.Model K}
    {ids : K → Option Nat} {s : RustResidualMatch.State K} {key : K}
    (rep : StoreRep m ids s key) (vec : Array K) (mirror : vec.toList = s.states) :
    ∃ h : s.current < vec.size, vec[s.current] = key :=
  read_vec_slot vec s.states mirror s.current key rep.current

end RegexRel.MatchRelA3Storage
