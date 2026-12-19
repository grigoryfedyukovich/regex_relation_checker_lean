module

public import RegexRel.MatchRelA4ClosureStorage

@[expose] public section
namespace RegexRel.MatchRelA4ClosureStorage

open MatchRelA4Closure (collect)

def pushIndex (keep : Bool) (state : Nat × Array Nat) (bit : Bool) : Nat × Array Nat :=
  ⟨state.1 + 1, if bit == keep then state.2.push state.1 else state.2⟩

def arrayIndices (keep : Bool) (flags : Array Bool) : List Nat :=
  (flags.foldl (pushIndex keep) (0, #[])).2.toList

private theorem collect_acc (keep : Bool) (flags : List Bool) (start : Nat) (out : Array Nat) :
    (flags.foldl (pushIndex keep) (start, out)).2.toList = out.toList ++ collect keep start flags := by
  induction flags generalizing start out with
  | nil => simp [collect]
  | cons first tail ih =>
    simp only [List.foldl_cons, pushIndex, collect, ih]
    by_cases keepHead : first == keep
    · simp only [keepHead, ite_true, Array.toList_push, List.append_assoc, List.singleton_append]
    · simp only [keepHead, Bool.false_eq_true, ite_false]

theorem array_indices_exact (keep : Bool) (flags : Array Bool) :
    arrayIndices keep flags = collect keep 0 flags.toList := by
  unfold arrayIndices
  rw [← Array.foldl_toList, collect_acc]
  rfl

def arrayPop (stack : Array Nat) : Option (Nat × Array Nat) :=
  stack.back?.map fun id => (id, stack.pop)

theorem array_pop_exact (stack : Array Nat) :
    (arrayPop stack).map (fun out => (out.1, out.2.toList.reverse)) =
      match stack.toList.reverse with | [] => none | id :: rest => some (id, rest) := by
  cases tail : stack.back? with
  | none => rw [Array.back?_eq_none_iff.mp tail]; rfl
  | some id =>
    obtain ⟨base, rfl⟩ := Array.back?_eq_some_iff.mp tail
    simp [arrayPop, Array.toList_push]

def arrays : Calls (Array Bool) (Array Nat) where
  fill := Array.replicate
  read := fun flags id => flags[id]?
  write := Array.setIfInBounds
  empty := #[]
  size := Array.size
  push := Array.push
  pop := arrayPop
  indices := arrayIndices

def arrayLaws : Laws arrays where
  marks := Array.toList
  stack := fun cells => cells.toList.reverse
  fillExact := fun _ _ => Array.toList_replicate
  readExact := fun _ _ => Array.getElem?_toList.symm
  writeExact := fun _ _ _ => Array.toList_setIfInBounds
  emptyExact := rfl
  sizeExact := fun pending => by simp [arrays]
  pushExact := fun _ _ => by simp [arrays, Array.toList_push]
  popExact := array_pop_exact
  indicesExact := array_indices_exact

theorem captured_arrays_exact (g : RustNfaArena.Nfa) (capacity : Nat) (seeds : List Nat) :
    execute arrays MatchRelA4Closure.capturedClosure g capacity seeds = RustNfaSubset.closureSubset g capacity seeds := by
  rw [execute_exact arrays arrayLaws]
  exact MatchRelA4Closure.captured_refines_closure g capacity seeds

end RegexRel.MatchRelA4ClosureStorage
