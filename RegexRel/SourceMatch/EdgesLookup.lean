module

public import RegexRel.SourceMatch.Contains
public import RegexRel.MatchRelA4ArrayLookup
public import RegexRel.MatchRelA4ArrayReach

/-!
# The transition callback and bitmap update

A transition is borrowed by its two positions, so even equal edges may have
different immutable label allocations. The representation requirement is
restricted to actual cells of the input graph. A packed representation is
derived from admitted endpoint widths, with either native field order.

Each inner-loop arm records the path from the Some successor of bb13 up
to, but excluding, its next iterator poll. An invalid index, failed lookup
or unavailable push slot produces no normal successor.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Edges

open RustNfaArena (Nfa NfaWF Resources Transition State)
open MatchRelA1MirDecode (Lookup)
open MatchRelA4StepArrays (Scratch)
open MatchRelA4ClosureStorage (offer arrays)

abbrev Memory := Nat → Nat → Transition → Storage.Vec

def Represents (mem : Memory) (g : Nfa) : Prop :=
  ∀ i state, g.states[i]? = some state → ∀ j edge, state.transitions[j]? = some edge →
    Storage.Represents (mem i j edge) edge.label

def packed (swapped : Bool) : Memory := fun _ _ edge => Storage.packedVec edge.label swapped

variable {g : Nfa} {rs : Resources} {src mir : ByteArray} {p : Lookup} {f : Service}
  {mem : Memory} {state : State} {edge : Transition} {i j : Nat}

theorem packed_valid (wf : NfaWF rs g) (swapped : Bool) : Represents (packed swapped) g := by
  intro i state live j edge stored
  have admitted := wf.labels state (List.mem_of_getElem? live) edge (List.mem_of_getElem? stored)
  obtain ⟨count, endpoints⟩ := MatchRelD2MirFromExpr.admitted_label_width edge.label admitted
  apply Storage.packed_represents swapped (by omega)
  intro e member
  exact Nat.lt_of_le_of_lt (endpoints e member).2 (by decide)

theorem edge_safe (wf : NfaWF rs g) (rep : Represents mem g)
    (live : g.states[i]? = some state) (stored : state.transitions[j]? = some edge)
    (ch : Scalar) :
    i < g.states.length ∧ j < state.transitions.length ∧ edge.target < g.states.length ∧
      Storage.Safe (mem i j edge) edge.label ch := by
  exact ⟨(List.getElem?_eq_some_iff.mp live).1, (List.getElem?_eq_some_iff.mp stored).1,
    wf.labeledTargets state (List.mem_of_getElem? live) edge (List.mem_of_getElem? stored),
    Storage.lookup_safe (rep i state live j edge stored) ch⟩

/-- The same char and the immutable label from the current iterator element
enter the lookup. Only the caller's true successor will inspect the target. -/
theorem callback (bound : Binding.load src mir = some p) (valid : Service.Valid f)
    (rep : Represents mem g) (live : g.states[i]? = some state)
    (stored : state.transitions[j]? = some edge) (ch : Scalar) :
    sourceCall f (mem i j edge) ch = (MatchRelA1Execute.run 7
      MatchRelA4StepRefine.lookup edge.label.val ch).toOption ∧
    (sourceCall f (mem i j edge) ch = some true ↔ Member edge.label ch) := by
  obtain ⟨call, _, _, _, yes, _⟩ := contains_source_iff bound (rep i state live j edge stored) valid ch
  rw [(MatchRelA1MirRefine.translated_lookup_refines edge.label ch).1]
  exact ⟨call, yes⟩


inductive Arm where
  | miss | duplicate | fresh
  deriving DecidableEq, Repr

def Arm.blocks : Arm → List Nat
  | .miss => [14, 15]
  | .duplicate => [14, 15, 16, 17]
  | .fresh => [14, 15, 16, 17, 18, 19]

/-- bb16-bb19. Take the second, exclusive borrow only after the shared
read has ended. The guard on pending is a logical push-space check. -/
def mark (slots target : Nat) (w : Scratch) : Option (Arm × Scratch) := do
  let bit ← w.flags[target]?
  if bit then return (.duplicate, w)
  if target < w.flags.size then
    let changed := w.flags.setIfInBounds target true
    if w.pending.size < slots then return (.fresh, ⟨changed, w.pending.push target⟩)
    else none
  else none

theorem mark_eq (slots target : Nat) (w : Scratch) :
    (mark slots target w).map Prod.snd = offer arrays true true slots target w := by
  simp only [mark, offer, arrays]
  cases h : w.flags[target]? with
  | none => rfl
  | some bit =>
    have inside := (Array.getElem?_eq_some_iff.mp h).1
    cases bit
    · simp only [Option.bind_eq_bind, Option.bind_some, inside, ↓reduceIte]
      by_cases room : w.pending.size < slots <;> simp [room]
    · rfl

theorem mark_fresh (w : Scratch) (target slots : Nat)
    (clear : w.flags[target]? = some false) (room : w.pending.size < slots) :
    mark slots target w = some (.fresh, ⟨w.flags.setIfInBounds target true, w.pending.push target⟩) ∧
    (w.flags.setIfInBounds target true)[target]? = some true ∧
    (w.pending.push target).toList = w.pending.toList ++ [target] := by
  have inside := (Array.getElem?_eq_some_iff.mp clear).1
  rw [mark, clear]
  simp [room, inside, Array.toList_push]

theorem mark_repeat (w : Scratch) (target slots : Nat) (set : w.flags[target]? = some true) :
    mark slots target w = some (.duplicate, w) := by
  simp [mark, set]

/-- bb14 enters the already qualified lookup body. A miss at bb15
bypasses even the shared bitmap read. -/
def visit (f : Service) (mem : Memory) (slots : Nat) (ch : Scalar) (i j : Nat)
    (edge : Transition) (w : Scratch) : Option (Arm × Scratch) := do
  let hit ← sourceCall f (mem i j edge) ch
  if hit then mark slots edge.target w else return (.miss, w)

theorem miss (bound : Binding.load src mir = some p) (valid : Service.Valid f)
    (rep : Represents mem g) (live : g.states[i]? = some state)
    (stored : state.transitions[j]? = some edge) (ch : Scalar) (absent : ¬ Member edge.label ch)
    (slots : Nat) (w : Scratch) :
    visit f mem slots ch i j edge w = some (.miss, w) := by
  have no := (contains_source_iff bound (rep i state live j edge stored) valid ch).2.2.2.2.2.mpr absent
  rw [visit, no]
  rfl

theorem hit (bound : Binding.load src mir = some p) (valid : Service.Valid f)
    (rep : Represents mem g) (live : g.states[i]? = some state)
    (stored : state.transitions[j]? = some edge) (ch : Scalar) (present : Member edge.label ch)
    (slots : Nat) (w : Scratch) :
    visit f mem slots ch i j edge w = mark slots edge.target w := by
  rw [visit, (callback bound valid rep live stored ch).2.mpr present]
  rfl


theorem visit_eq (bound : Binding.load src mir = some p) (valid : Service.Valid f)
    (rep : Represents mem g) (live : g.states[i]? = some state)
    (stored : state.transitions[j]? = some edge) (slots : Nat) (ch : Scalar) (w : Scratch) :
    (visit f mem slots ch i j edge w).map Prod.snd =
      (do
        let bit ← (MatchRelA1Execute.run 7 MatchRelA4StepRefine.lookup edge.label.val ch).toOption
        if bit then offer arrays true true slots edge.target w else some w) := by
  rw [visit, (callback bound valid rep live stored ch).1]
  cases (MatchRelA1Execute.run 7 MatchRelA4StepRefine.lookup edge.label.val ch).toOption with
  | none => rfl
  | some bit =>
    cases bit
    · rfl
    · exact mark_eq slots edge.target w

theorem mark_fails_iff (slots target : Nat) (w : Scratch) :
    mark slots target w = none ↔
      w.flags.size ≤ target ∨ (w.flags[target]? = some false ∧ slots ≤ w.pending.size) := by
  rw [mark]
  cases h : w.flags[target]? with
  | none => simp [Array.getElem?_eq_none_iff.mp h]
  | some bit =>
    have inside := (Array.getElem?_eq_some_iff.mp h).1
    cases bit <;> simp [inside, Nat.not_le_of_lt inside]

end RegexRel.SourceMatch.Edges
