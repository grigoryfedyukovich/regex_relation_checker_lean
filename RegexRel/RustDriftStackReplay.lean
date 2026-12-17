module

public import RegexRel.RustStableEntryReplay

@[expose] public section

/-!
# Preserve actual stack slots throughout a collapse and push

Each top-cell observation uses the active prefix of the same modeled
66-slot array. The pop sequence changes only the active count. Both
ordinary and final pushes initialize the next cell and frame all others.
-/

namespace RegexRel.RustDriftStackReplay

open RustDriftDriver RustDriftOuter RustDriftRoot RustDriftDiscovery
open RustDriftStackAccess RustDriftStackSlots

universe u
variable {T : Type u}

def ReadTrace (slots : Slots T) (incoming : RustDriftScheduler.Depth) :
    List (TreeCell T) → Prop
  | [] | [_] => True
  | top :: next :: tail =>
      slots[(next :: tail).length]? = some (some top) ∧
        (incoming ≤ top.desiredDepth → ReadTrace slots incoming (next :: tail))

theorem physical_top {slots : Slots T} {top : TreeCell T} {rest : List (TreeCell T)}
    (initialized : Initialized slots (top :: rest)) :
    slots[rest.length]? = some (some top) := by
  rw [initialized.active _ (by simp), List.reverse_cons,
    List.getElem?_append_right (by simp only [List.length_reverse, Nat.le_refl])]
  simp

theorem collapse_slots (scratch : Nat) (incoming : RustDriftScheduler.Depth)
    (slots : Slots T) (stack : List (TreeCell T)) (prev : MergeTree T)
    (initialized : Initialized slots stack) :
    ReadTrace slots incoming stack ∧ Initialized slots (collapseTrees scratch incoming stack prev).1 := by
  induction stack generalizing prev with
  | nil => exact ⟨True.intro, initialized⟩
  | cons top rest ih =>
      cases rest with
      | nil => exact ⟨True.intro, initialized⟩
      | cons next tail =>
          have lower := ih (.node top.tree prev) (pop_preserves initialized)
          refine ⟨⟨physical_top initialized, fun _ => lower.1⟩, ?_⟩
          by_cases pop : incoming ≤ top.desiredDepth
          · simpa only [collapseTrees, ite_eq_left pop] using lower.2
          · simpa only [collapseTrees, ite_eq_right pop] using initialized

def pushCell (slots : Slots T) (collapsed : List (TreeCell T) × MergeTree T)
    (incoming : RustDriftScheduler.Depth) : Slots T :=
  slots.set collapsed.1.length (some ⟨collapsed.2, incoming⟩)

theorem ordinary_slots (scratch : Nat) (incoming : RustDriftScheduler.Depth)
    (slots : Slots T) (state : TreeState T) (next : MergeTree T)
    (valid : state.Valid scratch) (initialized : Initialized slots state.stack) :
    let collapsed := collapseTrees scratch incoming state.stack state.prev
    ReadTrace slots incoming state.stack ∧
      Initialized (pushCell slots collapsed incoming) (normalTreeStep scratch incoming next state).stack ∧
      (∀ index, index ≠ collapsed.1.length → (pushCell slots collapsed incoming)[index]? = slots[index]?) := by
  dsimp only
  have survived := collapse_slots scratch incoming slots state.stack state.prev initialized
  refine ⟨survived.1, push_preserves survived.2 _ (normal_push_index scratch incoming next state valid), ?_⟩
  intro index other
  exact List.getElem?_set_ne (Ne.symm other)

theorem final_slots (scratch : Nat) (slots : Slots T) (state : TreeState T)
    (sentinel : HasSentinel state) (initialized : Initialized slots state.stack) :
    let incoming := RustDriftScheduler.rootDepth
    let collapsed := collapseTrees scratch incoming state.stack state.prev
    ReadTrace slots incoming state.stack ∧ collapsed.1.length = 1 ∧
      Initialized (pushCell slots collapsed incoming) (finalStack scratch state) := by
  dsimp only
  have survived := collapse_slots scratch RustDriftScheduler.rootDepth slots state.stack state.prev initialized
  have length := (final_push_index scratch state sentinel).1
  exact ⟨survived.1, length, push_preserves survived.2 _ (by omega)⟩

end RegexRel.RustDriftStackReplay
