module

public import RegexRel.RustNfaArena

@[expose] public section

namespace RegexRel.RustNfaBuilderPrimitives

open RustNfaArena
open RustAstAdapter (CheckedSet)

def blank : State := ⟨[], []⟩

def allocate (resources : Resources) (arena : Arena) : Option (Nat × Arena) :=
  if arena.length < resources.stateSlots ∧ arena.length < resources.wordMax then
    some (arena.length, arena ++ [blank])
  else none

def appendEpsilon (resources : Resources) (arena : Arena) (source target : Nat) : Option Arena := do
  let old ← readState arena source
  if target < arena.length ∧ edgeCount arena < resources.edgeSlots then
    some (arena.set source {old with epsilon := old.epsilon ++ [target]})
  else none

def appendTransition (resources : Resources) (arena : Arena) (source target : Nat)
    (label : CheckedSet) : Option Arena := do
  let old ← readState arena source
  if target < arena.length ∧ labelAdmitted label = true then
    if label.val.isEmpty then some arena
    else if edgeCount arena < resources.edgeSlots then
      some (arena.set source {old with transitions := old.transitions ++ [⟨label, target⟩]})
    else none
  else none

def StateValid (length : Nat) (state : State) : Prop :=
  (∀ target ∈ state.epsilon, target < length) ∧
  (∀ edge ∈ state.transitions, edge.target < length) ∧
  (∀ edge ∈ state.transitions, labelAdmitted edge.label = true)

theorem state_valid {resources arena} (wf : ArenaWF resources arena) {state} (member : state ∈ arena) :
    StateValid arena.length state :=
  ⟨wf.epsilonTargets state member, wf.labeledTargets state member, wf.labels state member⟩

theorem fresh_region_frame (arena : Arena) (added : Arena) (id : Nat) (before : id < arena.length) :
    readState (arena ++ added) id = readState arena id := by
  exact List.getElem?_append_left before

theorem allocate_contract (resources : Resources) (arena : Arena) (wf : ArenaWF resources arena)
    (room : arena.length < resources.stateSlots) (word : arena.length < resources.wordMax) :
    allocate resources arena = some (arena.length, arena ++ [blank]) ∧
    ArenaWF resources (arena ++ [blank]) ∧
    readState (arena ++ [blank]) arena.length = some blank ∧
    ∀ id < arena.length, readState (arena ++ [blank]) id = readState arena id := by
  have length : (arena ++ [blank]).length = arena.length + 1 := by simp
  have capacity : edgeCount (arena ++ [blank]) = edgeCount arena := by simp [edgeCount, blank]
  have valid : ∀ state ∈ arena ++ [blank], StateValid (arena ++ [blank]).length state := by
    intro state member
    rcases List.mem_append.mp member with old | new
    · have okay := state_valid wf old
      exact ⟨fun t ht => (okay.1 t ht).trans (by omega),
        fun e he => (okay.2.1 e he).trans (by omega), okay.2.2⟩
    · have same := List.mem_singleton.mp new
      simp [same, StateValid, blank]
  refine ⟨by simp [allocate, room, word], ?_, ?_, fresh_region_frame arena [blank]⟩
  · refine ⟨by omega, by omega, capacity ▸ wf.edgeSlots, ?_, ?_, ?_⟩
    · exact fun state member => (valid state member).1
    · exact fun state member => (valid state member).2.1
    · exact fun state member => (valid state member).2.2
  · simp [readState]

private theorem member_after_set {arena : Arena} {slot : Nat} {state replacement : State}
    (member : state ∈ arena.set slot replacement) : state = replacement ∨ state ∈ arena := by
  induction arena generalizing slot with
  | nil => simp at member
  | cons first rest ih =>
    cases slot with
    | zero =>
      simp at member ⊢
      exact member.imp_right Or.inr
    | succ slot =>
      change state ∈ first :: rest.set slot replacement at member
      simp only [List.mem_cons] at member ⊢
      rcases member with same | member
      · exact Or.inr (Or.inl same)
      · exact (ih member).imp_right Or.inr

private theorem one_more_edge (arena : Arena) (source : Nat) (old replacement : State)
    (read : readState arena source = some old)
    (more : replacement.epsilon.length + replacement.transitions.length =
      old.epsilon.length + old.transitions.length + 1) :
    edgeCount (arena.set source replacement) = edgeCount arena + 1 := by
  induction arena generalizing source with
  | nil => simp [readState] at read
  | cons first rest ih =>
    cases source with
    | zero =>
      have same : first = old := Option.some.inj read
      subst old
      change edgeCount (replacement :: rest) = _
      simp only [edgeCount, List.map_cons, List.sum_cons]
      omega
    | succ slot =>
      have tail : readState rest slot = some old := read
      have increased := ih slot tail
      change edgeCount (first :: rest.set slot replacement) = _
      simp only [edgeCount, List.map_cons, List.sum_cons] at increased ⊢
      omega

private theorem replace_contract (arena : Arena) (resources : Resources) (source : Nat)
    (old replacement : State) (wf : ArenaWF resources arena)
    (read : readState arena source = some old) (room : edgeCount arena < resources.edgeSlots)
    (valid : StateValid arena.length replacement)
    (more : replacement.epsilon.length + replacement.transitions.length =
      old.epsilon.length + old.transitions.length + 1) :
    ArenaWF resources (arena.set source replacement) ∧
    (arena.set source replacement).length = arena.length ∧
    readState (arena.set source replacement) source = some replacement ∧
    ∀ other ≠ source, readState (arena.set source replacement) other = readState arena other := by
  have length : (arena.set source replacement).length = arena.length := List.length_set
  have oldIndex : source < arena.length := by
    by_contra! outside
    rw [(invalid_read_rejected arena source outside).1] at read
    cases read
  have count := one_more_edge arena source old replacement read more
  have allValid : ∀ state ∈ arena.set source replacement, StateValid arena.length state := by
    intro state member
    rcases member_after_set member with rfl | oldMember
    · exact valid
    · exact state_valid wf oldMember
  refine ⟨⟨by simpa only [length] using wf.stateSlots, by simpa only [length] using wf.wordBound,
    by omega, ?_, ?_, ?_⟩, length, List.getElem?_set_self oldIndex, ?_⟩
  · simp only [length]; exact fun state member => (allValid state member).1
  · simp only [length]; exact fun state member => (allValid state member).2.1
  · exact fun state member => (allValid state member).2.2
  · intro other distinct
    exact List.getElem?_set_ne distinct.symm

theorem epsilon_contract (resources : Resources) (arena : Arena) (source target : Nat) (old : State)
    (wf : ArenaWF resources arena) (read : readState arena source = some old)
    (validTarget : target < arena.length) (room : edgeCount arena < resources.edgeSlots) :
    let updated := {old with epsilon := old.epsilon ++ [target]}
    let after := arena.set source updated
    appendEpsilon resources arena source target = some after ∧ ArenaWF resources after ∧
      after.length = arena.length ∧ readState after source = some updated ∧
      ∀ other ≠ source, readState after other = readState arena other := by
  dsimp only
  refine ⟨by simp [appendEpsilon, read, validTarget, room], ?_⟩
  have okay := state_valid wf (List.mem_of_getElem? (show arena[source]? = some old from read))
  apply replace_contract arena resources source old _ wf read room
  · refine ⟨?_, okay.2⟩
    intro value member
    rcases List.mem_append.mp member with oldValue | newValue
    · exact okay.1 value oldValue
    · simpa only [List.mem_singleton.mp newValue] using validTarget
  · simp; omega

/-- The exact successful state change and edge charge of the checked append. -/
theorem epsilon_effect {resources : Resources} {arena after : Arena} {source target : Nat}
    (linked : appendEpsilon resources arena source target = some after) :
    ∃ old, readState arena source = some old ∧ target < arena.length ∧
      after = arena.set source {old with epsilon := old.epsilon ++ [target]} ∧
      after.length = arena.length ∧ edgeCount after = edgeCount arena + 1 := by
  cases read : readState arena source with
  | none => simp [appendEpsilon, read] at linked
  | some old =>
    by_cases room : target < arena.length ∧ edgeCount arena < resources.edgeSlots
    · have changed : arena.set source {old with epsilon := old.epsilon ++ [target]} = after := by
        simpa [appendEpsilon, read, room] using linked
      refine ⟨old, rfl, room.1, changed.symm, ?_, ?_⟩
      · rw [← changed, List.length_set]
      · rw [← changed]
        apply one_more_edge arena source old _ read
        simp
        omega
    · simp [appendEpsilon, read, room] at linked

theorem empty_label_frame (resources : Resources) (arena : Arena) (source target : Nat)
    (old : State) (label : CheckedSet) (read : readState arena source = some old)
    (validTarget : target < arena.length) (empty : label.val = []) :
    appendTransition resources arena source target label = some arena := by
  simp [appendTransition, read, validTarget, labelAdmitted, empty]

theorem transition_contract (resources : Resources) (arena : Arena) (source target : Nat)
    (old : State) (label : CheckedSet) (wf : ArenaWF resources arena)
    (read : readState arena source = some old) (validTarget : target < arena.length)
    (labelValid : labelAdmitted label = true) (nonempty : label.val.isEmpty = false)
    (room : edgeCount arena < resources.edgeSlots) :
    let updated := {old with transitions := old.transitions ++ [⟨label, target⟩]}
    let after := arena.set source updated
    appendTransition resources arena source target label = some after ∧ ArenaWF resources after ∧
      after.length = arena.length ∧ readState after source = some updated ∧
      ∀ other ≠ source, readState after other = readState arena other := by
  dsimp only
  refine ⟨by simp [appendTransition, read, validTarget, labelValid, nonempty, room], ?_⟩
  have okay := state_valid wf (List.mem_of_getElem? (show arena[source]? = some old from read))
  apply replace_contract arena resources source old _ wf read room
  · refine ⟨okay.1, ?_, ?_⟩
    · intro edge member
      rcases List.mem_append.mp member with prior | later
      · exact okay.2.1 edge prior
      · obtain rfl := List.mem_singleton.mp later
        exact validTarget
    · intro edge member
      rcases List.mem_append.mp member with prior | later
      · exact okay.2.2 edge prior
      · obtain rfl := List.mem_singleton.mp later
        exact labelValid
  · simp [Nat.add_assoc]

namespace Controls

def limits : Resources := ⟨2, 2, 2 ^ 64 - 1⟩

theorem last_slot : allocate limits [blank] = some (1, [blank, blank]) := by decide +kernel
theorem no_slot : allocate limits [blank, blank] = none := by decide +kernel
theorem bad_target : appendEpsilon limits [blank] 0 1 = none := by decide +kernel
theorem repeated_epsilon : appendEpsilon limits [⟨[0], []⟩] 0 0 = some [⟨[0, 0], []⟩] := by decide +kernel
theorem no_edge_slot : appendEpsilon limits [⟨[0, 0], []⟩] 0 0 = none := by decide +kernel
theorem empty_label : appendTransition limits [⟨[0, 0], []⟩] 0 0 RustAstAdapter.emptySet =
    some [⟨[0, 0], []⟩] := by decide +kernel
theorem nonempty_label : appendTransition limits [blank] 0 0 RustNfaArena.Controls.crossingLabel =
    some [⟨[], [⟨RustNfaArena.Controls.crossingLabel, 0⟩]⟩] := by decide +kernel

end Controls

end RegexRel.RustNfaBuilderPrimitives
