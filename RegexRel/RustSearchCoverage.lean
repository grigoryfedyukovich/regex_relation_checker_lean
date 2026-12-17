module

public import RegexRel.RustSearchDriver

@[expose] public section

namespace RegexRel.RustSearchCoverage

open RustSearchMachine RustSearchStorage RustSearchWitness
open RustSearchInit (State)
open RustSearchExpand (Ready)
open RustSearchDriver (QueueImage)

def ReachableArena {query : Query} (profile : Profile query) (store : Store query) : Prop :=
  ∀ id node, nodeAt store id = some node →
    ∃ word, reconstruct store id = some word ∧ execute query profile word = some node.key ∧
      word.length ≤ id

theorem run_reachable {query : Query} (profile : Profile query) (cap : Nat)
    (state : State query) (ready : Ready profile cap state) : ReachableArena profile state.store := by
  intro id node selected
  have inside := (List.getElem?_eq_some_iff.mp selected).1
  obtain ⟨word, rebuilt, executes⟩ := reconstruct_path profile state.store ready.parents ready.edges id node selected
  obtain ⟨another, known, _, length⟩ := reconstruct_admitted state.store ready.parents id inside
  have same := Option.some.inj (rebuilt.symm.trans known)
  exact ⟨word, rebuilt, executes, same.symm ▸ length⟩

theorem extend_execution {query : Query} (profile : Profile query) (initial suffix : List Scalar) :
    execute query profile (initial ++ suffix) =
      (execute query profile initial).bind (fun key => advance profile key suffix) := by
  have glue (key : Key query) (headWord : List Scalar) :
      advance profile key (headWord ++ suffix) =
        (advance profile key headWord).bind (fun middle => advance profile middle suffix) := by
    induction headWord generalizing key with
    | nil => rfl
    | cons head tail ih => simp [advance, ih, Option.bind_assoc]
  simp [execute, glue, Option.bind_assoc]

theorem prefix_length_dominance {query : Query} (profile : Profile query)
    (retained alternative suffix : List Scalar) (a b : Key query)
    (found : execute query profile retained = some a) (competing : execute query profile alternative = some b)
    (validA : Valid query a) (validB : Valid query b)
    (same : meaning query a = meaning query b) (shorter : retained.length ≤ alternative.length) :
    execute query profile (retained ++ suffix) = execute query profile (alternative ++ suffix) ∧
      (retained ++ suffix).length ≤ (alternative ++ suffix).length := by
  have keyEq := (key_eq_iff_state_sets_eq query a b validA validB).mpr same
  refine ⟨?_, ?_⟩
  · rw [extend_execution, extend_execution, found, competing, keyEq]
  · simpa only [List.length_append] using Nat.add_le_add_right shorter suffix.length

def Location (popped : Nat) (current : Option Nat) (id : Nat) : Prop :=
  id < popped ∧ current ≠ some id

inductive Status where
  | expanded
  | queued
  | current (remainder : List Scalar)
  deriving DecidableEq

def classify (popped : Nat) (current : Option (Nat × List Scalar)) (id : Nat) : Status :=
  match current with
  | some (active, todo) =>
    if active = id then .current todo else if id < popped then .expanded else .queued
  | none => if id < popped then .expanded else .queued

theorem allocated_classification {query : Query} (state : State query) (popped id : Nat)
    (current : Option (Nat × List Scalar))
    (image : QueueImage state popped) (allocated : id < state.store.nodes.length)
    (currentEarlier : ∀ active todo, current = some (active, todo) → active < popped) :
    (classify popped current id = .queued ↔ id ∈ state.store.queue) ∧
    (classify popped current id = .expanded ↔ Location popped (current.map Prod.fst) id) ∧
    (∀ todo, classify popped current id = .current todo ↔ current = some (id, todo)) := by
  have pending : id ∈ state.store.queue ↔ popped ≤ id := by
    rw [image.2, List.mem_range'_1]
    omega
  cases current with
  | none => by_cases consumed : id < popped <;> simp [classify, Location, pending, consumed, Nat.not_le_of_gt, Nat.le_of_not_gt]
  | some data =>
    obtain ⟨active, todo⟩ := data
    have inside := currentEarlier active todo rfl
    by_cases same : active = id
    · subst active
      simp [classify, Location, pending, Nat.not_le_of_gt inside]
    · by_cases consumed : id < popped
      · simp [classify, same, consumed, pending, Location, Nat.not_le_of_gt consumed]
      · simp [classify, same, consumed, pending, Location, Nat.le_of_not_gt consumed]

def ShorterVisited {query : Query} (store : Store query) (target : Key query) (depth : Nat) : Prop :=
  ∃ id node word, nodeAt store id = some node ∧ node.key = target ∧
    reconstruct store id = some word ∧ word.length ≤ depth

def TracedSuccessor {query : Query} (profile : Profile query) (start : Key query) (letter : Scalar)
    (store : Store query) (depth : Nat) : Prop :=
  ∃ key, step query profile start letter = some key ∧ ShorterVisited store key (depth + 1)

def Frontier {query : Query} (profile : Profile query) (store : Store query) (popped : Nat)
    (current : Option (Nat × List Scalar)) : Prop :=
  ∀ id node word, nodeAt store id = some node → reconstruct store id = some word →
    ∀ labels, RustSearchExpand.outgoing query node.key = some labels →
      match classify popped current id with
      | .expanded => ∀ letter ∈ RustSearchExpand.representatives labels,
          TracedSuccessor profile node.key letter store word.length
      | .current suffix => ∃ done, RustSearchExpand.representatives labels = done ++ suffix ∧
          ∀ letter ∈ done, TracedSuccessor profile node.key letter store word.length
      | .queued => True

theorem frontier_current_suffix {query : Query} (profile : Profile query) (store : Store query)
    (popped id : Nat) (suffix : List Scalar) (node : Node query) (word : List Scalar)
    (frontier : Frontier profile store popped (some (id, suffix)))
    (selected : nodeAt store id = some node) (reconstructed : reconstruct store id = some word)
    (labels : List RustAstAdapter.CheckedSet) (extracted : RustSearchExpand.outgoing query node.key = some labels) :
    ∀ letter ∈ RustSearchExpand.representatives labels, letter ∈ suffix ∨
      TracedSuccessor profile node.key letter store word.length := by
  have covered := frontier id node word selected reconstructed labels extracted
  simp only [classify, ite_true] at covered
  obtain ⟨done, partition, traced⟩ := covered
  intro letter member
  rw [partition] at member
  rcases List.mem_append.mp member with finished | waiting
  · exact Or.inr (traced letter finished)
  · exact Or.inl waiting

theorem represented_prefix_transfers {query : Query} (profile : Profile query) (cap : Nat)
    (state : State query) (ready : Ready profile cap state) (key : Key query)
    (original suffix : List Scalar)
    (origin : execute query profile original = some key)
    (alternative : ShorterVisited state.store key original.length) :
    ∃ witness, witness.length ≤ original.length ∧
      execute query profile (witness ++ suffix) = execute query profile (original ++ suffix) := by
  obtain ⟨id, node, word, selected, equal, rebuilt, short⟩ := alternative
  obtain ⟨actual, reconstructed, runs, _⟩ := run_reachable profile cap state ready id node selected
  have chosen := Option.some.inj (rebuilt.symm.trans reconstructed)
  subst actual
  exact ⟨word, short, by rw [extend_execution, extend_execution, runs, origin, equal]⟩

open RustAstAdapter (CheckedSet)
open RustNfaArena (Nfa)

private theorem includes_rep (labels : List CheckedSet) (rep : Scalar)
    (found : rep.val ∈ RustNfaRepresentatives.representatives labels) :
    rep ∈ RustSearchExpand.representatives labels := by
  let member : {v // v ∈ RustNfaRepresentatives.representatives labels} := ⟨rep.val, found⟩
  exact List.mem_map.mpr ⟨member, List.mem_attach _ member, Subtype.ext rfl⟩

theorem representative_covers {query : Query} (profile : Profile query) (key : Key query)
    (valid : Valid query key) (labels : List CheckedSet)
    (collected : RustSearchExpand.outgoing query key = some labels) (letter : Scalar) :
    (∃ representative ∈ RustSearchExpand.representatives labels, representative.val ≤ letter.val ∧
      step query profile key representative = step query profile key letter) ∨
    step query profile key letter = some (dead query) := by
  cases query with
  | single nfa =>
    rcases RustNfaRepresentatives.successor_coverage profile.wellFormed profile.capacity
      profile.reserved key valid labels collected letter with ⟨rep, membership, lower, same⟩ | ⟨omitted, _⟩
    · exact Or.inl ⟨rep, includes_rep labels rep membership, lower, same⟩
    · exact Or.inr omitted
  | product kind left right =>
    obtain ⟨a, b⟩ := profile
    obtain ⟨first, second⟩ := key
    obtain ⟨leftRows, _, runsLeft, _⟩ := RustNfaOutgoing.outgoing_contract left first valid.1
    obtain ⟨rightRows, _, runsRight, _⟩ := RustNfaOutgoing.outgoing_contract right second valid.2
    let leftLabels := RustNfaOutgoing.labels leftRows
    let rightLabels := RustNfaOutgoing.labels rightRows
    have combined : RustSearchExpand.outgoing (.product kind left right) (first, second) = some (leftLabels ++ rightLabels) :=
      RustNfaOutgoing.product_order left right first second leftLabels rightLabels runsLeft runsRight
    have selected := Option.some.inj (collected.symm.trans combined)
    subst labels
    let labels := leftLabels ++ rightLabels
    by_cases hit : ∃ label ∈ labels, RustIntervals.test label.val letter = true
    · let sets := labels.map Subtype.val
      have well : ∀ is ∈ sets, RustIntervals.WellFormed is := by
        intro is inside
        obtain ⟨checked, _, rfl⟩ := List.mem_map.mp inside
        exact checked.property.1
      have separated : ∀ is ∈ sets, RustIntervals.Separated is := by
        intro is inside
        obtain ⟨checked, _, rfl⟩ := List.mem_map.mp inside
        exact checked.property.2
      obtain ⟨label, available, accepted⟩ := hit
      have someLabel : ∃ is ∈ sets, RustIntervals.test is letter = true :=
        ⟨label.val, List.mem_map_of_mem available, accepted⟩
      obtain ⟨rep, found, earlier, agrees⟩ := RustIntervals.representatives_complete sets letter well separated someLabel
      have candidate := (RustNfaRepresentatives.representatives_exact labels rep.val).mpr found
      have exactLeft : RustNfaStep.step left a.capacity first rep = RustNfaStep.step left a.capacity first letter := by
        apply RustNfaOutgoing.successor_respects_outgoing a.wellFormed a.capacity a.reserved first valid.1 leftLabels runsLeft
        intro observed member
        exact agrees observed.val (List.mem_map_of_mem (List.mem_append_left _ member))
      have exactRight : RustNfaStep.step right b.capacity second rep = RustNfaStep.step right b.capacity second letter := by
        apply RustNfaOutgoing.successor_respects_outgoing b.wellFormed b.capacity b.reserved second valid.2 rightLabels runsRight
        intro observed member
        exact agrees observed.val (List.mem_map_of_mem (List.mem_append_right _ member))
      exact Or.inl ⟨rep, includes_rep labels rep candidate, earlier, by simp [step, exactLeft, exactRight]⟩
    · have missLeft : ¬∃ label ∈ leftLabels, RustIntervals.test label.val letter = true :=
        fun ⟨label, there, yes⟩ => hit ⟨label, List.mem_append_left _ there, yes⟩
      have missRight : ¬∃ label ∈ rightLabels, RustIntervals.test label.val letter = true :=
        fun ⟨label, there, yes⟩ => hit ⟨label, List.mem_append_right _ there, yes⟩
      have firstDead := (RustNfaRepresentatives.omitted_class a.wellFormed a.capacity a.reserved
        first valid.1 leftLabels runsLeft letter missLeft).1
      have secondDead := (RustNfaRepresentatives.omitted_class b.wellFormed b.capacity b.reserved
        second valid.2 rightLabels runsRight letter missRight).1
      exact Or.inr (by simp [step, dead, firstDead, secondDead])

theorem dead_continuation {query : Query} (profile : Profile query) (suffix : List Scalar) :
    advance profile (dead query) suffix = some (dead query) ∧ queryBad query (dead query) = some false := by
  have deadFacts := dead_rejecting_absorbing query profile
  refine ⟨?_, deadFacts.1⟩
  induction suffix with
  | nil => rfl
  | cons letter later ih =>
    simp [advance, deadFacts.2 letter, ih]

theorem frontier_coverage {query : Query} (profile : Profile query) (store : Store query)
    (popped id : Nat) (suffix : List Scalar) (node : Node query) (word : List Scalar)
    (frontier : Frontier profile store popped (some (id, suffix)))
    (selected : nodeAt store id = some node) (reconstructed : reconstruct store id = some word)
    (valid : Valid query node.key) (labels : List CheckedSet)
    (extracted : RustSearchExpand.outgoing query node.key = some labels) (letter : Scalar) :
    (∃ representative ∈ suffix, step query profile node.key representative = step query profile node.key letter) ∨
      TracedSuccessor profile node.key letter store word.length ∨
      step query profile node.key letter = some (dead query) := by
  rcases representative_covers profile node.key valid labels extracted letter with ⟨rep, available, _, same⟩ | empty
  · rcases frontier_current_suffix profile store popped id suffix node word frontier selected reconstructed
      labels extracted rep available with pending | reached
    · exact Or.inl ⟨rep, pending, same⟩
    · exact Or.inr (Or.inl (by
        obtain ⟨next, executed, admitted⟩ := reached
        exact ⟨next, same ▸ executed, admitted⟩))
  · exact Or.inr (Or.inr empty)

theorem chain_walk {query : Query} {store : Store query} {id : Nat} {word : List Scalar}
    (chain : Chain store id word) :
    ∀ fuel suffix, id < fuel → walk store fuel id suffix = some (word ++ suffix) := by
  induction chain with
  | root read ended =>
    intro fuel suffix fits
    cases fuel with
    | zero => omega
    | succ fuel => simp [walk, read, ended]
  | @child id parent letter node prior read edge earlier path ih =>
    intro fuel suffix fits
    cases fuel with
    | zero => omega
    | succ fuel =>
      have recursive := ih fuel (letter :: suffix) (by omega)
      simp [walk, read, edge, earlier, recursive, List.append_assoc]

theorem chain_prefix {query : Query} {old new : Store query} {id : Nat} {word : List Scalar}
    (chain : Chain old id word)
    (preserves : ∀ id < old.nodes.length, nodeAt new id = nodeAt old id) :
    Chain new id word := by
  induction chain with
  | root read ended =>
    have fits := (List.getElem?_eq_some_iff.mp read).1
    exact .root ((preserves _ fits).trans read) ended
  | child read edge earlier path ih =>
    have fits := (List.getElem?_eq_some_iff.mp read).1
    exact .child ((preserves _ fits).trans read) edge earlier ih

theorem earlier_witness_preserved {query : Query} (old new : Store query) (id : Nat)
    (valid : ParentWF old) (inside : id < old.nodes.length)
    (larger : old.nodes.length ≤ new.nodes.length)
    (preserves : ∀ id < old.nodes.length, nodeAt new id = nodeAt old id) :
    reconstruct new id = reconstruct old id := by
  obtain ⟨word, rebuilt, chain, _⟩ := reconstruct_admitted old valid id inside
  rw [rebuilt]
  have ran := chain_walk (chain_prefix chain preserves) new.nodes.length [] (inside.trans_le larger)
  simpa only [reconstruct, List.append_nil] using ran

theorem new_child_witness {query : Query} (old new : Store query) (parent child : Nat)
    (node : Node query) (letter : Scalar) (word : List Scalar)
    (parents : ParentWF old) (prior : parent < old.nodes.length)
    (rebuilt : reconstruct old parent = some word)
    (previous : parent < child) (within : child < new.nodes.length)
    (found : nodeAt new child = some node) (edge : node.incoming = some (parent, letter))
    (preserves : ∀ id < old.nodes.length, nodeAt new id = nodeAt old id) :
    reconstruct new child = some (word ++ [letter]) := by
  obtain ⟨actual, selected, chain, _⟩ := reconstruct_admitted old parents parent prior
  have result := Option.some.inj (selected.symm.trans rebuilt)
  subst actual
  have extendedChain : Chain new child (word ++ [letter]) :=
    .child found edge previous (chain_prefix chain preserves)
  simpa only [reconstruct, List.append_nil] using chain_walk extendedChain new.nodes.length [] within

/-- Node IDs record FIFO insertion order, and reconstructed lengths are
nondecreasing in that order. -/
def DepthOrdered {query : Query} (store : Store query) : Prop :=
  ∀ i j left right, i ≤ j → reconstruct store i = some left →
    reconstruct store j = some right → left.length ≤ right.length

def DepthBound {query : Query} (store : Store query) (bound : Nat) : Prop :=
  ∀ id known, reconstruct store id = some known → known.length ≤ bound

theorem reconstructed_allocated {query : Query} (store : Store query) (id : Nat)
    (word : List Scalar) (rebuilt : reconstruct store id = some word) :
    id < store.nodes.length := by
  by_contra absent
  have noNode : nodeAt store id = none := by
    unfold nodeAt
    exact List.getElem?_eq_none (Nat.le_of_not_gt absent)
  unfold reconstruct at rebuilt
  cases size : store.nodes.length with
  | zero => simp [size, walk] at rebuilt
  | succ fuel => simp [size, walk, noNode] at rebuilt

theorem transfer_visited {query : Query} {before after : State query} {target : Key query} {depth : Nat}
    (parents : ParentWF before.store) (frame : RustSearchExpand.PrefixCells before after)
    (visited : ShorterVisited before.store target depth) :
    ShorterVisited after.store target depth := by
  obtain ⟨id, node, word, found, exactKey, rebuilt, shorter⟩ := visited
  have inside := (List.getElem?_eq_some_iff.mp found).1
  exact ⟨id, node, word, (frame.2 id inside).trans found, exactKey,
    (earlier_witness_preserved before.store after.store id parents inside frame.1 frame.2).trans rebuilt,
    shorter⟩

theorem transfer_traced {query : Query} {profile : Profile query} {before after : State query}
    {key : Key query} {letter : Scalar} {depth : Nat}
    (parents : ParentWF before.store) (frame : RustSearchExpand.PrefixCells before after)
    (traced : TracedSuccessor profile key letter before.store depth) :
    TracedSuccessor profile key letter after.store depth := by
  obtain ⟨target, selected, witness⟩ := traced
  exact ⟨target, selected, transfer_visited parents frame witness⟩

theorem append_depth {query : Query} (before after : State query) (word : List Scalar) (letter : Scalar)
    (parents : ParentWF before.store) (ordered : DepthOrdered before.store)
    (bound : DepthBound before.store (word.length + 1))
    (size : after.store.nodes.length = before.store.nodes.length + 1)
    (frame : RustSearchExpand.PrefixCells before after)
    (newWord : reconstruct after.store before.store.nodes.length = some (word ++ [letter])) :
    DepthOrdered after.store ∧ DepthBound after.store (word.length + 1) := by
  have existing (id : Nat) (prior : id < before.store.nodes.length) :=
    earlier_witness_preserved before.store after.store id parents prior frame.1 frame.2
  have within (id : Nat) (known : List Scalar) (rebuilt : reconstruct after.store id = some known) :
      id ≤ before.store.nodes.length := by
    have included := reconstructed_allocated after.store id known rebuilt
    omega
  have upper : DepthBound after.store (word.length + 1) := by
    intro id known rebuilt
    by_cases prior : id < before.store.nodes.length
    · exact bound id known ((existing id prior).symm.trans rebuilt)
    · have same : id = before.store.nodes.length := Nat.le_antisymm (within id known rebuilt) (Nat.le_of_not_gt prior)
      subst id
      have wordEq := Option.some.inj (rebuilt.symm.trans newWord)
      subst known
      simp
  refine ⟨?_, upper⟩
  intro i j left right sequence first second
  by_cases prior : j < before.store.nodes.length
  · exact ordered i j left right sequence ((existing i (sequence.trans_lt prior)).symm.trans first)
      ((existing j prior).symm.trans second)
  · have last : j = before.store.nodes.length := Nat.le_antisymm (within j right second) (Nat.le_of_not_gt prior)
    subst j
    have wordEq := Option.some.inj (second.symm.trans newWord)
    subst right
    simpa using upper i left first

def EdgePost {query : Query} (profile : Profile query) (cap : Nat)
    (before : State query) (current : Node query) (word : List Scalar) (letter : Scalar) :
    RustSearchSuccessor.Attempt query → Prop
  | .duplicate after | .queued _ after =>
      Ready profile cap after ∧ DepthOrdered after.store ∧ DepthBound after.store (word.length + 1) ∧
        TracedSuccessor profile current.key letter after.store word.length ∧ RustSearchExpand.PrefixCells before after
  | .limit after => ∃ key, step query profile current.key letter = some key ∧
      StoreWF (forCap cap) after.store (some key) ∧ after.store.nodes = before.store.nodes ∧
      after.store.queue = before.store.queue

/-- Both continuing branches of the actual successor operation discharge
the completed representative. The depth hypothesis is needed only when a
duplicate refers to a key that was already allocated. -/
theorem actual_attempt_covered {query : Query} (profile : Profile query) (cap parent : Nat)
    (before : State query) (current : Node query) (word : List Scalar) (letter : Scalar)
    (ready : Ready profile cap before) (selected : nodeAt before.store parent = some current)
    (witness : reconstruct before.store parent = some word)
    (ordered : DepthOrdered before.store) (window : DepthBound before.store (word.length + 1)) :
    ∃ result, RustSearchSuccessor.attempt profile cap before parent letter = some result ∧
      EdgePost profile cap before current word letter result := by
  obtain ⟨key, computed, _, _, duplicate, reachesCap, room⟩ :=
    RustSearchSuccessor.successor_contract profile cap (before.generated + 1) before parent current letter
      ready.store ready.parents ready.edges selected ready.counts ready.queue (Nat.lt_succ_self _)
  have selectedBound := (List.getElem?_eq_some_iff.mp selected).1
  by_cases seen : key ∈ before.store.visited
  · let after := {before with generated := before.generated + 1}
    have found := (ready.store.synchronized key).mp seen
    have allocated : key ∈ allocatedKeys before.store := by
      simpa using found
    obtain ⟨old, part, exactKey⟩ := List.mem_map.mp allocated
    obtain ⟨id, read⟩ := List.getElem?_of_mem part
    have inside := (List.getElem?_eq_some_iff.mp read).1
    obtain ⟨word, rebuilt, _, _⟩ := reconstruct_admitted before.store ready.parents id inside
    exact ⟨.duplicate after, duplicate seen,
      ⟨ready.store, ready.parents, ready.edges, ready.counts, ready.queue⟩, ordered, window,
      ⟨key, computed, id, old, word, read, exactKey, rebuilt, window id word rebuilt⟩,
      Nat.le_refl _, fun _ _ => rfl⟩
  · by_cases full : cap ≤ before.store.nodes.length
    · obtain ⟨after, ran, pending, exactNodes, exactQueue, _⟩ := reachesCap seen full
      exact ⟨.limit after, ran, key, computed, pending, exactNodes, exactQueue⟩
    · obtain ⟨after, ran, store, parents, edges, fresh, prior, size, visited, queue, _, _⟩ := room seen (Nat.lt_of_not_ge full)
      let child : Node query := ⟨key, some (parent, letter)⟩
      have newID : before.store.nodes.length < after.store.nodes.length := by rw [size]; omega
      have exactChild := new_child_witness before.store after.store parent before.store.nodes.length
        child letter word ready.parents selectedBound witness selectedBound newID fresh rfl prior
      have frame : RustSearchExpand.PrefixCells before after := ⟨newID.le, prior⟩
      have depth := append_depth before after word letter ready.parents ordered window size frame exactChild
      have counts : after.store.visited.length = after.store.nodes.length := by
        rw [visited, size, List.length_append, ready.counts]
        rfl
      have queueFits : after.store.queue.length ≤ after.store.nodes.length := by
        rw [queue, size, List.length_append]
        exact Nat.add_le_add_right ready.queue 1
      exact ⟨.queued before.store.nodes.length after, ran,
        ⟨store, parents, edges, counts, queueFits⟩, depth.1, depth.2,
        ⟨key, computed, before.store.nodes.length, child, word ++ [letter], fresh, rfl, exactChild, by simp⟩,
        frame⟩

def ExpandedBefore {query : Query} (profile : Profile query) (store : Store query)
    (parent : Nat) : Prop :=
  ∀ id node word, id < parent → nodeAt store id = some node → reconstruct store id = some word →
    ∀ labels, RustSearchExpand.outgoing query node.key = some labels →
      ∀ letter ∈ RustSearchExpand.representatives labels,
        TracedSuccessor profile node.key letter store word.length

structure Active {query : Query} (profile : Profile query) (cap parent : Nat)
    (state : State query) (current : Node query) (word : List Scalar) : Prop where
  ready : Ready profile cap state
  ordered : DepthOrdered state.store
  bounded : DepthBound state.store (word.length + 1)
  node : nodeAt state.store parent = some current
  witness : reconstruct state.store parent = some word

theorem Active.afterEdge {query : Query} {profile : Profile query} {cap parent : Nat}
    {before after : State query} {node : Node query} {word : List Scalar}
    (active : Active profile cap parent before node word) (ready : Ready profile cap after)
    (ordered : DepthOrdered after.store) (bounded : DepthBound after.store (word.length + 1))
    (frame : RustSearchExpand.PrefixCells before after) :
    Active profile cap parent after node word := by
  have oldID := (List.getElem?_eq_some_iff.mp active.node).1
  exact ⟨ready, ordered, bounded, (frame.2 parent oldID).trans active.node,
    (earlier_witness_preserved before.store after.store parent active.ready.parents oldID frame.1 frame.2).trans
      active.witness⟩

def Marked {query : Query} (profile : Profile query) (store : Store query)
    (node : Node query) (word letters : List Scalar) : Prop :=
  ∀ letter ∈ letters, TracedSuccessor profile node.key letter store word.length

def ScanProof {query : Query} (profile : Profile query) (cap parent : Nat)
    (start : State query) (node : Node query) (word letters : List Scalar) :
    RustSearchExpand.Result query → Prop
  | .complete after =>
    Active profile cap parent after node word ∧ RustSearchExpand.PrefixCells start after ∧
      Marked profile after.store node word letters
  | .timeout after waiting =>
    Active profile cap parent after node word ∧ RustSearchExpand.PrefixCells start after ∧
      ∃ done, letters = done ++ waiting ∧ Marked profile after.store node word done
  | .limit after suffix =>
    ∃ done stopped pending,
      letters = done ++ stopped :: suffix ∧ RustSearchExpand.PrefixCells start after ∧
        Marked profile after.store node word done ∧
        step query profile node.key stopped = some pending ∧
        StoreWF (forCap cap) after.store (some pending)

private theorem scan_prepend {query : Query} {profile : Profile query} {cap parent : Nat}
    {before middle : State query} {node : Node query} {word later : List Scalar} {letter : Scalar}
    {result : RustSearchExpand.Result query}
    (mid : Active profile cap parent middle node word)
    (frame : RustSearchExpand.PrefixCells before middle)
    (traced : TracedSuccessor profile node.key letter middle.store word.length)
    (remaining : ScanProof profile cap parent middle node word later result) :
    ScanProof profile cap parent before node word (letter :: later) result := by
  have prepend {last : State query} {done : List Scalar}
      (extended : RustSearchExpand.PrefixCells middle last)
      (well : Marked profile last.store node word done) :
      Marked profile last.store node word (letter :: done) := by
    intro scalar member
    rcases List.mem_cons.mp member with rfl | inDone
    · exact transfer_traced mid.ready.parents extended traced
    · exact well scalar inDone
  cases result with
  | complete after =>
    obtain ⟨final, extended, well⟩ := remaining
    exact ⟨final, frame.trans extended, prepend extended well⟩
  | timeout after waiting =>
    obtain ⟨final, extended, done, equal, well⟩ := remaining
    exact ⟨final, frame.trans extended, letter :: done, congrArg (letter :: ·) equal, prepend extended well⟩
  | limit after suffix =>
    obtain ⟨done, stopped, pending, equal, extended, well, edge, store⟩ := remaining
    exact ⟨letter :: done, stopped, pending, congrArg (letter :: ·) equal, frame.trans extended,
      prepend extended well, edge, store⟩

theorem scan_certified {query : Query} {profile : Profile query} {cap parent deadline : Nat}
    {clock : RustSearchExpand.ObservationSupply} {before : State query} {letters : List Scalar}
    {result : RustSearchExpand.Result query}
    (execution : RustSearchExpand.PrefixTrace profile cap parent deadline clock before letters result)
    (node : Node query) (word : List Scalar)
    (active : Active profile cap parent before node word) :
    ScanProof profile cap parent before node word letters result := by
  induction execution with
  | done state =>
    exact ⟨active, ⟨Nat.le_refl _, fun _ _ => rfl⟩, by simp [Marked]⟩
  | timeout state letter later _ =>
    have polled : Active profile cap parent (RustSearchExpand.poll state) node word :=
      ⟨⟨active.ready.store, active.ready.parents, active.ready.edges, active.ready.counts, active.ready.queue⟩,
        active.ordered, active.bounded, active.node, active.witness⟩
    exact ⟨polled, ⟨Nat.le_refl _, fun _ _ => rfl⟩, [], rfl, by simp [Marked]⟩
  | @limit before after letter later _ ran =>
    have pollReady : Ready profile cap (RustSearchExpand.poll before) :=
      ⟨active.ready.store, active.ready.parents, active.ready.edges, active.ready.counts, active.ready.queue⟩
    obtain ⟨found, attempt, post⟩ := actual_attempt_covered profile cap parent _ node word letter
      pollReady active.node active.witness active.ordered active.bounded
    have same := Option.some.inj (attempt.symm.trans ran)
    subst found
    obtain ⟨pending, edge, store, nodes, _⟩ := post
    have frame : RustSearchExpand.PrefixCells before after := by
      constructor
      · simp [nodes, RustSearchExpand.poll]
      · intro id _
        unfold nodeAt
        rw [nodes]
        rfl
    exact ⟨[], letter, pending, rfl, frame, by simp [Marked], edge, store⟩
  | @duplicate before middle letter later result _ ran _ ih =>
    have pollReady : Ready profile cap (RustSearchExpand.poll before) :=
      ⟨active.ready.store, active.ready.parents, active.ready.edges, active.ready.counts, active.ready.queue⟩
    obtain ⟨found, attempt, post⟩ := actual_attempt_covered profile cap parent _ node word letter
      pollReady active.node active.witness active.ordered active.bounded
    have same := Option.some.inj (attempt.symm.trans ran)
    subst found
    obtain ⟨ready, ordered, bounded, covered, frame⟩ := post
    have mid := active.afterEdge ready ordered bounded frame
    exact scan_prepend mid frame covered (ih mid)
  | @enqueue before middle letter later result id _ ran _ ih =>
    have pollReady : Ready profile cap (RustSearchExpand.poll before) :=
      ⟨active.ready.store, active.ready.parents, active.ready.edges, active.ready.counts, active.ready.queue⟩
    obtain ⟨found, attempt, post⟩ := actual_attempt_covered profile cap parent _ node word letter
      pollReady active.node active.witness active.ordered active.bounded
    have same := Option.some.inj (attempt.symm.trans ran)
    subst found
    obtain ⟨ready, ordered, bounded, covered, frame⟩ := post
    have mid := active.afterEdge ready ordered bounded frame
    exact scan_prepend mid frame covered (ih mid)

theorem earlier_expansions_transfer {query : Query} {profile : Profile query} {before after : State query}
    {parent : Nat}
    (inside : parent ≤ before.store.nodes.length)
    (parents : ParentWF before.store)
    (frame : RustSearchExpand.PrefixCells before after)
    (done : ExpandedBefore profile before.store parent) :
    ExpandedBefore profile after.store parent := by
  intro id node word earlier found rebuilt labels outgoing letter member
  have old := earlier.trans_le inside
  have selected := (frame.2 id old).symm.trans found
  have reconstructed := (earlier_witness_preserved before.store after.store id parents old frame.1 frame.2).symm.trans rebuilt
  exact transfer_traced parents frame (done id node word earlier selected reconstructed labels outgoing letter member)

theorem finished_expansion {query : Query} {profile : Profile query} {cap parent : Nat}
    {after : State query} {node : Node query} {word : List Scalar}
    (active : Active profile cap parent after node word)
    (earlier : ExpandedBefore profile after.store parent)
    (labels : List RustAstAdapter.CheckedSet)
    (outgoing : RustSearchExpand.outgoing query node.key = some labels)
    (marked : Marked profile after.store node word (RustSearchExpand.representatives labels)) :
    ExpandedBefore profile after.store (parent + 1) := by
  intro id entry known inside read witness rightLabels emitted
  by_cases prior : id < parent
  · exact earlier id entry known prior read witness rightLabels emitted
  · have atHead : id = parent := by omega
    subst id
    have entryEq := Option.some.inj (active.node.symm.trans read)
    have wordEq := Option.some.inj (active.witness.symm.trans witness)
    subst entry known
    have labelEq := Option.some.inj (outgoing.symm.trans emitted)
    subst rightLabels
    exact marked

def NextLayer {query : Query} (store : Store query) (next : Nat) : Prop :=
  ∀ word, reconstruct store next = some word → DepthBound store (word.length + 1)

theorem head_cells {query : Query} {profile : Profile query} {cap next : Nat}
    {before active : State query}
    (visit : RustSearchDriver.HeadVisit profile cap next before active) :
    active.store.nodes.length = before.store.nodes.length ∧ RustSearchExpand.PrefixCells before active := by
  rw [visit.popped]
  exact ⟨rfl, le_refl _, fun _ _ => rfl⟩

theorem head_preserves_depth {query : Query} {profile : Profile query} {cap next : Nat}
    {before active : State query} (visit : RustSearchDriver.HeadVisit profile cap next before active)
    (ordered : DepthOrdered before.store) : DepthOrdered active.store := by
  obtain ⟨size, frame⟩ := head_cells visit
  intro i j left right sequence first last
  have leftFits := reconstructed_allocated active.store i left first
  have rightFits := reconstructed_allocated active.store j right last
  rw [size] at leftFits rightFits
  have leftSame := earlier_witness_preserved before.store active.store i visit.beforeReady.parents
    leftFits frame.1 frame.2
  have rightSame := earlier_witness_preserved before.store active.store j visit.beforeReady.parents
    rightFits frame.1 frame.2
  exact ordered i j left right sequence (leftSame.symm.trans first) (rightSame.symm.trans last)

theorem head_preserves_expanded {query : Query} {profile : Profile query} {cap next : Nat}
    {before active : State query} (visit : RustSearchDriver.HeadVisit profile cap next before active)
    (earlier : ExpandedBefore profile before.store next) :
    ExpandedBefore profile active.store next :=
  earlier_expansions_transfer (Nat.le_of_lt visit.present) visit.beforeReady.parents (head_cells visit).2 earlier

theorem active_after_pop {query : Query} {profile : Profile query} {cap next : Nat}
    {before active : State query} {node : Node query}
    (visit : RustSearchDriver.HeadVisit profile cap next before active)
    (ordered : DepthOrdered before.store) (layer : NextLayer before.store next)
    (read : nodeAt active.store next = some node) :
    ∃ word, Active profile cap next active node word := by
  have parents := visit.ready.parents
  obtain ⟨size, frame⟩ := head_cells visit
  have inside := (List.getElem?_eq_some_iff.mp read).1
  obtain ⟨word, found, _, _⟩ := reconstruct_admitted active.store parents next inside
  have keeps (id : Nat) (prior : id < before.store.nodes.length) :=
    earlier_witness_preserved before.store active.store id visit.beforeReady.parents prior frame.1 frame.2
  have priorBound := layer word ((keeps next visit.present).symm.trans found)
  refine ⟨word, visit.ready, head_preserves_depth visit ordered, ?_, read, found⟩
  intro id known rebuilt
  have prior := reconstructed_allocated active.store id known rebuilt
  rw [size] at prior
  exact priorBound id known ((keeps id prior).symm.trans rebuilt)

theorem next_layer_after_scan {query : Query} {profile : Profile query} {cap next : Nat}
    {state : State query} {node : Node query} {word : List Scalar}
    (active : Active profile cap next state node word) :
    NextLayer state.store (next + 1) := by
  intro following found id known rebuilt
  have depth := active.ordered next (next + 1) word following (Nat.le_succ _) active.witness found
  exact (active.bounded id known rebuilt).trans (Nat.add_le_add_right depth 1)

theorem closed_frontier {query : Query} {profile : Profile query} {state : State query} {next : Nat}
    (done : ExpandedBefore profile state.store next) :
    Frontier profile state.store next none := by
  intro id node word read rebuilt labels outgoing
  by_cases earlier : id < next
  · simpa [classify, earlier] using done id node word earlier read rebuilt labels outgoing
  · simp [classify, earlier]

private theorem partial_frontier {query : Query} {profile : Profile query} {state : State query}
    {next : Nat} {waiting : List Scalar} {node : Node query} {word : List Scalar}
    (earlier : ExpandedBefore profile state.store next)
    (readHead : nodeAt state.store next = some node)
    (wordHead : reconstruct state.store next = some word)
    (labels : List RustAstAdapter.CheckedSet)
    (outgoingHead : RustSearchExpand.outgoing query node.key = some labels)
    (done : List Scalar)
    (remaining : RustSearchExpand.representatives labels = done ++ waiting)
    (covered : Marked profile state.store node word done) :
    Frontier profile state.store (next + 1) (some (next, waiting)) := by
  intro id entry known read rebuilt extracted outgoing
  by_cases head : next = id
  · subst id
    have nodeEq := Option.some.inj (readHead.symm.trans read)
    have wordEq := Option.some.inj (wordHead.symm.trans rebuilt)
    subst entry known
    have labelEq := Option.some.inj (outgoingHead.symm.trans outgoing)
    subst extracted
    simpa only [classify, ite_true] using Exists.intro done (And.intro remaining covered)
  · by_cases prior : id < next
    · have consumed : id < next + 1 := by omega
      simpa [classify, head, consumed] using earlier id entry known prior read rebuilt extracted outgoing
    · have queued : ¬ id < next + 1 := by omega
      simp [classify, head, queued]

def ReportCoverage {query : Query} (profile : Profile query) (cap : Nat)
    (report : RustSearchDriver.Report query) : Prop :=
  match report.reason with
  | .exhausted =>
    DepthOrdered report.after.store ∧ ReachableArena profile report.after.store ∧
      Frontier profile report.after.store report.after.store.nodes.length none
  | .timeoutHead id =>
    DepthOrdered report.after.store ∧ ReachableArena profile report.after.store ∧
      ExpandedBefore profile report.after.store id ∧
      QueueImage report.after (id + 1)
  | .found word =>
    ∃ key, execute query profile word = some key ∧ semanticBad query profile (meaning query key) = true
  | .timeoutExpansion id waiting =>
    DepthOrdered report.after.store ∧ ReachableArena profile report.after.store ∧
      Frontier profile report.after.store (id + 1) (some (id, waiting))
  | .stateLimit id waiting =>
    ∃ letter pending node word, nodeAt report.after.store id = some node ∧
      reconstruct report.after.store id = some word ∧
      Frontier profile report.after.store (id + 1) (some (id, letter :: waiting)) ∧
      step query profile node.key letter = some pending ∧ StoreWF (forCap cap) report.after.store (some pending)

theorem driver_coverage {query : Query} {profile : Profile query} {cap deadline : Nat}
    {clock : RustSearchExpand.ObservationSupply} {before : State query} {next : Nat}
    {report : RustSearchDriver.Report query}
    (trace : RustSearchDriver.DriverTrace profile cap deadline clock before next report)
    (ordered : DepthOrdered before.store) (layer : NextLayer before.store next)
    (earlier : ExpandedBefore profile before.store next) :
    ReportCoverage profile cap report := by
  induction trace with
  | exhausted before next ready queue empty =>
    have size : next = before.store.nodes.length := by
      have length := congrArg List.length (empty.symm.trans queue.2)
      simp at length
      have inside := queue.1
      omega
    exact ⟨ordered, run_reachable profile cap before ready, size ▸ closed_frontier earlier⟩
  | headTimeout visit expired =>
    exact ⟨head_preserves_depth visit ordered, run_reachable profile cap _ visit.ready,
      head_preserves_expanded visit earlier, visit.image⟩
  | found visit fetched reconstructed bad =>
    obtain ⟨someWord, rebuilt, ran, _⟩ := run_reachable profile cap _ visit.ready _ _ fetched
    have same := Option.some.inj (rebuilt.symm.trans reconstructed)
    subst someWord
    exact ⟨_, ran, bad⟩
  | @expansionTimeout before active after next waiting node labels visit read outgoing scan =>
    obtain ⟨word, started⟩ := active_after_pop visit ordered layer read
    obtain ⟨last, frame, done, remaining, marked⟩ := scan_certified scan node word started
    have prior := head_preserves_expanded visit earlier
    have covered := earlier_expansions_transfer (Nat.le_of_lt (List.getElem?_eq_some_iff.mp read).1)
      visit.ready.parents frame prior
    exact ⟨last.ordered, run_reachable profile cap after last.ready,
      partial_frontier covered last.node last.witness labels outgoing done remaining marked⟩
  | @stateLimit before active after next waiting node labels visit read outgoing scan =>
    obtain ⟨word, started⟩ := active_after_pop visit ordered layer read
    obtain ⟨done, stopped, pending, remaining, frame, marked, edge, store⟩ := scan_certified scan node word started
    have prior := head_preserves_expanded visit earlier
    have covered := earlier_expansions_transfer (Nat.le_of_lt (List.getElem?_eq_some_iff.mp read).1)
      visit.ready.parents frame prior
    have inside := (List.getElem?_eq_some_iff.mp read).1
    have lastNode := (frame.2 next inside).trans read
    have lastWord := (earlier_witness_preserved active.store after.store next visit.ready.parents
      inside frame.1 frame.2).trans started.witness
    exact ⟨stopped, pending, node, word, lastNode, lastWord,
      partial_frontier covered lastNode lastWord labels outgoing done remaining marked, edge, store⟩
  | @advance before active after next report node labels visit read _ outgoing scan rest ih =>
    obtain ⟨word, started⟩ := active_after_pop visit ordered layer read
    obtain ⟨last, frame, marked⟩ := scan_certified scan node word started
    have prior := head_preserves_expanded visit earlier
    have covered := earlier_expansions_transfer (Nat.le_of_lt (List.getElem?_eq_some_iff.mp read).1)
      visit.ready.parents frame prior
    exact ih last.ordered (next_layer_after_scan last) (finished_expansion last covered labels outgoing marked)

theorem covered_run {query : Query} (profile : Profile query) (cap deadline fanout wordLimit : Nat)
    (clock : RustSearchExpand.ObservationSupply) (positive : 0 < cap)
    (arithmetic : cap * fanout ≤ wordLimit)
    (bounds : ∀ key labels, Valid query key → RustSearchExpand.outgoing query key = some labels →
      2 + 2 * RustNfaOutgoing.intervals labels ≤ fanout) :
    ∃ report, RustSearchDriver.run profile cap deadline clock = some report ∧
      RustSearchDriver.StoreSafe profile cap report ∧ ReportCoverage profile cap report := by
  obtain ⟨report, initial, executed, safe, ⟨key, starts⟩, trace⟩ :=
    RustSearchDriver.run_with_trace profile cap deadline fanout wordLimit clock positive arithmetic bounds
  have root (id : Nat) (word : List Scalar) (ran : reconstruct initial.store id = some word) : word = [] := by
    rw [starts] at ran
    have index := reconstructed_allocated _ id word ran
    have zero : id = 0 := by simpa [RustSearchInit.rootStore] using index
    subst id
    simpa [reconstruct, RustSearchInit.rootStore, walk, nodeAt] using ran.symm
  refine ⟨report, executed, safe, driver_coverage trace ?_ ?_ ?_⟩
  · intro i j a b _ first last
    rw [root i a first, root j b last]
  · intro word _ id known rebuilt
    rw [root id known rebuilt]
    exact Nat.zero_le _
  · intro id node word inside
    omega

end RegexRel.RustSearchCoverage
