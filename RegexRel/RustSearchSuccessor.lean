module

public import RegexRel.RustSearchInit

@[expose] public section

namespace RegexRel.RustSearchSuccessor

open RustSearchMachine RustSearchStorage
open RustSearchWitness (ParentWF EdgesExact)
open RustSearchInit (State)

inductive Attempt (query : Query) where
  | duplicate (after : State query)
  | queued (id : Nat) (after : State query)
  | limit (after : State query)

/-- The deadline poll has already succeeded when this operation starts. -/
def attempt {query : Query} (profile : Profile query) (cap : Nat) (before : State query)
    (parent : Nat) (letter : Scalar) : Option (Attempt query) := do
  let advanced := {before with generated := before.generated + 1}
  let current ← nodeAt before.store parent
  let key ← step query profile current.key letter
  let (fresh, visited) ← visitedInsert (forCap cap) before.store key
  if fresh then
    if cap ≤ visited.nodes.length then
      pure (.limit {advanced with store := visited})
    else
      let (id, allocated) ← nodeAppend (forCap cap) visited ⟨key, some (parent, letter)⟩
      let pending ← queuePush (forCap cap) allocated id
      pure (.queued id {advanced with store := pending})
  else
    pure (.duplicate advanced)

private theorem node_valid {query : Query} (store : Store query) (cap id : Nat)
    (ready : StoreWF (forCap cap) store none) (node : Node query)
    (selected : nodeAt store id = some node) : Valid query node.key := by
  have here : node ∈ store.nodes := List.mem_of_getElem? selected
  exact ready.admitted node.key ((ready.synchronized node.key).mpr
    (Or.inl (List.mem_map_of_mem here)))

private theorem push_wf {query : Query} (store : Store query) (cap id : Nat)
    (room : store.queue.length < cap) (existsNode : id < store.nodes.length)
    (ready : StoreWF (forCap cap) store none) :
    StoreWF (forCap cap) {store with queue := store.queue ++ [id]} none := by
  refine ⟨ready.nodesFit, ready.keysFit, ?_, ready.uniqueNodes, ready.uniqueKeys,
    ready.admitted, ?_, ready.synchronized, ready.pendingNew⟩
  · change (store.queue ++ [id]).length ≤ cap
    simp
    omega
  · intro candidate queued
    rcases List.mem_append.mp queued with old | added
    · exact ready.queued _ old
    · have equal : candidate = id := by simpa using added
      exact equal.symm ▸ existsNode

private theorem appended_edges {query : Query} (profile : Profile query)
    (before after : Store query) (parent : Nat) (letter : Scalar) (old : Node query) (key : Key query)
    (parents : ParentWF before) (edges : EdgesExact query profile before)
    (selected : nodeAt before parent = some old) (computed : step query profile old.key letter = some key)
    (size : after.nodes.length = before.nodes.length + 1)
    (fresh : nodeAt after before.nodes.length = some ⟨key, some (parent, letter)⟩)
    (prefixCells : ∀ id < before.nodes.length, nodeAt after id = nodeAt before id) :
    ParentWF after ∧ EdgesExact query profile after := by
  have earlier : parent < before.nodes.length := by
    by_contra absent
    have missing := (invalid_id_rejected before parent).mpr (by omega)
    rw [missing] at selected
    cases selected
  have inspect (id : Nat) (node : Node query) (read : nodeAt after id = some node) :
      id < before.nodes.length ∨
        (id = before.nodes.length ∧ node = ⟨key, some (parent, letter)⟩) := by
    by_cases inside : id < before.nodes.length
    · exact Or.inl inside
    · have bound : id < after.nodes.length := by
        by_contra missing
        rw [(invalid_id_rejected after id).mpr (by omega)] at read
        cases read
      have edge : id = before.nodes.length := by omega
      rw [edge, fresh] at read
      exact Or.inr ⟨edge, (Option.some.inj read).symm⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro node found
    have rootBound : 0 < before.nodes.length := by omega
    exact parents.root node ((prefixCells 0 rootBound).symm.trans found)
  · intro id node nonzero found
    rcases inspect id node found with inside | ⟨rfl, rfl⟩
    · exact parents.child id node nonzero ((prefixCells id inside).symm.trans found)
    · exact ⟨parent, letter, rfl, earlier⟩
  · intro node found
    have rootBound : 0 < before.nodes.length := by omega
    exact edges.initialized node ((prefixCells 0 rootBound).symm.trans found)
  · intro id node previous input found recorded
    rcases inspect id node found with inside | ⟨rfl, rfl⟩
    · obtain ⟨previousNode, previousFound, agrees⟩ :=
        edges.connected id node previous input ((prefixCells id inside).symm.trans found) recorded
      have oldBound : previous < before.nodes.length := by
        by_contra absent
        rw [(invalid_id_rejected before previous).mpr (by omega)] at previousFound
        cases previousFound
      exact ⟨previousNode, (prefixCells previous oldBound).trans previousFound, agrees⟩
    · obtain ⟨sameParent, sameInput⟩ := Prod.mk.inj (Option.some.inj recorded)
      subst previous input
      exact ⟨old, (prefixCells parent earlier).trans selected, computed⟩

theorem successor_contract {query : Query} (profile : Profile query) (cap wordLimit : Nat)
    (before : State query) (parent : Nat) (current : Node query) (letter : Scalar)
    (ready : StoreWF (forCap cap) before.store none)
    (parents : ParentWF before.store) (edges : EdgesExact query profile before.store)
    (selected : nodeAt before.store parent = some current)
    (keys : before.store.visited.length = before.store.nodes.length)
    (queue : before.store.queue.length ≤ before.store.nodes.length)
    (counterRoom : before.generated < wordLimit) :
    ∃ key, step query profile current.key letter = some key ∧
      meaning query key = semanticStep query profile (meaning query current.key) letter ∧
      before.generated + 1 ≤ wordLimit ∧
      (key ∈ before.store.visited →
        attempt profile cap before parent letter = some (.duplicate {before with generated := before.generated + 1})) ∧
      (key ∉ before.store.visited → cap ≤ before.store.nodes.length →
        ∃ after, attempt profile cap before parent letter = some (.limit after) ∧
          StoreWF (forCap cap) after.store (some key) ∧ after.store.nodes = before.store.nodes ∧
          after.store.queue = before.store.queue ∧ after.store.visited = before.store.visited ++ [key] ∧
          after.generated = before.generated + 1 ∧ after.observations = before.observations) ∧
      (key ∉ before.store.visited → before.store.nodes.length < cap →
        ∃ after, attempt profile cap before parent letter = some (.queued before.store.nodes.length after) ∧
          StoreWF (forCap cap) after.store none ∧ ParentWF after.store ∧ EdgesExact query profile after.store ∧
          nodeAt after.store before.store.nodes.length = some ⟨key, some (parent, letter)⟩ ∧
          (∀ id < before.store.nodes.length, nodeAt after.store id = nodeAt before.store id) ∧
          after.store.nodes.length = before.store.nodes.length + 1 ∧
          after.store.visited = before.store.visited ++ [key] ∧
          after.store.queue = before.store.queue ++ [before.store.nodes.length] ∧
          after.generated = before.generated + 1 ∧ after.observations = before.observations) := by
  obtain ⟨key, computed, valid, meaning⟩ :=
    key_step_correct query profile current.key (node_valid before.store cap parent ready current selected) letter
  have visitedRoom : before.store.visited.length < (forCap cap).visited := by
    have nodesFit : before.store.nodes.length ≤ cap := ready.nodesFit
    change before.store.visited.length < cap + 1
    omega
  let advanced := {before with generated := before.generated + 1}
  let visited := {before.store with visited := before.store.visited ++ [key]}
  let node : Node query := ⟨key, some (parent, letter)⟩
  refine ⟨key, computed, meaning, by omega, ?_, ?_, ?_⟩
  · intro duplicate
    have inserted := (visited_insert_contract (forCap cap) before.store key).1 duplicate
    simp [attempt, selected, computed, inserted]
  · intro unseen atCap
    obtain ⟨pending, ran, wf⟩ := inserted_pending (forCap cap) before.store key ready valid unseen visitedRoom
    have insert := (visited_insert_contract (forCap cap) before.store key).2.1 unseen visitedRoom
    have same : visited = pending := congrArg Prod.snd (Option.some.inj (insert.symm.trans ran))
    have exactStore : StoreWF (forCap cap) visited (some key) := same.symm ▸ wf
    exact ⟨{advanced with store := visited}, by simp [attempt, selected, computed, insert, visited, atCap, advanced],
      exactStore, rfl, rfl, rfl, rfl, rfl⟩
  · intro unseen space
    have insert : visitedInsert (forCap cap) before.store key = some (true, visited) :=
      (visited_insert_contract (forCap cap) before.store key).2.1 unseen visitedRoom
    obtain ⟨pending, ran, pendingWF⟩ := inserted_pending (forCap cap) before.store key ready valid unseen visitedRoom
    have same : visited = pending := congrArg Prod.snd (Option.some.inj (insert.symm.trans ran))
    have pendingValid : StoreWF (forCap cap) visited (some key) := same.symm ▸ pendingWF
    let allocated := {visited with nodes := visited.nodes ++ [node]}
    have append : nodeAppend (forCap cap) visited node = some (before.store.nodes.length, allocated) := by
      simp [nodeAppend, visited, allocated, forCap, space]
    obtain ⟨result, appended, allocatedWF⟩ := append_pending (forCap cap) visited node pendingValid space
    have exactAllocated : allocated = result := congrArg Prod.snd (Option.some.inj (append.symm.trans appended))
    have allocatedValid : StoreWF (forCap cap) allocated none := exactAllocated.symm ▸ allocatedWF
    have queueRoom : allocated.queue.length < cap := Nat.lt_of_le_of_lt queue space
    have newSize : allocated.nodes.length = before.store.nodes.length + 1 := by simp [allocated, visited]
    have newID : before.store.nodes.length < allocated.nodes.length := by omega
    let final := {allocated with queue := allocated.queue ++ [before.store.nodes.length]}
    have pushed := (queue_push_pop_contract (forCap cap) allocated before.store.nodes.length).1 newID queueRoom
    have fresh : nodeAt final before.store.nodes.length = some node := by simp [nodeAt, final, allocated, visited]
    have prefixCells : ∀ id < before.store.nodes.length, nodeAt final id = nodeAt before.store id :=
      fun _ prior => List.getElem?_append_left prior
    obtain ⟨parentsAfter, edgesAfter⟩ := appended_edges profile before.store final parent letter current key
      parents edges selected computed newSize fresh prefixCells
    refine ⟨{advanced with store := final}, ?_, push_wf allocated cap _ queueRoom newID allocatedValid,
      parentsAfter, edgesAfter, fresh, prefixCells, newSize, rfl, rfl, rfl, rfl⟩
    have below : ¬ cap ≤ before.store.nodes.length := Nat.not_le_of_gt space
    have branch : ¬cap ≤ visited.nodes.length := below
    simp [attempt, selected, computed, insert, branch, final, advanced]
    change (nodeAppend (forCap cap) visited node).bind _ = _
    rw [append]
    change (queuePush (forCap cap) allocated before.store.nodes.length).bind _ = _
    rw [pushed]
    rfl

namespace Controls

def query : Query := .single RustSearchInit.Controls.noEdges
def start : State query := ⟨RustSearchInit.rootStore [0], 0, 0⟩

theorem duplicate_at_node_cap :
    let dead : State query := ⟨RustSearchInit.rootStore [], 0, 0⟩
    (attempt RustSearchInit.Controls.side 1 dead 0 RustSearchWitness.Controls.ascii).map
      (fun result => match result with | .duplicate after => after.generated | _ => 0) = some 1 := by decide +kernel

theorem fresh_at_cap_retains_pending_key :
    (attempt RustSearchInit.Controls.side 1 start 0 RustSearchWitness.Controls.ascii).map
      (fun result => match result with
        | .limit after => (after.store.nodes.length, after.store.visited.length, after.generated)
        | _ => (0, 0, 0)) = some (1, 2, 1) := by decide +kernel

theorem fresh_fills_last_slot :
    (attempt RustSearchInit.Controls.side 2 start 0 RustSearchWitness.Controls.ascii).map
      (fun result => match result with
        | .queued id after => (id, after.store.nodes.length, after.store.queue)
        | _ => (0, 0, [])) = some (1, 2, [0, 1]) := by decide +kernel

end Controls

end RegexRel.RustSearchSuccessor
