module

public import RegexRel.RustSearchMachine

@[expose] public section

namespace RegexRel.RustSearchStorage

open RustSearchMachine

structure Node (query : Query) where
  key : Key query
  incoming : Option (Nat × Scalar)

structure Store (query : Query) where
  nodes : List (Node query)
  visited : List (Key query)
  queue : List Nat

structure Reserve where
  nodes : Nat
  visited : Nat
  queue : Nat

def forCap (limit : Nat) : Reserve := ⟨limit, limit + 1, limit⟩

def keyEq : (query : Query) → Key query → Key query → Bool
  | .single _, a, b => decide (a = b)
  | .product _ _ _, a, b => decide (a = b)

theorem complete_key_eq (query : Query) (a b : Key query) :
    keyEq query a b = true ↔ a = b := by
  cases query <;> simp [keyEq]

def nodeAt {query : Query} (store : Store query) (id : Nat) : Option (Node query) :=
  store.nodes[id]?

def nodeAppend {query : Query} (reserve : Reserve) (store : Store query) (node : Node query) :
    Option (Nat × Store query) :=
  if store.nodes.length < reserve.nodes then
    some (store.nodes.length, {store with nodes := store.nodes ++ [node]})
  else none

def visitedLookup {query : Query} (store : Store query) (key : Key query) : Bool :=
  store.visited.any (keyEq query key)

def visitedInsert {query : Query} (reserve : Reserve) (store : Store query) (key : Key query) :
    Option (Bool × Store query) :=
  if visitedLookup store key then some (false, store)
  else if store.visited.length < reserve.visited then
    some (true, {store with visited := store.visited ++ [key]})
  else none

def queuePush {query : Query} (reserve : Reserve) (store : Store query) (id : Nat) : Option (Store query) :=
  if id < store.nodes.length ∧ store.queue.length < reserve.queue then
    some {store with queue := store.queue ++ [id]}
  else none

def queuePop {query : Query} (store : Store query) : Option (Nat × Store query) :=
  match store.queue with
  | [] => none
  | first :: rest => some (first, {store with queue := rest})

theorem invalid_id_rejected {query : Query} (store : Store query) (id : Nat) :
    nodeAt store id = none ↔ store.nodes.length ≤ id :=
  List.getElem?_eq_none_iff

theorem node_append_contract {query : Query} (reserve : Reserve) (store : Store query) (node : Node query)
    (space : store.nodes.length < reserve.nodes) :
    ∃ after, nodeAppend reserve store node = some (store.nodes.length, after) ∧
      nodeAt after store.nodes.length = some node ∧
      (∀ id < store.nodes.length, nodeAt after id = nodeAt store id) ∧
      after.nodes.length = store.nodes.length + 1 := by
  refine ⟨{store with nodes := store.nodes ++ [node]}, by simp [nodeAppend, space], ?_, ?_, ?_⟩
  · simp [nodeAt]
  · intro id bounded
    exact List.getElem?_append_left bounded
  · simp

theorem node_append_full {query : Query} (reserve : Reserve) (store : Store query) (node : Node query) :
    nodeAppend reserve store node = none ↔ reserve.nodes ≤ store.nodes.length := by
  simp [nodeAppend]

theorem visited_lookup_exact {query : Query} (store : Store query) (key : Key query) :
    visitedLookup store key = true ↔ key ∈ store.visited := by
  simp [visitedLookup, List.any_eq_true, complete_key_eq]

theorem visited_insert_contract {query : Query} (reserve : Reserve) (store : Store query) (key : Key query) :
    (key ∈ store.visited → visitedInsert reserve store key = some (false, store)) ∧
    (key ∉ store.visited → store.visited.length < reserve.visited →
      visitedInsert reserve store key = some (true, {store with visited := store.visited ++ [key]})) ∧
    (key ∉ store.visited → reserve.visited ≤ store.visited.length → visitedInsert reserve store key = none) := by
  constructor
  · intro member
    simp [visitedInsert, (visited_lookup_exact _ _).mpr member]
  · constructor
    · intro unseen room
      have absent : visitedLookup store key = false := Bool.eq_false_iff.mpr
        (fun present => unseen ((visited_lookup_exact _ _).mp present))
      simp [visitedInsert, absent, room]
    · intro unseen full
      have absent : visitedLookup store key = false := Bool.eq_false_iff.mpr
        (fun present => unseen ((visited_lookup_exact _ _).mp present))
      simp [visitedInsert, absent, Nat.not_lt_of_ge full]

theorem queue_push_pop_contract {query : Query} (reserve : Reserve) (store : Store query) (id : Nat) :
    (id < store.nodes.length → store.queue.length < reserve.queue →
      queuePush reserve store id = some {store with queue := store.queue ++ [id]}) ∧
    (queuePop store = none ↔ store.queue = []) ∧
    ∀ first rest, store.queue = first :: rest →
      queuePop store = some (first, {store with queue := rest}) := by
  refine ⟨fun found space => by simp [queuePush, found, space], ?_, ?_⟩
  · unfold queuePop
    split <;> simp_all
  · intro first rest queued
    simp [queuePop, queued]

theorem store_frame {query : Query} (reserve : Reserve) (store after : Store query) :
    (∀ id node, nodeAppend reserve store node = some (id, after) →
      after.visited = store.visited ∧ after.queue = store.queue) ∧
    (∀ added key, visitedInsert reserve store key = some (added, after) →
      after.nodes = store.nodes ∧ after.queue = store.queue) ∧
    (∀ id, queuePush reserve store id = some after →
      after.nodes = store.nodes ∧ after.visited = store.visited) ∧
    (∀ id, queuePop store = some (id, after) →
      after.nodes = store.nodes ∧ after.visited = store.visited) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro id node appended
    unfold nodeAppend at appended
    split at appended <;> cases appended
    exact ⟨rfl, rfl⟩
  · intro added key inserted
    unfold visitedInsert at inserted
    split at inserted
    · cases inserted
      exact ⟨rfl, rfl⟩
    · split at inserted <;> cases inserted
      exact ⟨rfl, rfl⟩
  · intro id pushed
    unfold queuePush at pushed
    split at pushed <;> cases pushed
    exact ⟨rfl, rfl⟩
  · intro id popped
    unfold queuePop at popped
    split at popped <;> cases popped
    exact ⟨rfl, rfl⟩

def allocatedKeys {query : Query} (store : Store query) : List (Key query) :=
  store.nodes.map Node.key

structure StoreWF {query : Query} (reserve : Reserve) (store : Store query) (pending : Option (Key query)) : Prop where
  nodesFit : store.nodes.length ≤ reserve.nodes
  keysFit : store.visited.length ≤ reserve.visited
  queueFits : store.queue.length ≤ reserve.queue
  uniqueNodes : (allocatedKeys store).Nodup
  uniqueKeys : store.visited.Nodup
  admitted : ∀ key ∈ store.visited, Valid query key
  queued : ∀ id ∈ store.queue, id < store.nodes.length
  synchronized : ∀ key, key ∈ store.visited ↔ key ∈ allocatedKeys store ∨ pending = some key
  pendingNew : ∀ key, pending = some key → key ∉ allocatedKeys store

theorem inserted_pending {query : Query} (reserve : Reserve) (store : Store query) (key : Key query)
    (ready : StoreWF reserve store none) (valid : Valid query key)
    (unseen : key ∉ store.visited) (space : store.visited.length < reserve.visited) :
    ∃ after, visitedInsert reserve store key = some (true, after) ∧ StoreWF reserve after (some key) := by
  refine ⟨{store with visited := store.visited ++ [key]},
    (visited_insert_contract _ _ _).2.1 unseen space, ?_⟩
  refine ⟨ready.nodesFit, by simp; omega, ready.queueFits, ready.uniqueNodes,
    (List.nodup_append.mpr ⟨ready.uniqueKeys, by simp, ?_⟩), ?_, ready.queued, ?_, ?_⟩
  · intro old used added fromNew equal
    have same : added = key := by simpa using fromNew
    exact unseen ((equal.trans same) ▸ used)
  · intro observed present
    rcases List.mem_append.mp present with established | fresh
    · exact ready.admitted observed established
    · have same : observed = key := by simpa using fresh
      exact same.symm ▸ valid
  · intro observed
    change observed ∈ store.visited ++ [key] ↔ observed ∈ allocatedKeys store ∨ some key = some observed
    simp [ready.synchronized observed, eq_comm]
  · intro observed same member
    have equal := Option.some.inj same
    exact unseen ((ready.synchronized key).mpr (Or.inl (equal.symm ▸ member)))

theorem append_pending {query : Query} (reserve : Reserve) (store : Store query) (node : Node query)
    (pending : StoreWF reserve store (some node.key)) (space : store.nodes.length < reserve.nodes) :
    ∃ after, nodeAppend reserve store node = some (store.nodes.length, after) ∧ StoreWF reserve after none := by
  let after := {store with nodes := store.nodes ++ [node]}
  have exactKeys : allocatedKeys after = allocatedKeys store ++ [node.key] := by simp [after, allocatedKeys]
  have noDuplicate := pending.pendingNew node.key rfl
  refine ⟨after, by simp [after, nodeAppend, space], ?_⟩
  refine ⟨by simp [after]; omega, pending.keysFit, pending.queueFits, ?_, pending.uniqueKeys,
    pending.admitted, ?_, ?_, by simp⟩
  · rw [exactKeys]
    refine List.nodup_append.mpr ⟨pending.uniqueNodes, by simp, ?_⟩
    intro key member added present equal
    have same : added = node.key := by simpa using present
    exact noDuplicate ((equal.trans same) ▸ member)
  · intro id queued
    have valid := pending.queued id queued
    change id < (store.nodes ++ [node]).length
    simp
    omega
  · intro key
    change key ∈ store.visited ↔ key ∈ allocatedKeys after ∨ none = some key
    rw [exactKeys, pending.synchronized key]
    simp [eq_comm]

namespace Controls

def query : Query := .single RustNfaStep.Controls.graph
def node : Node query := ⟨[0], none⟩
def empty : Store query := ⟨[], [], []⟩
def atCapacity : Store query := ⟨[node], [[0], [1]], [0]⟩

theorem empty_fifo : queuePop empty = none := rfl
theorem invalid_id : nodeAt atCapacity 1 = none := rfl
theorem insert_existing_at_capacity :
    visitedInsert (forCap 1) atCapacity [0] = some (false, atCapacity) := rfl
theorem insert_distinct_at_capacity :
    visitedInsert (forCap 1) atCapacity [2] = none := rfl
theorem last_node_slot :
    nodeAppend (forCap 1) empty node = some (0, {empty with nodes := [node]}) := rfl

end Controls

end RegexRel.RustSearchStorage
