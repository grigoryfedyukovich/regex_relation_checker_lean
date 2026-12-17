module

public import RegexRel.RustSearchWitness

@[expose] public section

namespace RegexRel.RustSearchInit

open RustSearchMachine
open RustSearchStorage
open RustSearchWitness (ParentWF EdgesExact reconstruct)

structure State (query : Query) where
  store : Store query
  generated : Nat
  observations : Nat

def empty (query : Query) : Store query := ⟨[], [], []⟩

def rootStore {query : Query} (key : Key query) : Store query :=
  ⟨[⟨key, none⟩], [key], [0]⟩

def initSearch {query : Query} (profile : Profile query) (cap : Nat) (reserve : Reserve) : Option (State query) :=
  if 0 < cap then do
    let key ← start query profile
    let (fresh, visited) ← visitedInsert reserve (empty query) key
    if fresh then
      let (id, allocated) ← nodeAppend reserve visited ⟨key, none⟩
      let pending ← queuePush reserve allocated id
      pure ⟨pending, 0, 0⟩
    else none
  else none

private theorem inserted_root {query : Query} (key : Key query) (reserve : Reserve)
    (room : 0 < reserve.visited) :
    visitedInsert reserve (empty query) key = some (true, {empty query with visited := [key]}) := by
  simp [visitedInsert, visitedLookup, empty, room]

private theorem allocated_root {query : Query} (key : Key query) (reserve : Reserve)
    (room : 0 < reserve.nodes) :
    nodeAppend reserve {empty query with visited := [key]} ⟨key, none⟩ =
      some (0, {rootStore key with queue := []}) := by
  simp [nodeAppend, rootStore, empty, room]

private theorem enqueue_root {query : Query} (key : Key query) (reserve : Reserve)
    (room : 0 < reserve.queue) :
    queuePush reserve {rootStore key with queue := []} 0 = some (rootStore key) := by
  simp [queuePush, rootStore, room]

theorem exact_root_store {query : Query} (key : Key query) (reserve : Reserve)
    (valid : Valid query key) (room : 0 < reserve.nodes ∧ 0 < reserve.visited ∧ 0 < reserve.queue) :
    StoreWF reserve (rootStore key) none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [rootStore] using Nat.succ_le_of_lt room.1
  · simpa [rootStore] using Nat.succ_le_of_lt room.2.1
  · simpa [rootStore] using Nat.succ_le_of_lt room.2.2
  · simp [allocatedKeys, rootStore]
  · simp [rootStore]
  · intro observed member
    have equal : observed = key := by simpa [rootStore] using member
    exact equal.symm ▸ valid
  · intro id queued
    have equal : id = 0 := by simpa [rootStore] using queued
    simp [rootStore, equal]
  · simp [rootStore, allocatedKeys]
  · simp

theorem root_parents {query : Query} (key : Key query) : ParentWF (rootStore key) := by
  refine ⟨?_, ?_⟩
  · intro observed read
    have equal : (⟨key, none⟩ : Node query) = observed := Option.some.inj read
    exact equal ▸ rfl
  · intro id observed positive read
    have outside : (rootStore key).nodes.length ≤ id := by simp [rootStore]; omega
    have missing := (invalid_id_rejected (rootStore key) id).mpr outside
    rw [missing] at read
    cases read

theorem root_edges {query : Query} (profile : Profile query) (key : Key query)
    (computed : start query profile = some key) : EdgesExact query profile (rootStore key) := by
  refine ⟨?_, ?_⟩
  · intro node seen
    have equal : (⟨key, none⟩ : Node query) = node := Option.some.inj seen
    exact equal ▸ computed
  · intro id node parent letter seen edge
    cases id with
    | zero =>
      have endOfChain := (root_parents key).root node seen
      rw [endOfChain] at edge
      cases edge
    | succ id => simp [nodeAt, rootStore] at seen

theorem initialize_contract {query : Query} (profile : Profile query) (cap : Nat) (reserve : Reserve)
    (positive : 0 < cap) (room : 0 < reserve.nodes ∧ 0 < reserve.visited ∧ 0 < reserve.queue) :
    ∃ key state, initSearch profile cap reserve = some state ∧ state.store = rootStore key ∧
      state.store.nodes.length ≤ cap ∧ StoreWF reserve state.store none ∧
      Valid query key ∧ meaning query key = semanticStart query profile ∧
      ParentWF state.store ∧ EdgesExact query profile state.store ∧
      reconstruct state.store 0 = some [] ∧ state.generated = 0 ∧ state.observations = 0 := by
  obtain ⟨key, begun, valid, agrees⟩ := start_correct query profile
  refine ⟨key, ⟨rootStore key, 0, 0⟩, ?_, rfl, ?_, exact_root_store key reserve valid room,
    valid, agrees, root_parents key, root_edges profile key begun, rfl, rfl, rfl⟩
  · simp [initSearch, positive, begun, inserted_root key reserve room.2.1,
      allocated_root key reserve room.1, enqueue_root key reserve room.2.2]
  · simpa [rootStore] using Nat.succ_le_of_lt positive

theorem zero_cap_rejected {query : Query} (profile : Profile query) (reserve : Reserve) :
    initSearch profile 0 reserve = none := rfl

theorem cap_reserves (cap : Nat) (positive : 0 < cap) :
    0 < (forCap cap).nodes ∧ 0 < (forCap cap).visited ∧ 0 < (forCap cap).queue := by
  exact ⟨positive, Nat.zero_lt_succ cap, positive⟩

namespace Controls

open RustNfaArena

def noEdges : Nfa := ⟨[⟨[], []⟩], 0, 0⟩
def limits : Resources := ⟨1, 0, 1⟩
def side : Side noEdges := ⟨limits, 1, (checkNfa_iff _ _).mp (by decide +kernel), by decide⟩

theorem cap_one_epsilon_accepting :
    (initSearch (query := .single noEdges) side 1 (forCap 1)).map
      (fun state => state.store.queue) = some [0] ∧
      (queryBad (.single noEdges) [0]) = some true := by decide +kernel

theorem product_start :
    (initSearch (query := .product .equivalence noEdges noEdges) (side, side) 1 (forCap 1)).map
      (fun state => state.store.visited) = some [([0], [0])] := by decide +kernel

theorem insufficient_initial_nodes :
    (initSearch (query := .single noEdges) side 1 ⟨0, 2, 1⟩).isNone = true := by decide +kernel

end Controls

end RegexRel.RustSearchInit
