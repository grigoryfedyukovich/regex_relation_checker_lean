module

public import RegexRel.RustSearchRegion
public import RegexRel.RustSearchResources

@[expose] public section

namespace RegexRel.RustSearchRegionContainment

open RustAstAdapter RustSearchMachine RustSearchStorage RustSearchRegion
open RustSearchInit (State rootStore)
open RustSearchExpand (ObservationSupply PrefixTrace poll)
open RustSearchDriver (DriverTrace HeadVisit Report StoreSafe)

structure Within {query : Query} (cover : List (Key query)) (store : Store query) : Prop where
  visited : store.visited ⊆ cover
  nodes : ∀ node ∈ store.nodes, node.key ∈ cover

def AttemptWithin {query : Query} (cover : List (Key query)) :
    RustSearchSuccessor.Attempt query → Prop
  | .duplicate after | .queued _ after | .limit after => Within cover after.store

/-- Both allocation paths retain the inserted key. The limit path checks
the same closed region even though it never creates the arena node. -/
theorem attempt_within {query : Query} {profile : Profile query} {cover : List (Key query)}
    (cert : CoverSpec profile cover) (cap parent : Nat) (before : State query) (letter : Scalar)
    (within : Within cover before.store) {result : RustSearchSuccessor.Attempt query}
    (ran : RustSearchSuccessor.attempt profile cap before parent letter = some result) :
    AttemptWithin cover result := by
  unfold RustSearchSuccessor.attempt at ran
  obtain ⟨node, fetched, next⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨key, stepped, rest⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨successor, member, exactKey⟩ := cert.closed (within.nodes node (List.mem_of_getElem? fetched)) letter
  have keyEq := Option.some.inj (stepped.symm.trans exactKey)
  subst successor
  by_cases known : key ∈ before.store.visited
  · rw [(visited_insert_contract (forCap cap) before.store key).1 known] at rest
    simp at rest
    subst result
    exact within
  · by_cases room : before.store.visited.length < (forCap cap).visited
    · rw [(visited_insert_contract (forCap cap) before.store key).2.1 known room] at rest
      let inserted := {before.store with visited := before.store.visited ++ [key]}
      have retained : Within cover inserted := by
        refine ⟨?_, within.nodes⟩
        intro seen present
        rcases List.mem_append.mp present with old | fresh
        · exact within.visited old
        · simpa only [List.mem_singleton.mp fresh] using member
      by_cases full : cap ≤ before.store.nodes.length
      · simp [full] at rest
        subst result
        exact retained
      · simp [full] at rest
        let newNode : Node query := ⟨key, some (parent, letter)⟩
        let allocated := {inserted with nodes := inserted.nodes ++ [newNode]}
        have added : nodeAppend (forCap cap) inserted newNode = some (inserted.nodes.length, allocated) := by
          simp [nodeAppend, forCap, inserted, allocated, Nat.lt_of_not_ge full]
        change ((nodeAppend (forCap cap) inserted newNode).bind fun (id, store) =>
          (queuePush (forCap cap) store id).bind fun queued =>
            some (.queued id {before with generated := before.generated + 1, store := queued})) = some result at rest
        rw [added, Option.bind_some] at rest
        obtain ⟨queued, pushed, finished⟩ := Option.bind_eq_some_iff.mp rest
        unfold queuePush at pushed
        split at pushed
        next _ =>
          obtain rfl := (Option.some.inj pushed).symm
          obtain rfl := (Option.some.inj finished).symm
          refine ⟨retained.visited, ?_⟩
          intro found appears
          rcases List.mem_append.mp appears with old | fresh
          · exact within.nodes found old
          · have same : found = newNode := List.mem_singleton.mp fresh
            subst found
            exact member
        next _ => contradiction
    · rw [(visited_insert_contract (forCap cap) before.store key).2.2 known (Nat.le_of_not_gt room)] at rest
      cases rest

def ExpansionWithin {query : Query} (cover : List (Key query)) :
    RustSearchExpand.Result query → Prop
  | .complete after | .timeout after _ | .limit after _ => Within cover after.store

theorem prefix_within {query : Query} {profile : Profile query} {cover : List (Key query)}
    (cert : CoverSpec profile cover) {cap parent deadline : Nat} {clock : ObservationSupply}
    {before : State query} {letters : List Scalar} {result : RustSearchExpand.Result query}
    (trace : PrefixTrace profile cap parent deadline clock before letters result)
    (within : Within cover before.store) : ExpansionWithin cover result := by
  induction trace with
  | done => exact within
  | timeout => exact within
  | limit _ attempted => exact attempt_within cert _ _ (poll _) _ ⟨within.visited, within.nodes⟩ attempted
  | duplicate _ attempted _ ih => exact ih (attempt_within cert _ _ (poll _) _ ⟨within.visited, within.nodes⟩ attempted)
  | enqueue _ attempted _ ih => exact ih (attempt_within cert _ _ (poll _) _ ⟨within.visited, within.nodes⟩ attempted)

private theorem head_within {query : Query} {profile : Profile query} {cover : List (Key query)}
    {cap next : Nat} {before active : State query}
    (visit : HeadVisit profile cap next before active)
    (within : Within cover before.store) : Within cover active.store := by
  rw [visit.popped]
  exact ⟨within.visited, within.nodes⟩

theorem trace_within {query : Query} {profile : Profile query} {cover : List (Key query)}
    (cert : CoverSpec profile cover) {cap deadline next : Nat} {clock : ObservationSupply}
    {before : State query} {report : Report query}
    (trace : DriverTrace profile cap deadline clock before next report)
    (within : Within cover before.store) : Within cover report.after.store := by
  induction trace with
  | exhausted => exact within
  | headTimeout visit _ => exact head_within visit within
  | found visit _ _ _ => exact head_within visit within
  | expansionTimeout visit _ _ trace => exact prefix_within cert trace (head_within visit within)
  | stateLimit visit _ _ trace => exact prefix_within cert trace (head_within visit within)
  | advance visit _ _ _ trace _ ih => exact ih (prefix_within cert trace (head_within visit within))

private theorem final_keys_unique {query : Query} {profile : Profile query} {cap : Nat} {report : Report query}
    (safe : StoreSafe profile cap report) : report.after.store.visited.Nodup := by
  cases report with
  | mk reason after =>
    cases reason
    case stateLimit =>
      obtain ⟨⟨_, pending⟩, _⟩ := safe
      exact pending.uniqueKeys
    all_goals exact safe.store.uniqueKeys

/-- The actual returned visited set is contained in the admitted region,
and at capacity refusal it includes the distinct unallocated key. -/
theorem run_visited_subset {query : Query} (profile : Profile query) (cover : List (Key query))
    (checked : checkCover profile cover = true) (cap deadline word : Nat) (clock : ObservationSupply)
    (positive : 0 < cap) (arithmetic : cap * RustSearchResources.fanout query ≤ word)
    {report : Report query} (ran : RustSearchDriver.run profile cap deadline clock = some report) :
    report.after.store.visited ⊆ cover ∧ report.after.store.visited.length ≤ cover.length ∧
      (match report.reason with
      | .stateLimit _ _ => report.after.store.visited.length = cap + 1
      | _ => True) := by
  let spec := (checkCover_iff profile cover).mp checked
  obtain ⟨actual, initial, execution, safe, ⟨key, root⟩, trace⟩ :=
    RustSearchDriver.run_with_trace profile cap deadline (RustSearchResources.fanout query)
      word clock positive arithmetic (RustSearchResources.outgoing_bound query)
  have same := Option.some.inj (execution.symm.trans ran)
  subst actual
  obtain ⟨startKey, member, started⟩ := spec.initial
  have keyMember : key ∈ cover := by
    have ready : RustSearchExpand.Ready profile cap initial := by
      cases trace <;> first | assumption | exact HeadVisit.beforeReady (by assumption)
    have node : nodeAt initial.store 0 = some ⟨key, none⟩ := by simp [root, rootStore, nodeAt]
    have equal := Option.some.inj ((ready.edges.initialized _ node).symm.trans started)
    change key = startKey at equal
    exact equal.symm ▸ member
  have initialWithin : Within cover initial.store := by
    rw [root]
    constructor
    · intro seen included
      have identity : seen = key := List.mem_singleton.mp included
      exact identity.symm ▸ keyMember
    · intro node included
      have identity : node = (⟨key, none⟩ : Node query) := List.mem_singleton.mp included
      subst node
      exact keyMember
  have final := trace_within spec trace initialWithin
  refine ⟨final.visited, (final_keys_unique safe).length_le_of_subset final.visited, ?_⟩
  cases report with
  | mk reason after =>
    cases reason
    case stateLimit =>
      obtain ⟨⟨_, pending⟩, full⟩ := safe
      exact RustSearchResources.pending_at_cap pending full
    all_goals trivial

end RegexRel.RustSearchRegionContainment
