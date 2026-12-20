module

public import RegexRel.RustSearchDriver
public import RegexRel.SourceRelation.SearchWitness

@[expose] public section

namespace RegexRel.SourceRelation.Search

open RustSearchMachine RustSearchStorage RustSearchInit
open RustSearchSuccessor (Attempt)
open RustSearchExpand (ObservationSupply)

/-- Normal return of HashSet::insert followed by the source cap check.
On refusal the fresh key exists in the local set, with no corresponding node. -/
def attempt {query : Query} (profile : Profile query) (cap : Nat) (before : State query)
    (parent : Nat) (letter : Scalar) : Option (Attempt query) := do
  let advanced := {before with generated := before.generated + 1}
  let current ← nodeAt before.store parent
  let key ← step query profile current.key letter
  if visitedLookup before.store key then
    pure (.duplicate advanced)
  else
    let inserted := {before.store with visited := before.store.visited ++ [key]}
    let id := before.store.nodes.length
    if cap ≤ id then
      pure (.limit {advanced with store := inserted})
    else
      let allocated := {inserted with nodes := inserted.nodes ++ [Node.mk key (some (parent, letter))]}
      pure (.queued id {advanced with store := {allocated with queue := allocated.queue ++ [id]}})

/-- The visited-key reservation has one extra slot for an insertion that
produces refusal. -/
structure Live {query : Query} (cap : Nat) (before : State query) : Prop where
  nodes : before.store.nodes.length ≤ cap
  visits : before.store.visited.length = before.store.nodes.length
  queued : before.store.queue.length ≤ before.store.nodes.length

theorem attempt_exact {query : Query} (profile : Profile query) (cap : Nat)
    (before : State query) (parent : Nat) (letter : Scalar) (live : Live cap before) :
    attempt profile cap before parent letter =
      RustSearchSuccessor.attempt profile cap before parent letter := by
  simp only [attempt, RustSearchSuccessor.attempt]
  cases selected : nodeAt before.store parent with
  | none => rfl
  | some current =>
    simp only [Bind.bind, Option.bind]
    cases moved : step query profile current.key letter with
    | none => rfl
    | some next =>
      have visitRoom : before.store.visited.length < cap + 1 := by
        rw [live.visits]
        exact Nat.lt_succ_of_le live.nodes
      cases seen : visitedLookup before.store next with
      | true => simp [visitedInsert, seen]
      | false =>
        simp only [seen, Bool.false_eq_true, ↓reduceIte, visitedInsert, forCap, visitRoom]
        by_cases full : cap ≤ before.store.nodes.length
        · simp [full]
        · have room : before.store.nodes.length < cap := Nat.lt_of_not_ge full
          have queueRoom := Nat.lt_of_le_of_lt live.queued room
          simp [full, nodeAppend, room, queuePush, queueRoom]

theorem attempt_live {query : Query} (profile : Profile query) (cap : Nat)
    (before : State query) (parent : Nat) (letter : Scalar) (live : Live cap before) :
    ∀ outcome, attempt profile cap before parent letter = some outcome →
      match outcome with
      | .limit _ => True
      | .duplicate after | .queued _ after => Live cap after := by
  intro outcome ran
  unfold attempt at ran
  cases selected : nodeAt before.store parent <;> simp [selected] at ran
  rename_i current
  cases moved : step query profile current.key letter <;> simp [moved] at ran
  rename_i next
  split at ran
  · cases ran
    exact ⟨live.nodes, live.visits, live.queued⟩
  · split at ran
    · cases ran
      trivial
    · rename_i room
      cases ran
      constructor <;> simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
      · have bound := live.nodes
        omega
      · rw [live.visits]
      · exact Nat.add_le_add_right live.queued 1

def expand {query : Query} (profile : Profile query) (cap parent deadline : Nat)
    (clock : ObservationSupply) : List Scalar → State query → Option (RustSearchExpand.Result query)
  | [], before => some (.complete before)
  | letter :: later, before =>
    let polled := RustSearchExpand.poll before
    if deadline ≤ clock before.observations then
      some (.timeout polled (letter :: later))
    else do
      let attempted ← attempt profile cap polled parent letter
      match attempted with
      | .duplicate after | .queued _ after => expand profile cap parent deadline clock later after
      | .limit after => some (.limit after later)

theorem expand_agrees {query : Query} (profile : Profile query) (cap parent deadline : Nat)
    (clock : ObservationSupply) (letters : List Scalar) (before : State query) (live : Live cap before) :
    expand profile cap parent deadline clock letters before =
      RustSearchExpand.run profile cap parent deadline clock letters before ∧
    ∀ after, expand profile cap parent deadline clock letters before = some (.complete after) →
      Live cap after := by
  induction letters generalizing before with
  | nil =>
    refine ⟨rfl, ?_⟩
    intro _ ran
    cases ran
    exact ⟨live.nodes, live.visits, live.queued⟩
  | cons letter later ih =>
    simp only [expand, RustSearchExpand.run]
    by_cases late : deadline ≤ clock before.observations
    · simp [late]
    · simp only [late, ↓reduceIte]
      let polled := RustSearchExpand.poll before
      have plive : Live cap polled := ⟨live.nodes, live.visits, live.queued⟩
      change (_ >>= _) = (_ >>= _) ∧ _
      rw [← attempt_exact profile cap polled parent letter plive]
      cases ran : attempt profile cap polled parent letter with
      | none => simp
      | some outcome =>
        simp only [Bind.bind, Option.bind]
        have preserved := attempt_live profile cap polled parent letter plive outcome ran
        cases outcome with
        | duplicate after => exact ih after preserved
        | queued id after => exact ih after preserved
        | limit after => simp

def expandAt {query : Query} (profile : Profile query) (cap parent deadline : Nat)
    (clock : ObservationSupply) (state : State query) : Option (RustSearchExpand.Result query) := do
  let node ← nodeAt state.store parent
  let labels ← RustSearchExpand.outgoing query node.key
  expand profile cap parent deadline clock (RustSearchExpand.representatives labels) state

theorem expandAt_agrees {query : Query} (profile : Profile query) (cap parent deadline : Nat)
    (clock : ObservationSupply) (state : State query) (live : Live cap state) :
    expandAt profile cap parent deadline clock state =
      RustSearchExpand.expand profile cap parent deadline clock state ∧
    ∀ after, expandAt profile cap parent deadline clock state = some (.complete after) →
      Live cap after := by
  unfold expandAt RustSearchExpand.expand
  cases nodeAt state.store parent with
  | none => simp
  | some node =>
    cases listed : RustSearchExpand.outgoing query node.key with
    | none => simp [listed]
    | some labels =>
      simpa [listed] using expand_agrees profile cap parent deadline clock
        (RustSearchExpand.representatives labels) state live

/-- Fuel counts popped nodes. Queue exhaustion takes precedence over fuel
and elapsed observations. -/
def drive {query : Query} (profile : Profile query) (cap deadline : Nat)
    (clock : ObservationSupply) : Nat → State query → Option (RustSearchDriver.Report query)
  | fuel, before =>
    match queuePop before.store with
    | none => some ⟨.exhausted, before⟩
    | some (id, poppedStore) =>
      match fuel with
      | 0 => none
      | gas + 1 => do
        let state := RustSearchExpand.poll {before with store := poppedStore}
        if deadline ≤ clock before.observations then
          pure ⟨.timeoutHead id, state⟩
        else
          let current ← nodeAt state.store id
          let matched ← queryBad query current.key
          if matched then
            let word ← sourceReconstruct state.store id
            pure ⟨.found word, state⟩
          else
            let result ← expandAt profile cap id deadline clock state
            match result with
            | .complete after => drive profile cap deadline clock gas after
            | .timeout after suffix => pure ⟨.timeoutExpansion id suffix, after⟩
            | .limit after suffix => pure ⟨.stateLimit id suffix, after⟩

theorem drive_exact {query : Query} (profile : Profile query) (cap deadline : Nat)
    (clock : ObservationSupply) (fuel : Nat) (before : State query) (live : Live cap before) :
    drive profile cap deadline clock fuel before =
      RustSearchDriver.drive profile cap deadline clock fuel before := by
  induction fuel generalizing before with
  | zero =>
    rw [drive, RustSearchDriver.drive]
    cases queuePop before.store <;> rfl
  | succ fuel ih =>
    rw [drive, RustSearchDriver.drive]
    cases queued : before.store.queue with
    | nil => simp [queuePop, queued]
    | cons id tail =>
      simp only [queuePop, queued]
      let state := RustSearchExpand.poll {before with store := {before.store with queue := tail}}
      have poppedLive : Live cap state := by
        constructor
        · exact live.nodes
        · exact live.visits
        · change tail.length ≤ before.store.nodes.length
          have q := live.queued
          rw [queued, List.length_cons] at q
          omega
      by_cases late : deadline ≤ clock before.observations
      · simp [late]
      · simp only [late, ↓reduceIte]
        change (nodeAt state.store id >>= _) = (nodeAt state.store id >>= _)
        obtain ⟨equal, remains⟩ := expandAt_agrees profile cap id deadline clock state poppedLive
        cases nodeAt state.store id with
        | none => rfl
        | some current =>
          simp only [Bind.bind, Option.bind]
          cases matched : queryBad query current.key with
          | none => simp [matched]
          | some hit =>
            cases hit with
            | true => simp [source_reconstruct_exact]
            | false =>
              simp only [matched, Option.bind_some, Bool.false_eq_true, ↓reduceIte]
              change (expandAt profile cap id deadline clock state >>= _) =
                (RustSearchExpand.expand profile cap id deadline clock state >>= _)
              rw [← equal]
              cases h : expandAt profile cap id deadline clock state with
              | none => rfl
              | some result =>
                cases result with
                | complete after => exact ih after (remains after h)
                | timeout => rfl
                | limit => rfl

/-- The source constructs its root before any cap check. Positive-cap admission
is supplied by validated CLI configuration. -/
def run {query : Query} (profile : Profile query) (cap deadline : Nat)
    (clock : ObservationSupply) : Option (RustSearchDriver.Report query) := do
  let key ← start query profile
  drive profile cap deadline clock (max 1 cap) ⟨rootStore key, 0, 0⟩

theorem run_exact {query : Query} (profile : Profile query) (cap deadline : Nat)
    (clock : ObservationSupply) (positive : 0 < cap) :
    run profile cap deadline clock = RustSearchDriver.run profile cap deadline clock := by
  obtain ⟨key, started, _, _⟩ := start_correct query profile
  have initialized : initSearch profile cap (forCap cap) = some ⟨rootStore key, 0, 0⟩ := by
    simp [initSearch, started, positive, empty, visitedInsert, visitedLookup, forCap, nodeAppend,
      queuePush, rootStore]
  unfold run RustSearchDriver.run
  rw [started, initialized, Nat.max_eq_right positive]
  exact drive_exact profile cap deadline clock cap _ ⟨by simpa [rootStore], rfl, by simp [rootStore]⟩

end RegexRel.SourceRelation.Search
