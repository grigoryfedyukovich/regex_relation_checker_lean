module

public import RegexRel.RustSearchSuccessor

@[expose] public section

namespace RegexRel.RustSearchExpand

open RustSearchMachine RustSearchStorage RustSearchSuccessor
open RustSearchWitness (ParentWF EdgesExact)
open RustSearchInit (State)

abbrev ObservationSupply := Nat → Nat

def outgoing : (query : Query) → Key query → Option (List RustAstAdapter.CheckedSet)
  | .single nfa, key => RustNfaOutgoing.outgoing nfa key
  | .product _ left right, key => RustNfaOutgoing.product left right key.1 key.2

theorem outgoing_total (query : Query) (key : Key query) (valid : Valid query key) :
    ∃ labels, outgoing query key = some labels := by
  cases query with
  | single nfa =>
    obtain ⟨_, labels, runs, _⟩ := RustNfaOutgoing.outgoing_contract nfa key valid
    exact ⟨_, runs⟩
  | product kind left right =>
    obtain ⟨_, first, runsLeft, _⟩ := RustNfaOutgoing.outgoing_contract left key.1 valid.1
    obtain ⟨_, second, runsRight, _⟩ := RustNfaOutgoing.outgoing_contract right key.2 valid.2
    exact ⟨_, RustNfaOutgoing.product_order _ _ _ _ _ _ runsLeft runsRight⟩

theorem scalar_at_representative (labels : List RustAstAdapter.CheckedSet) (n : Nat)
    (member : n ∈ RustNfaRepresentatives.representatives labels) : IsScalar n := by
  unfold RustNfaRepresentatives.representatives at member
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp member).2).1

def representatives (labels : List RustAstAdapter.CheckedSet) : List Scalar :=
  (RustNfaRepresentatives.representatives labels).attach.map
    (fun n => ⟨n.val, scalar_at_representative labels n.val n.property⟩)

theorem length_bound (labels : List RustAstAdapter.CheckedSet) :
    (representatives labels).length ≤ 2 + 2 * RustNfaOutgoing.intervals labels := by
  simpa [representatives] using RustNfaRepresentatives.fanout labels

inductive Result (query : Query) where
  | complete (after : State query)
  | timeout (after : State query) (remaining : List Scalar)
  | limit (after : State query) (remaining : List Scalar)

def poll {query : Query} (before : State query) : State query :=
  {before with observations := before.observations + 1}

def run {query : Query} (profile : Profile query) (cap parent deadline : Nat)
    (observations : ObservationSupply) : List Scalar → State query → Option (Result query)
  | [], before => some (.complete before)
  | letter :: later, before =>
    let polled := poll before
    if deadline ≤ observations before.observations then
      some (.timeout polled (letter :: later))
    else do
      let attempted ← attempt profile cap polled parent letter
      match attempted with
      | .duplicate after | .queued _ after => run profile cap parent deadline observations later after
      | .limit after => some (.limit after later)

def expand {query : Query} (profile : Profile query) (cap parent deadline : Nat)
    (observations : ObservationSupply) (before : State query) : Option (Result query) := do
  let node ← nodeAt before.store parent
  let labels ← outgoing query node.key
  run profile cap parent deadline observations (representatives labels) before

structure Ready {query : Query} (profile : Profile query) (cap : Nat) (state : State query) : Prop where
  store : StoreWF (forCap cap) state.store none
  parents : ParentWF state.store
  edges : EdgesExact query profile state.store
  counts : state.store.visited.length = state.store.nodes.length
  queue : state.store.queue.length ≤ state.store.nodes.length

def PrefixCells {query : Query} (before after : State query) : Prop :=
  before.store.nodes.length ≤ after.store.nodes.length ∧
    ∀ id < before.store.nodes.length, nodeAt after.store id = nodeAt before.store id

theorem PrefixCells.trans {query : Query} {before middle after : State query}
    (first : PrefixCells before middle) (second : PrefixCells middle after) : PrefixCells before after :=
  ⟨first.1.trans second.1, fun id inside =>
    (second.2 id (inside.trans_le first.1)).trans (first.2 id inside)⟩

def Account {query : Query} (profile : Profile query) (cap : Nat) (before : State query)
    (letters : List Scalar) : Result query → Prop
  | .complete after =>
      Ready profile cap after ∧ PrefixCells before after ∧
      after.generated = before.generated + letters.length ∧
      after.observations = before.observations + letters.length
  | .timeout after remaining =>
      Ready profile cap after ∧ PrefixCells before after ∧
      ∃ done, letters = done ++ remaining ∧ remaining ≠ [] ∧
        after.generated = before.generated + done.length ∧
        after.observations = before.observations + done.length + 1
  | .limit after remaining =>
      (∃ key, StoreWF (forCap cap) after.store (some key)) ∧ PrefixCells before after ∧
      ∃ done stopped, letters = done ++ stopped :: remaining ∧
        after.generated = before.generated + done.length + 1 ∧
        after.observations = before.observations + done.length + 1 ∧ after.store.nodes.length = cap

private theorem prepend_account {query : Query} (profile : Profile query) (cap : Nat)
    (before middle : State query) (letter : Scalar) (later : List Scalar) (outcome : Result query)
    (preserved : PrefixCells before middle) (generated : middle.generated = before.generated + 1)
    (observed : middle.observations = before.observations + 1)
    (tail : Account profile cap middle later outcome) :
    Account profile cap before (letter :: later) outcome := by
  cases outcome with
  | complete after =>
    obtain ⟨ready, keptCells, count, time⟩ := tail
    exact ⟨ready, preserved.trans keptCells,
      by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega⟩
  | timeout after remaining =>
    obtain ⟨ready, keptCells, done, exactTail, still, count, time⟩ := tail
    refine ⟨ready, preserved.trans keptCells, letter :: done, by simp [exactTail], still, ?_, ?_⟩
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega
  | limit after remaining =>
    obtain ⟨pending, keptCells, done, stopped, exactTail, count, time, full⟩ := tail
    refine ⟨pending, preserved.trans keptCells, letter :: done, stopped, by simp [exactTail], ?_, ?_, full⟩
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega

theorem expand_prefix_invariant {query : Query} (profile : Profile query) (cap parent deadline wordLimit : Nat)
    (observations : ObservationSupply) (letters : List Scalar) (before : State query) (current : Node query)
    (ready : Ready profile cap before) (selected : nodeAt before.store parent = some current)
    (wordRoom : before.generated + letters.length ≤ wordLimit) :
    ∃ outcome, run profile cap parent deadline observations letters before = some outcome ∧
      Account profile cap before letters outcome := by
  induction letters generalizing before with
  | nil => exact ⟨.complete before, rfl, ready, ⟨Nat.le_refl _, fun _ _ => rfl⟩, by simp, by simp⟩
  | cons letter later ih =>
    let polled := poll before
    have observed : polled.observations = before.observations + 1 := rfl
    by_cases expired : deadline ≤ observations before.observations
    · refine ⟨.timeout polled (letter :: later), by simp [run, expired, polled], ?_⟩
      exact ⟨⟨ready.store, ready.parents, ready.edges, ready.counts, ready.queue⟩, ⟨Nat.le_refl _, fun _ _ => rfl⟩, [], rfl, List.cons_ne_nil _ _, by simp [polled, poll],
        by simp [observed]⟩
    · have counterRoom : polled.generated < wordLimit := by
        change before.generated < wordLimit
        simp only [List.length_cons] at wordRoom
        omega
      obtain ⟨key, computed, meaning, _, duplicate, atCap, room⟩ :=
        successor_contract profile cap wordLimit polled parent current letter ready.store ready.parents ready.edges
          selected ready.counts ready.queue counterRoom
      by_cases seen : key ∈ before.store.visited
      · let middle := {polled with generated := polled.generated + 1}
        have ran : attempt profile cap polled parent letter = some (.duplicate middle) := duplicate seen
        have fit : middle.generated + later.length ≤ wordLimit := by
          change before.generated + 1 + later.length ≤ wordLimit
          simp only [List.length_cons] at wordRoom
          omega
        obtain ⟨outcome, finishes, post⟩ := ih middle ⟨ready.store, ready.parents, ready.edges, ready.counts, ready.queue⟩ selected fit
        refine ⟨outcome, by simp [run, expired, ← show polled = poll before from rfl, ran, finishes], ?_⟩
        exact prepend_account profile cap before middle letter later outcome
          ⟨Nat.le_refl _, fun _ _ => rfl⟩ rfl rfl post
      · by_cases full : cap ≤ before.store.nodes.length
        · obtain ⟨after, attempted, pending, unchanged, keptQueue, visited, count, cursor⟩ := atCap seen full
          refine ⟨.limit after later, by simp [run, expired, ← show polled = poll before from rfl, attempted], ?_⟩
          have bounded : before.store.nodes.length ≤ cap := ready.store.nodesFit
          exact ⟨⟨key, pending⟩, ⟨by rw [unchanged]; exact Nat.le_refl _, fun id _ => by simp [nodeAt, unchanged]; rfl⟩,
            [], letter, rfl, by simpa [polled, poll] using count, by simpa [observed] using cursor,
            by rw [unchanged]; exact Nat.le_antisymm bounded full⟩
        · obtain ⟨middle, attempted, store, parents, edges, newNode, keptCells, size, visited, queued, count, cursor⟩ :=
            room seen (Nat.lt_of_not_ge full)
          have old : parent < before.store.nodes.length := by
            by_contra absent
            rw [(invalid_id_rejected before.store parent).mpr (by omega)] at selected
            cases selected
          have counts : middle.store.visited.length = middle.store.nodes.length := by
            rw [visited, List.length_append, List.length_singleton, size]
            exact congrArg (· + 1) ready.counts
          have slot : middle.store.queue.length ≤ middle.store.nodes.length := by
            rw [queued, List.length_append, List.length_singleton, size]
            exact Nat.add_le_add_right ready.queue 1
          have fit : middle.generated + later.length ≤ wordLimit := by
            rw [count]
            change before.generated + 1 + later.length ≤ wordLimit
            simp only [List.length_cons] at wordRoom
            omega
          obtain ⟨outcome, finishes, post⟩ := ih middle ⟨store, parents, edges, counts, slot⟩
            ((keptCells _ old).trans selected) fit
          refine ⟨outcome, by simp [run, expired, ← show polled = poll before from rfl, attempted, finishes], ?_⟩
          exact prepend_account profile cap before middle letter later outcome
            ⟨by rw [size]; exact Nat.le_succ _, keptCells⟩ count (cursor.trans observed) post

theorem expand_contract {query : Query} (profile : Profile query) (cap parent deadline wordLimit : Nat)
    (observations : ObservationSupply) (before : State query) (current : Node query)
    (ready : Ready profile cap before) (selected : nodeAt before.store parent = some current)
    (room : ∀ labels, outgoing query current.key = some labels →
      before.generated + (2 + 2 * RustNfaOutgoing.intervals labels) ≤ wordLimit) :
    ∃ labels outcome, outgoing query current.key = some labels ∧
      expand profile cap parent deadline observations before = some outcome ∧
      Account profile cap before (representatives labels) outcome := by
  have contains := List.mem_of_getElem? selected
  have valid : Valid query current.key :=
    ready.store.admitted current.key ((ready.store.synchronized current.key).mpr
      (Or.inl (List.mem_map_of_mem contains)))
  obtain ⟨labels, extracted⟩ := outgoing_total query current.key valid
  have bound := (Nat.add_le_add_left (length_bound labels) before.generated).trans (room labels extracted)
  obtain ⟨outcome, executed, accounts⟩ := expand_prefix_invariant profile cap parent deadline wordLimit
    observations (representatives labels) before current ready selected bound
  exact ⟨labels, outcome, extracted, by simp [expand, selected, extracted, executed], accounts⟩

/-- Every recorded edge is a successful call to the same post-poll operation
used by the executable loop. A failed poll records the unconsumed head. -/
inductive PrefixTrace {query : Query} (profile : Profile query) (cap parent deadline : Nat)
    (observations : ObservationSupply) : State query → List Scalar → Result query → Prop where
  | done (state : State query) : PrefixTrace profile cap parent deadline observations state [] (.complete state)
  | timeout (state : State query) (letter : Scalar) (remaining : List Scalar)
      (expired : deadline ≤ observations state.observations) :
      PrefixTrace profile cap parent deadline observations state (letter :: remaining)
        (.timeout (poll state) (letter :: remaining))
  | limit {before after : State query} {letter : Scalar} {remaining : List Scalar}
      (allowed : ¬deadline ≤ observations before.observations)
      (attempted : attempt profile cap (poll before) parent letter = some (.limit after)) :
      PrefixTrace profile cap parent deadline observations before (letter :: remaining) (.limit after remaining)
  | duplicate {before middle : State query} {letter : Scalar} {remaining : List Scalar} {result : Result query}
      (allowed : ¬deadline ≤ observations before.observations)
      (attempted : attempt profile cap (poll before) parent letter = some (.duplicate middle))
      (tail : PrefixTrace profile cap parent deadline observations middle remaining result) :
      PrefixTrace profile cap parent deadline observations before (letter :: remaining) result
  | enqueue {before middle : State query} {letter : Scalar} {remaining : List Scalar} {result : Result query} {id : Nat}
      (allowed : ¬deadline ≤ observations before.observations)
      (attempted : attempt profile cap (poll before) parent letter = some (.queued id middle))
      (tail : PrefixTrace profile cap parent deadline observations middle remaining result) :
      PrefixTrace profile cap parent deadline observations before (letter :: remaining) result

theorem run_trace {query : Query} (profile : Profile query) (cap parent deadline : Nat)
    (observations : ObservationSupply) (letters : List Scalar) (before : State query) (result : Result query)
    (ran : run profile cap parent deadline observations letters before = some result) :
    PrefixTrace profile cap parent deadline observations before letters result := by
  induction letters generalizing before with
  | nil =>
    have same := Option.some.inj ran
    exact same ▸ .done before
  | cons letter later ih =>
    by_cases expired : deadline ≤ observations before.observations
    · have found : some (.timeout (poll before) (letter :: later)) = some result := by
        simpa only [run, expired, ite_true] using ran
      exact Option.some.inj found ▸ .timeout before letter later expired
    · cases attempted : attempt profile cap (poll before) parent letter with
      | none => simp [run, expired, attempted] at ran
      | some decision =>
        cases decision with
        | duplicate actual =>
          exact .duplicate expired attempted (ih actual (by simpa [run, expired, attempted] using ran))
        | queued id actual =>
          exact .enqueue expired attempted (ih actual (by simpa [run, expired, attempted] using ran))
        | limit actual =>
          have found : some (.limit actual later) = some result := by simpa [run, expired, attempted] using ran
          exact Option.some.inj found ▸ .limit expired attempted

namespace Controls

def input : State RustSearchSuccessor.Controls.query := RustSearchSuccessor.Controls.start
def letter : Scalar := RustSearchWitness.Controls.ascii
def side := RustSearchInit.Controls.side

theorem no_representatives_no_polls :
    (expand side 1 0 0 (fun _ => 99) input).map
      (fun result => match result with | .complete after => (after.generated, after.observations) | _ => (99, 99)) =
        some (0, 0) := by decide +kernel

theorem first_poll_timeout_keeps_letter :
    (run side 1 0 0 (fun _ => 99) [letter] input).map
      (fun result => match result with
        | .timeout after remaining => (after.generated, after.observations, remaining.length)
        | _ => (99, 99, 99)) = some (0, 1, 1) := rfl

theorem later_poll_leaves_unprocessed_tail :
    (run side 2 0 1 (fun i => i) [letter, letter] input).map
      (fun result => match result with
        | .timeout after remaining => (after.generated, after.observations, remaining.length)
        | _ => (99, 99, 99)) = some (1, 2, 1) := rfl

end Controls

end RegexRel.RustSearchExpand
