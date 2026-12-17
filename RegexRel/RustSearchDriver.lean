module

public import RegexRel.RustSearchExpand

@[expose] public section

namespace RegexRel.RustSearchDriver

open RustSearchMachine RustSearchStorage RustSearchSuccessor
open RustSearchExpand (Ready PrefixTrace ObservationSupply poll)
open RustSearchInit (State initSearch)
open RustSearchWitness (reconstruct)

inductive Stop where
  | exhausted
  | found (word : List Scalar)
  | timeoutHead (id : Nat)
  | timeoutExpansion (id : Nat) (suffix : List Scalar)
  | stateLimit (id : Nat) (suffix : List Scalar)

structure Report (query : Query) where
  reason : Stop
  after : State query

/-- Queue exhaustion precedes the fuel guard and never polls the clock. -/
def drive {query : Query} (profile : Profile query) (cap deadline : Nat)
    (clock : ObservationSupply) : Nat → State query → Option (Report query)
  | fuel, before =>
    match queuePop before.store with
    | none => some ⟨.exhausted, before⟩
    | some (id, poppedStore) =>
      match fuel with
      | 0 => none
      | gas + 1 => do
        let state := poll {before with store := poppedStore}
        if deadline ≤ clock before.observations then
          pure ⟨.timeoutHead id, state⟩
        else
          let current ← nodeAt state.store id
          let matched ← queryBad query current.key
          if matched then
            let word ← reconstruct state.store id
            pure ⟨.found word, state⟩
          else
            let result ← RustSearchExpand.expand profile cap id deadline clock state
            match result with
            | .complete after => drive profile cap deadline clock gas after
            | .timeout after suffix => pure ⟨.timeoutExpansion id suffix, after⟩
            | .limit after suffix => pure ⟨.stateLimit id suffix, after⟩

def run {query : Query} (profile : Profile query) (cap deadline : Nat)
    (clock : ObservationSupply) : Option (Report query) := do
  let initial ← initSearch profile cap (RustSearchStorage.forCap cap)
  drive profile cap deadline clock cap initial

/-- Allocated node IDs are consecutive. The queue is exactly the suffix
that has been allocated and not yet popped. -/
def QueueImage {query : Query} (state : State query) (next : Nat) : Prop :=
  next ≤ state.store.nodes.length ∧
    state.store.queue = List.range' next (state.store.nodes.length - next)

def StoreSafe {query : Query} (profile : Profile query) (cap : Nat) (report : Report query) : Prop :=
  match report.reason with
  | .stateLimit _ _ => (∃ key, StoreWF (RustSearchStorage.forCap cap) report.after.store (some key)) ∧
      report.after.store.nodes.length = cap
  | _ => Ready profile cap report.after

theorem duplicate_shape {query : Query} (profile : Profile query)
    (cap parent : Nat) (before after : State query) (letter : Scalar)
    (ran : attempt profile cap before parent letter = some (.duplicate after)) :
    after.store = before.store := by
  unfold attempt at ran
  cases read : nodeAt before.store parent with
  | none => simp [read] at ran
  | some node =>
    cases next : step query profile node.key letter with
    | none => simp [read, next] at ran
    | some key =>
      cases inserted : visitedInsert (RustSearchStorage.forCap cap) before.store key with
      | none => simp [read, next, inserted] at ran
      | some decision =>
        obtain ⟨fresh, visited⟩ := decision
        cases fresh with
        | false =>
          have same : {before with generated := before.generated + 1} = after := by
            simpa [read, next, inserted] using ran
          have stores := congrArg (fun state : State query => state.store) same
          exact stores.symm
        | true =>
          by_cases full : cap ≤ visited.nodes.length
          · simp [read, next, inserted, full] at ran
          · cases appended : nodeAppend (RustSearchStorage.forCap cap) visited ⟨key, some (parent, letter)⟩ with
            | none => simp [read, next, inserted, full, appended] at ran
            | some made =>
              obtain ⟨id, arena⟩ := made
              cases pushed : queuePush (RustSearchStorage.forCap cap) arena id <;>
                simp [read, next, inserted, full, appended, pushed] at ran

private theorem enqueue_shape {query : Query} (profile : Profile query)
    (cap parent id : Nat) (before after : State query) (letter : Scalar)
    (ran : attempt profile cap before parent letter = some (.queued id after)) :
    id = before.store.nodes.length ∧ after.store.nodes.length = before.store.nodes.length + 1 ∧
      after.store.queue = before.store.queue ++ [id] := by
  unfold attempt at ran
  cases read : nodeAt before.store parent with
  | none => simp [read] at ran
  | some node =>
    cases next : step query profile node.key letter with
    | none => simp [read, next] at ran
    | some key =>
      let reserve := RustSearchStorage.forCap cap
      cases inserted : visitedInsert reserve before.store key with
      | none => simp [read, next, reserve, inserted] at ran
      | some decision =>
        obtain ⟨fresh, visited⟩ := decision
        cases fresh with
        | false => simp [read, next, reserve, inserted] at ran
        | true =>
          by_cases full : cap ≤ visited.nodes.length
          · simp [read, next, reserve, inserted, full] at ran
          · let child : Node query := ⟨key, some (parent, letter)⟩
            have room : visited.nodes.length < reserve.nodes := Nat.lt_of_not_ge full
            let arena := {visited with nodes := visited.nodes ++ [child]}
            have appended : nodeAppend reserve visited child = some (visited.nodes.length, arena) := by
              simp [nodeAppend, room, arena]
            cases pushed : queuePush reserve arena visited.nodes.length with
            | none => simp [read, next, reserve, inserted, full, child, appended, pushed] at ran
            | some queued =>
              have exactRun :
                  some (Attempt.queued visited.nodes.length {before with store := queued, generated := before.generated + 1}) =
                    some (Attempt.queued id after) := by
                simpa [read, next, reserve, inserted, full, child, appended, pushed] using ran
              obtain ⟨idEq, stateEq⟩ := Attempt.queued.inj (Option.some.inj exactRun)
              have previous := (store_frame reserve before.store visited).2.1 true key inserted
              have queueExact : queued.queue = arena.queue ++ [visited.nodes.length] := by
                unfold queuePush at pushed
                split at pushed <;> cases pushed
                rfl
              have nodeExact := (store_frame reserve arena queued).2.2.1 _ pushed
              subst after
              refine ⟨(idEq.symm.trans (congrArg List.length previous.1)), ?_, ?_⟩
              · rw [show queued.nodes = arena.nodes from nodeExact.1]
                simp [arena, previous.1]
              · rw [← idEq, show queued.queue = _ from queueExact]
                simp [arena, previous.2]

private def AfterQueue {query : Query} (result : RustSearchExpand.Result query) (next : Nat) : Prop :=
  match result with | .complete after => QueueImage after next | _ => True

private theorem queue_of_prefix {query : Query} {profile : Profile query} {cap parent deadline : Nat}
    {clock : ObservationSupply} {before : State query} {letters : List Scalar}
    {result : RustSearchExpand.Result query}
    (progress : PrefixTrace profile cap parent deadline clock before letters result) :
    ∀ next, QueueImage before next → AfterQueue result next := by
  induction progress with
  | done => exact fun _ ready => ready
  | timeout => exact fun _ _ => trivial
  | limit => exact fun _ _ => trivial
  | @duplicate before middle letter later result allowed attempted rest ih =>
    intro next ready
    apply ih next
    have equal := duplicate_shape _ _ _ _ _ _ attempted
    unfold QueueImage at ready ⊢
    rw [equal]
    exact ready
  | @enqueue before middle letter later result id allowed attempted rest ih =>
    intro next ready
    apply ih next
    obtain ⟨sameID, size, queue⟩ := enqueue_shape _ _ _ _ _ _ _ attempted
    obtain ⟨bound, image⟩ := ready
    unfold QueueImage
    refine ⟨by rw [size]; exact bound.trans (Nat.le_succ _), ?_⟩
    change middle.store.queue = before.store.queue ++ [id] at queue
    change id = before.store.nodes.length at sameID
    change middle.store.nodes.length = before.store.nodes.length + 1 at size
    rw [queue, image, sameID, size]
    have last : next + (before.store.nodes.length - next) = before.store.nodes.length := Nat.add_sub_of_le bound
    rw [show before.store.nodes.length + 1 - next = before.store.nodes.length - next + 1 by omega]
    simpa only [last, List.range'_one] using
      (List.range'_append_1 (s := next) (m := before.store.nodes.length - next) (n := 1))

private theorem pop_ready {query : Query} (profile : Profile query) (cap : Nat)
    (before : State query) (head : Nat) (tail : List Nat)
    (safe : Ready profile cap before) (shape : before.store.queue = head :: tail) :
    Ready profile cap (poll {before with store := {before.store with queue := tail}}) := by
  have shrank : tail.length ≤ before.store.queue.length := by rw [shape]; simp
  let former := safe.store
  refine ⟨⟨former.nodesFit, former.keysFit, shrank.trans former.queueFits, former.uniqueNodes,
    former.uniqueKeys, former.admitted, ?_, former.synchronized, former.pendingNew⟩,
    ⟨safe.parents.root, safe.parents.child⟩, ⟨safe.edges.initialized, safe.edges.connected⟩,
    safe.counts, shrank.trans safe.queue⟩
  intro id used
  exact former.queued id (shape ▸ List.mem_cons_of_mem head used)

private theorem pop_has_node {query : Query} (store : Store query) (id : Nat)
    (inside : id < store.nodes.length) : ∃ node, nodeAt store id = some node :=
  ⟨store.nodes[id], List.getElem?_eq_getElem inside⟩

structure HeadVisit {query : Query} (profile : Profile query) (cap next : Nat)
    (before active : State query) : Prop where
  beforeReady : Ready profile cap before
  ready : Ready profile cap active
  present : next < before.store.nodes.length
  image : QueueImage active (next + 1)
  popped : active = poll {before with store :=
    {before.store with queue := List.range' (next + 1) (before.store.nodes.length - (next + 1))}}

inductive DriverTrace {query : Query} (profile : Profile query) (cap deadline : Nat)
    (clock : ObservationSupply) : State query → Nat → Report query → Prop where
  | exhausted (before : State query) (next : Nat) (ready : Ready profile cap before)
      (queue : QueueImage before next) (empty : before.store.queue = []) :
      DriverTrace profile cap deadline clock before next ⟨.exhausted, before⟩
  | headTimeout {before active : State query} {next : Nat}
      (visit : HeadVisit profile cap next before active) (expired : deadline ≤ clock before.observations) :
      DriverTrace profile cap deadline clock before next ⟨.timeoutHead next, active⟩
  | found {before active : State query} {next : Nat} {word : List Scalar} {node : Node query}
      (visit : HeadVisit profile cap next before active)
      (fetched : nodeAt active.store next = some node)
      (reconstructed : reconstruct active.store next = some word)
      (bad : semanticBad query profile (meaning query node.key) = true) :
      DriverTrace profile cap deadline clock before next ⟨.found word, active⟩
  | expansionTimeout {before active after : State query} {next : Nat} {suffix : List Scalar}
      {node : Node query} {labels : List RustAstAdapter.CheckedSet}
      (visit : HeadVisit profile cap next before active)
      (fetched : nodeAt active.store next = some node)
      (outgoing : RustSearchExpand.outgoing query node.key = some labels)
      (scan : RustSearchExpand.PrefixTrace profile cap next deadline clock active
        (RustSearchExpand.representatives labels) (.timeout after suffix)) :
      DriverTrace profile cap deadline clock before next ⟨.timeoutExpansion next suffix, after⟩
  | stateLimit {before active after : State query} {next : Nat} {suffix : List Scalar}
      {node : Node query} {labels : List RustAstAdapter.CheckedSet}
      (visit : HeadVisit profile cap next before active)
      (fetched : nodeAt active.store next = some node)
      (outgoing : RustSearchExpand.outgoing query node.key = some labels)
      (scan : RustSearchExpand.PrefixTrace profile cap next deadline clock active
        (RustSearchExpand.representatives labels) (.limit after suffix)) :
      DriverTrace profile cap deadline clock before next ⟨.stateLimit next suffix, after⟩
  | advance {before active after : State query} {next : Nat} {report : Report query}
      {node : Node query} {labels : List RustAstAdapter.CheckedSet}
      (visit : HeadVisit profile cap next before active)
      (fetched : nodeAt active.store next = some node)
      (rejected : semanticBad query profile (meaning query node.key) = false)
      (outgoing : RustSearchExpand.outgoing query node.key = some labels)
      (scan : RustSearchExpand.PrefixTrace profile cap next deadline clock active
        (RustSearchExpand.representatives labels) (.complete after))
      (rest : DriverTrace profile cap deadline clock after (next + 1) report) :
      DriverTrace profile cap deadline clock before next report

theorem run_with_counted_trace {query : Query} (profile : Profile query) (cap deadline fanout wordLimit : Nat)
    (clock : ObservationSupply) (positive : 0 < cap)
    (arithmetic : cap * fanout ≤ wordLimit)
    (bounds : ∀ key labels, Valid query key → RustSearchExpand.outgoing query key = some labels →
      2 + 2 * RustNfaOutgoing.intervals labels ≤ fanout) :
    ∃ report initial, run profile cap deadline clock = some report ∧ StoreSafe profile cap report ∧
      (∃ key, initial.store = RustSearchInit.rootStore key) ∧
      initial.generated = 0 ∧ initial.observations = 0 ∧
      DriverTrace profile cap deadline clock initial 0 report := by
  have walks (fuel : Nat) : ∀ (before : State query) next,
      Ready profile cap before → QueueImage before next →
      cap - next ≤ fuel → before.generated + (cap - next) * fanout ≤ wordLimit →
      ∃ report, drive profile cap deadline clock fuel before = some report ∧ StoreSafe profile cap report ∧
        DriverTrace profile cap deadline clock before next report := by
    induction fuel with
    | zero =>
      intro before next safe shape remaining budget
      have atCap : before.store.nodes.length ≤ cap := safe.store.nodesFit
      have none : before.store.queue = [] := by rw [shape.2]; simp [show before.store.nodes.length - next = 0 by omega]
      exact ⟨⟨.exhausted, before⟩, by simp [drive, queuePop, none], safe, .exhausted before next safe shape none⟩
    | succ fuel ih =>
      intro before next safe shape remaining budget
      by_cases empty : before.store.queue = []
      · exact ⟨⟨.exhausted, before⟩, by simp [drive, queuePop, empty], safe, .exhausted before next safe shape empty⟩
      have present : next < before.store.nodes.length := by
        by_contra absent
        apply empty
        rw [shape.2]
        simp [show before.store.nodes.length - next = 0 by omega]
      let tail := List.range' (next + 1) (before.store.nodes.length - (next + 1))
      have upcoming : before.store.queue = next :: tail := by
        rw [shape.2, show before.store.nodes.length - next = (before.store.nodes.length - (next + 1)) + 1 by omega]
        rfl
      let polled := poll {before with store := {before.store with queue := tail}}
      have popped := (queue_push_pop_contract (RustSearchStorage.forCap cap) before.store next).2.2 _ _ upcoming
      have safePolled : Ready profile cap polled := pop_ready profile cap before next tail safe upcoming
      have shapePolled : QueueImage polled (next + 1) := ⟨present, rfl⟩
      have visit : HeadVisit profile cap next before polled := ⟨safe, safePolled, present, shapePolled, rfl⟩
      by_cases expires : deadline ≤ clock before.observations
      · exact ⟨⟨.timeoutHead next, polled⟩, by simp [drive, popped, expires, polled], safePolled, .headTimeout visit expires⟩
      obtain ⟨node, fetched⟩ := pop_has_node polled.store next present
      have included := List.mem_of_getElem? fetched
      have valid : Valid query node.key :=
        safePolled.store.admitted node.key ((safePolled.store.synchronized node.key).mpr
          (Or.inl (List.mem_map_of_mem included)))
      have classified := queryBad_correct query profile node.key valid
      by_cases found : semanticBad query profile (meaning query node.key) = true
      · obtain ⟨word, witness, _⟩ := RustSearchWitness.reconstruct_admitted polled.store safePolled.parents next present
        exact ⟨⟨.found word, polled⟩, by rw [drive]; simp [popped, expires, ← show polled = poll _ from rfl,
          fetched, classified, found, witness], safePolled, .found visit fetched witness found⟩
      · have absent : semanticBad query profile (meaning query node.key) = false := Bool.eq_false_iff.mpr found
        have atCap : before.store.nodes.length ≤ cap := safe.store.nodesFit
        have hasTime : 0 < cap - next := by omega
        have firstBudget : polled.generated + fanout ≤ wordLimit := by
          have enough : fanout ≤ (cap - next) * fanout := by
            simpa only [Nat.one_mul] using Nat.mul_le_mul_right fanout (show 1 ≤ cap - next by omega)
          exact (Nat.add_le_add_left enough _).trans budget
        have room : ∀ labels, RustSearchExpand.outgoing query node.key = some labels →
            polled.generated + (2 + 2 * RustNfaOutgoing.intervals labels) ≤ wordLimit :=
          fun labels runs => (Nat.add_le_add_left (bounds node.key labels valid runs) _).trans firstBudget
        obtain ⟨labels, result, outgoing, executed, account⟩ := RustSearchExpand.expand_contract profile cap next
          deadline wordLimit clock polled node safePolled fetched room
        have ran : RustSearchExpand.run profile cap next deadline clock (RustSearchExpand.representatives labels) polled =
            some result := by simpa [RustSearchExpand.expand, fetched, outgoing] using executed
        have trace := RustSearchExpand.run_trace profile cap next deadline clock _ polled _ ran
        cases result with
        | timeout after suffix =>
          exact ⟨⟨.timeoutExpansion next suffix, after⟩,
            by rw [drive]; simp [popped, expires, ← show polled = poll _ from rfl, fetched, classified, absent, executed],
            account.1, .expansionTimeout visit fetched outgoing trace⟩
        | limit after suffix =>
          obtain ⟨pending, _, done, stopped, _, _, _, full⟩ := account
          exact ⟨⟨.stateLimit next suffix, after⟩,
            by rw [drive]; simp [popped, expires, ← show polled = poll _ from rfl, fetched, classified, absent, executed],
            ⟨pending, full⟩, .stateLimit visit fetched outgoing trace⟩
        | complete after =>
          have shapeAfter := queue_of_prefix trace (next + 1) shapePolled
          have adjust : (cap - next) = (cap - (next + 1)) + 1 := by omega
          have space : cap - (next + 1) ≤ fuel := by omega
          have budgetAfter : after.generated + (cap - (next + 1)) * fanout ≤ wordLimit := by
            have calls := (RustSearchExpand.length_bound labels).trans (bounds _ _ valid outgoing)
            have count := account.2.2.1
            rw [adjust, Nat.add_mul, Nat.one_mul] at budget
            change after.generated = before.generated + _ at count
            omega
          obtain ⟨report, finished, sound, rest⟩ := ih after (next + 1) account.1 shapeAfter space budgetAfter
          exact ⟨report, by rw [drive]; simp [popped, expires, ← show polled = poll _ from rfl,
            fetched, classified, absent, executed, finished], sound, .advance visit fetched absent outgoing trace rest⟩
  obtain ⟨key, initial, begins, image, capFit, storage, valid, semantics, parents, edges, witness, generated, polls⟩ :=
    RustSearchInit.initialize_contract profile cap (RustSearchStorage.forCap cap) positive
      (RustSearchInit.cap_reserves cap positive)
  have ready : Ready profile cap initial := ⟨storage, parents, edges,
    by rw [image]; rfl, by rw [image]; exact Nat.le_refl _⟩
  have queued : QueueImage initial 0 := by unfold QueueImage; rw [image]; exact ⟨Nat.zero_le _, rfl⟩
  have amount : initial.generated + (cap - 0) * fanout ≤ wordLimit := by simpa [generated] using arithmetic
  obtain ⟨report, executes, safe, traced⟩ := walks cap initial 0 ready queued (Nat.sub_le _ _) amount
  exact ⟨report, initial, by simp [run, begins, executes], safe, ⟨key, by rw [image]⟩,
    generated, polls, traced⟩

theorem run_with_trace {query : Query} (profile : Profile query) (cap deadline fanout wordLimit : Nat)
    (clock : ObservationSupply) (positive : 0 < cap)
    (arithmetic : cap * fanout ≤ wordLimit)
    (bounds : ∀ key labels, Valid query key → RustSearchExpand.outgoing query key = some labels →
      2 + 2 * RustNfaOutgoing.intervals labels ≤ fanout) :
    ∃ report initial, run profile cap deadline clock = some report ∧ StoreSafe profile cap report ∧
      (∃ key, initial.store = RustSearchInit.rootStore key) ∧
      DriverTrace profile cap deadline clock initial 0 report := by
  obtain ⟨report, initial, ran, safe, root, _, _, trace⟩ :=
    run_with_counted_trace profile cap deadline fanout wordLimit clock positive arithmetic bounds
  exact ⟨report, initial, ran, safe, root, trace⟩

theorem run_admitted {query : Query} (profile : Profile query) (cap deadline fanout wordLimit : Nat)
    (clock : ObservationSupply) (positive : 0 < cap)
    (arithmetic : cap * fanout ≤ wordLimit)
    (bounds : ∀ key labels, Valid query key → RustSearchExpand.outgoing query key = some labels →
      2 + 2 * RustNfaOutgoing.intervals labels ≤ fanout) :
    ∃ report, run profile cap deadline clock = some report ∧ StoreSafe profile cap report := by
  obtain ⟨report, _, ran, safe, _, _⟩ := run_with_trace profile cap deadline fanout wordLimit clock positive arithmetic bounds
  exact ⟨report, ran, safe⟩

theorem run_store_safe {query : Query} (profile : Profile query) (cap deadline fanout wordLimit : Nat)
    (clock : ObservationSupply) (positive : 0 < cap) (arithmetic : cap * fanout ≤ wordLimit)
    (bounds : ∀ key labels, Valid query key → RustSearchExpand.outgoing query key = some labels →
      2 + 2 * RustNfaOutgoing.intervals labels ≤ fanout)
    (report : Report query) (ran : run profile cap deadline clock = some report) :
    StoreSafe profile cap report := by
  obtain ⟨actual, executed, safe⟩ := run_admitted profile cap deadline fanout wordLimit clock positive arithmetic bounds
  exact Option.some.inj (executed.symm.trans ran) ▸ safe

theorem run_control_projection {query : Query} (profile : Profile query) (cap deadline : Nat)
    (clock : ObservationSupply) (before : State query) (fuel : Nat) :
    (before.store.queue = [] → drive profile cap deadline clock fuel before = some ⟨.exhausted, before⟩) ∧
    (∀ id tail, before.store.queue = id :: tail → deadline ≤ clock before.observations →
      drive profile cap deadline clock (fuel + 1) before =
        some ⟨.timeoutHead id, poll {before with store := {before.store with queue := tail}}⟩) := by
  refine ⟨fun empty => by cases fuel <;> simp [drive, queuePop, empty], ?_⟩
  intro id tail next expired
  simp [drive, queuePop, next, expired]

namespace Controls

open RustSearchInit.Controls (noEdges side)

theorem empty_witness :
    (run (query := .single noEdges) side 1 1 (fun _ => 0)).map
      (fun report => match report.reason with
        | .found [] => (true, report.after.generated, report.after.observations)
        | _ => (false, 0, 0)) = some (true, 0, 1) := by decide +kernel

theorem deadline_precedes_empty_witness :
    (run (query := .single noEdges) side 1 1 (fun _ => 1)).map
      (fun report => match report.reason with
        | .timeoutHead id => (id == 0, report.after.generated, report.after.observations)
        | _ => (false, 0, 0)) = some (true, 0, 1) := by decide +kernel

theorem empty_product_exhausts_without_another_poll :
    (run (query := .product .equivalence noEdges noEdges) (side, side) 1 1 (fun i => i)).map
      (fun report => match report.reason with
        | .exhausted => (true, report.after.generated, report.after.observations)
        | _ => (false, 0, 0)) = some (true, 0, 1) := by decide +kernel

end Controls

end RegexRel.RustSearchDriver
