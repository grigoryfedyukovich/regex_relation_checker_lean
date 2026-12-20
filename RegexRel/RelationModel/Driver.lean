module

public import RegexRel.RustSearchRegionComplete

@[expose] public section

namespace RegexRel.RelationModel

open RustSearchMachine RustSearchStorage
open RustSearchInit (State rootStore initSearch)
open RustSearchExpand (ObservationSupply Ready poll representatives)
open RustSearchDriver (Report DriverTrace HeadVisit QueueImage)
open RustSearchResources (Definitive fanout keyBudget outgoing_bound)
open RustSearchSuccessor (Attempt attempt)
open RustSearchWitness (reconstruct)

/-- The ideal queue admits the child at its first occurrence, in representative order. -/
def freshChild {query : Query} (before : State query) (parent : Nat) (letter : Scalar)
    (key : Key query) : State query :=
  { before with
    store := ⟨before.store.nodes ++ [⟨key, some (parent, letter)⟩],
      before.store.visited ++ [key], before.store.queue ++ [before.store.nodes.length]⟩
    generated := before.generated + 1 }

def idealStep {query : Query} (profile : Profile query) (parent : Nat) (before : State query)
    (letter : Scalar) : Option (State query) := do
  let node ← nodeAt before.store parent
  let key ← step query profile node.key letter
  if visitedLookup before.store key then
    pure {before with generated := before.generated + 1}
  else
    pure (freshChild before parent letter key)

def idealScan {query : Query} (profile : Profile query) (parent : Nat) :
    List Scalar → State query → Option (State query)
  | [], before => some before
  | letter :: rest, before => do
    let advanced ← idealStep profile parent (poll before) letter
    idealScan profile parent rest advanced

/-- A nonempty head and each examined representative contribute one poll. The
ideal run counts polls without consulting a deadline or a caller's capacity. -/
def idealDrive {query : Query} (profile : Profile query) : Nat → State query → Option (Report query)
  | fuel, before =>
    match queuePop before.store with
    | none => some ⟨.exhausted, before⟩
    | some (id, popped) =>
      match fuel with
      | 0 => none
      | gas + 1 => do
        let active := poll {before with store := popped}
        let node ← nodeAt active.store id
        let hit ← queryBad query node.key
        if hit then
          let word ← reconstruct active.store id
          pure ⟨.found word, active⟩
        else
          let labels ← RustSearchExpand.outgoing query node.key
          let after ← idealScan profile id (representatives labels) active
          idealDrive profile gas after

def idealRun {query : Query} (profile : Profile query) : Option (Report query) := do
  let key ← start query profile
  idealDrive profile (keyBudget query) ⟨rootStore key, 0, 0⟩

/-- The independently computed visit prefix fits when all its distinct keys fit
and each of its required polls falls strictly before the deadline. -/
def Fit {query : Query} (profile : Profile query) (cap deadline : Nat)
    (clock : ObservationSupply) : Prop :=
  ∃ ideal, idealRun profile = some ideal ∧ ideal.after.store.visited.length ≤ cap ∧
    ∀ i < ideal.after.observations, clock i < deadline

private def counted {query : Query} (before : State query) : State query :=
  {before with generated := before.generated + 1}

private def pendingKey {query : Query} (before : State query) (key : Key query) : State query :=
  { counted before with store := {before.store with visited := before.store.visited ++ [key]} }

private theorem attempt_normal {query : Query} (profile : Profile query) (cap parent : Nat)
    (before : State query) (letter : Scalar) (node : Node query) (key : Key query)
    (selected : nodeAt before.store parent = some node)
    (computed : step query profile node.key letter = some key)
    (counts : before.store.visited.length = before.store.nodes.length)
    (queueFits : before.store.queue.length ≤ before.store.nodes.length)
    (room : before.store.nodes.length ≤ cap) :
    attempt profile cap before parent letter =
      if visitedLookup before.store key then some (.duplicate (counted before))
      else if before.store.nodes.length < cap then
        some (.queued before.store.nodes.length (freshChild before parent letter key))
      else some (.limit (pendingKey before key)) := by
  cases seen : visitedLookup before.store key with
  | true => simp [attempt, selected, computed, visitedInsert, seen, counted]
  | false =>
    have table : before.store.visited.length < cap + 1 := by omega
    by_cases room' : before.store.nodes.length < cap
    · have queueRoom : before.store.queue.length < cap := queueFits.trans_lt room'
      simp [attempt, selected, computed, visitedInsert, seen, forCap, table, room',
        Nat.not_le_of_gt room', nodeAppend, queuePush, queueRoom, freshChild]
    · have full : cap ≤ before.store.nodes.length := Nat.le_of_not_gt room'
      simp [attempt, selected, computed, visitedInsert, seen, forCap, table, room', full, pendingKey, counted]

private theorem valid_at {query : Query} {profile : Profile query} {cap : Nat}
    {before : State query} (ready : Ready profile cap before) {id : Nat} {node : Node query}
    (read : nodeAt before.store id = some node) : Valid query node.key :=
  ready.store.admitted node.key ((ready.store.synchronized node.key).mpr
    (Or.inl (List.mem_map_of_mem (List.mem_of_getElem? read))))

private theorem init_root {query : Query} (profile : Profile query) (cap : Nat) (positive : 0 < cap)
    (key : Key query) (starts : start query profile = some key) :
    initSearch profile cap (forCap cap) = some ⟨rootStore key, 0, 0⟩ := by
  simp [initSearch, forCap, positive, starts, visitedInsert, visitedLookup, RustSearchInit.empty,
    nodeAppend, queuePush, rootStore]

@[local simp] private theorem poll_store {query : Query} (state : State query) :
    (poll state).store = state.store := rfl

private theorem fresh_queue_image {query : Query} {before : State query} {next parent : Nat}
    (letter : Scalar) (key : Key query) (image : QueueImage before next) :
    QueueImage (freshChild (poll before) parent letter key) next := by
  obtain ⟨bound, image⟩ := image
  unfold QueueImage
  simp only [freshChild, poll_store, List.length_append, List.length_singleton]
  refine ⟨bound.trans (Nat.le_succ _), ?_⟩
  rw [image, show before.store.nodes.length + 1 - next = before.store.nodes.length - next + 1 by omega]
  simpa only [Nat.add_sub_of_le bound, List.range'_one] using
    List.range'_append_1 (s := next) (m := before.store.nodes.length - next) (n := 1)

private theorem attempt_success {query : Query} {profile : Profile query} {cap parent : Nat}
    {before : State query} {node : Node query} {letter : Scalar} {decision : Attempt query}
    (ready : Ready profile cap before) (selected : nodeAt before.store parent = some node)
    (executed : attempt profile cap (poll before) parent letter = some decision) :
    match decision with
    | .limit _ => True
    | .duplicate after | .queued _ after =>
      Ready profile cap after ∧ RustSearchExpand.PrefixCells before after ∧
      after.observations = before.observations + 1 ∧
      idealStep profile parent (poll before) letter = some after ∧
      (∀ next, QueueImage before next → QueueImage after next) ∧
      ∀ cap', after.store.nodes.length ≤ cap' →
        attempt profile cap' (poll before) parent letter = some decision := by
  obtain ⟨key, computed, _, _, duplicate, _, fresh⟩ :=
    RustSearchSuccessor.successor_contract profile cap (before.generated + 1) (poll before) parent
      node letter ready.store ready.parents ready.edges selected ready.counts ready.queue (Nat.lt_succ_self _)
  have norm := attempt_normal profile cap parent (poll before) letter node key selected computed
    ready.counts ready.queue ready.store.nodesFit
  cases seen : visitedLookup before.store key with
  | true =>
    have same : Attempt.duplicate (counted (poll before)) = decision :=
      Option.some.inj (by simpa [seen] using norm.symm.trans executed)
    subst decision
    refine ⟨⟨ready.store, ready.parents, ready.edges, ready.counts, ready.queue⟩,
      ⟨Nat.le_refl _, fun _ _ => rfl⟩, rfl, ?_, fun _ image => image, ?_⟩
    · simp [idealStep, poll, counted, selected, computed, seen]
    · intro cap' fits
      simpa [seen] using attempt_normal profile cap' parent (poll before) letter node key selected computed
        ready.counts ready.queue fits
  | false =>
    by_cases room : before.store.nodes.length < cap
    · have unseen : key ∉ before.store.visited := fun member =>
        Bool.noConfusion (((visited_lookup_exact _ _).mpr member).symm.trans seen)
      obtain ⟨after, queued, store, parents, edges, _, cells, size, visited, queue, _, time⟩ := fresh unseen room
      have same := Option.some.inj (queued.symm.trans executed)
      subst decision
      have counts : after.store.visited.length = after.store.nodes.length := by
        rw [visited, size, List.length_append, List.length_singleton]
        exact congrArg (· + 1) ready.counts
      have queueFits : after.store.queue.length ≤ after.store.nodes.length := by
        rw [queue, size, List.length_append, List.length_singleton]
        exact Nat.add_le_add_right ready.queue 1
      change after.store.nodes.length = before.store.nodes.length + 1 at size
      have afterIs : freshChild (poll before) parent letter key = after := by
        have same : Attempt.queued before.store.nodes.length (freshChild (poll before) parent letter key) =
            Attempt.queued before.store.nodes.length after :=
          Option.some.inj (by simpa [seen, room] using norm.symm.trans queued)
        exact (Attempt.queued.inj same).2
      refine ⟨⟨store, parents, edges, counts, queueFits⟩, ⟨by omega, cells⟩, time, ?_, ?_, ?_⟩
      · simp [idealStep, selected, computed, poll, seen, ← afterIs]
      · intro next image
        rw [← afterIs]
        exact fresh_queue_image letter key image
      · intro cap' fits
        have enough : before.store.nodes.length < cap' := by omega
        have norm' := attempt_normal profile cap' parent (poll before) letter node key selected computed
          ready.counts ready.queue enough.le
        simpa [seen, enough, afterIs] using norm'
    · have same : Attempt.limit (pendingKey (poll before) key) = decision :=
        Option.some.inj (by simpa [seen, room] using norm.symm.trans executed)
      subst decision
      trivial

private def ScanMatch {query : Query} (profile : Profile query) (cap parent : Nat)
    (before : State query) (letters : List Scalar) : RustSearchExpand.Result query → Prop
  | .complete after =>
    ∀ (node : Node query), Ready profile cap before → nodeAt before.store parent = some node →
      Ready profile cap after ∧ RustSearchExpand.PrefixCells before after ∧
      after.observations = before.observations + letters.length ∧
      idealScan profile parent letters before = some after ∧
      (∀ next, QueueImage before next → QueueImage after next) ∧
      ∀ cap' deadline' (clock' : ObservationSupply), after.store.nodes.length ≤ cap' →
        (∀ i, before.observations ≤ i → i < after.observations → clock' i < deadline') →
        RustSearchExpand.run profile cap' parent deadline' clock' letters before = some (.complete after)
  | _ => True

private theorem match_scan {query : Query} {profile : Profile query} {cap parent deadline : Nat}
    {clock : ObservationSupply} {before : State query} {letters : List Scalar}
    {result : RustSearchExpand.Result query}
    (trace : RustSearchExpand.PrefixTrace profile cap parent deadline clock before letters result) :
    ScanMatch profile cap parent before letters result := by
  induction trace with
  | done before =>
    intro _ ready _
    exact ⟨ready, ⟨Nat.le_refl _, fun _ _ => rfl⟩, by simp, rfl, fun _ image => image, fun _ _ _ _ _ => rfl⟩
  | timeout => trivial
  | limit => trivial
  | @duplicate before middle letter rest outcome _ attempted _ ih =>
    cases outcome with
    | timeout | limit => trivial
    | complete after =>
      intro node ready selected
      have piece := attempt_success ready selected attempted
      obtain ⟨middleReady, frame, observed, ideal, image, replay⟩ := piece
      have inside := (List.getElem?_eq_some_iff.mp selected).1
      obtain ⟨afterReady, later, counted, idealTail, imageTail, replayTail⟩ :=
        ih node middleReady ((frame.2 parent inside).trans selected)
      refine ⟨afterReady, frame.trans later, ?_, by simp [idealScan, ideal, idealTail], fun j h => imageTail j (image j h), ?_⟩
      · simp only [List.length_cons]; omega
      · intro cap' deadline' clock' fits timely
        have allowed := timely before.observations (Nat.le_refl _) (by omega)
        have more : ∀ i, middle.observations ≤ i → i < after.observations → clock' i < deadline' :=
          fun i past upto => timely i (by omega) upto
        simp [RustSearchExpand.run, Nat.not_le_of_gt allowed, replay cap' (later.1.trans fits),
          replayTail cap' deadline' clock' fits more]
  | @enqueue before middle letter rest outcome id _ attempted _ ih =>
    cases outcome with
    | timeout | limit => trivial
    | complete after =>
      intro node ready selected
      have piece := attempt_success ready selected attempted
      obtain ⟨middleReady, frame, observed, ideal, image, replay⟩ := piece
      have inside := (List.getElem?_eq_some_iff.mp selected).1
      obtain ⟨afterReady, later, counted, idealTail, imageTail, replayTail⟩ :=
        ih node middleReady ((frame.2 parent inside).trans selected)
      refine ⟨afterReady, frame.trans later, ?_, by simp [idealScan, ideal, idealTail], fun j h => imageTail j (image j h), ?_⟩
      · simp only [List.length_cons]; omega
      · intro cap' deadline' clock' fits timely
        have allowed := timely before.observations (Nat.le_refl _) (by omega)
        have more : ∀ i, middle.observations ≤ i → i < after.observations → clock' i < deadline' :=
          fun i past upto => timely i (by omega) upto
        simp [RustSearchExpand.run, Nat.not_le_of_gt allowed, replay cap' (later.1.trans fits),
          replayTail cap' deadline' clock' fits more]

private theorem scan_timing {query : Query} {profile : Profile query} {cap parent deadline : Nat}
    {clock : ObservationSupply} {before : State query} {letters : List Scalar}
    {result : RustSearchExpand.Result query}
    (trace : RustSearchExpand.PrefixTrace profile cap parent deadline clock before letters result) :
    match result with
    | .complete after =>
      ∀ node, Ready profile cap before → nodeAt before.store parent = some node →
      RustSearchExpand.run profile cap parent deadline clock letters before = some (.complete after) ∧
      (∀ i, before.observations ≤ i → i < after.observations → clock i < deadline)
    | _ => True := by
  induction trace with
  | done => exact fun _ _ _ => ⟨rfl, fun _ past within => (Nat.not_lt_of_ge past within).elim⟩
  | timeout | limit => trivial
  | @duplicate before middle letter rest outcome allowed attempted _ ih =>
    cases outcome with
    | timeout | limit => trivial
    | complete after =>
      intro node ready selected
      obtain ⟨middleReady, cells, counted, _⟩ := attempt_success ready selected attempted
      have inside := (List.getElem?_eq_some_iff.mp selected).1
      obtain ⟨executed, timely⟩ := ih node middleReady ((cells.2 parent inside).trans selected)
      refine ⟨by simp [RustSearchExpand.run, allowed, attempted, executed], ?_⟩
      intro i past within
      by_cases equal : i = before.observations
      · exact equal ▸ Nat.lt_of_not_ge allowed
      · exact timely i (by omega) within
  | @enqueue before middle letter rest outcome id allowed attempted _ ih =>
    cases outcome with
    | timeout | limit => trivial
    | complete after =>
      intro node ready selected
      obtain ⟨middleReady, cells, counted, _⟩ := attempt_success ready selected attempted
      have inside := (List.getElem?_eq_some_iff.mp selected).1
      obtain ⟨executed, timely⟩ := ih node middleReady ((cells.2 parent inside).trans selected)
      refine ⟨by simp [RustSearchExpand.run, allowed, attempted, executed], ?_⟩
      intro i past within
      by_cases equal : i = before.observations
      · exact equal ▸ Nat.lt_of_not_ge allowed
      · exact timely i (by omega) within

private theorem match_driver {query : Query} {profile : Profile query} {cap deadline next : Nat}
    {clock : ObservationSupply} {before : State query} {report : Report query}
    (trace : DriverTrace profile cap deadline clock before next report) (image : QueueImage before next)
    (done : Definitive report) :
    before.store.nodes.length ≤ report.after.store.nodes.length ∧
    before.observations ≤ report.after.observations ∧
    (∀ fuel, report.after.store.nodes.length - next ≤ fuel →
      idealDrive profile fuel before = some report) ∧
    (∀ cap' deadline' (clock' : ObservationSupply) fuel,
      report.after.store.nodes.length ≤ cap' → report.after.store.nodes.length - next ≤ fuel →
      (∀ i, before.observations ≤ i → i < report.after.observations → clock' i < deadline') →
      RustSearchDriver.drive profile cap' deadline' clock' fuel before = some report) ∧
    ∀ fuel, RustSearchDriver.drive profile cap deadline clock fuel before = some report →
      ∀ i, before.observations ≤ i → i < report.after.observations → clock i < deadline := by
  have pop {before active : State query} {next : Nat}
      (visit : HeadVisit profile cap next before active) (image : QueueImage before next) :
      ∃ popped, queuePop before.store = some (next, popped) ∧
        active = poll {before with store := popped} := by
    let tail := List.range' (next + 1) (before.store.nodes.length - (next + 1))
    have upcoming : before.store.queue = next :: tail := by
      have present := visit.present
      rw [image.2, show before.store.nodes.length - next = (before.store.nodes.length - (next + 1)) + 1 by omega]
      rfl
    exact ⟨{before.store with queue := tail}, by simp [queuePop, upcoming], visit.popped⟩
  -- The image of the pre-pop queue is supplied by the root and maintained by each scan.
  revert image done
  induction trace with
  | exhausted before next ready shape empty =>
    intro _ _
    exact ⟨Nat.le_refl _, Nat.le_refl _, fun fuel _ => by cases fuel <;> simp [idealDrive, queuePop, empty],
      fun _ _ _ fuel _ _ _ => by cases fuel <;> simp [RustSearchDriver.drive, queuePop, empty],
      fun _ _ _ past within => (Nat.not_lt_of_ge past within).elim⟩
  | headTimeout | expansionTimeout | stateLimit =>
    intro _ impossible
    exact False.elim impossible
  | @found before active next word node visit fetched rebuilt hit =>
    intro image _
    obtain ⟨popped, poppedExact, polled⟩ := pop visit image
    have size : active.store.nodes.length = before.store.nodes.length := by rw [visit.popped]; rfl
    have time : active.observations = before.observations + 1 := by rw [visit.popped]; rfl
    have present := visit.present
    have hitExact := (queryBad_correct query profile node.key (valid_at visit.ready fetched)).trans (congrArg some hit)
    refine ⟨size.ge, by change before.observations ≤ active.observations; omega, ?_, ?_, ?_⟩
    · intro fuel enough
      change active.store.nodes.length - next ≤ fuel at enough
      cases fuel with
      | zero => omega
      | succ fuel =>
        rw [idealDrive]
        simp [poppedExact, ← polled, fetched, hitExact, rebuilt]
    · intro cap' deadline' clock' fuel _ enough timely
      change active.store.nodes.length - next ≤ fuel at enough
      change ∀ i, before.observations ≤ i → i < active.observations → clock' i < deadline' at timely
      have allows := timely _ (Nat.le_refl _) (by omega)
      cases fuel with
      | zero => omega
      | succ fuel =>
        rw [RustSearchDriver.drive]
        simp [poppedExact, ← polled, fetched, hitExact, rebuilt, Nat.not_le_of_gt allows]
    · intro fuel executed i past within
      rw [RustSearchDriver.drive] at executed
      cases fuel with
      | zero => simp [poppedExact] at executed
      | succ fuel =>
        by_contra late
        change i < active.observations at within
        have equal : i = before.observations := by omega
        have expired : deadline ≤ clock before.observations := by simpa [equal] using Nat.le_of_not_gt late
        simp [poppedExact, expired] at executed
  | @advance before active after next report node labels visit fetched rejected emits scan rest ih =>
    intro image done
    obtain ⟨_, frame, clocks, idealScanRan, imageAfter, replayScan⟩ := match_scan scan node visit.ready fetched
    obtain ⟨later, timeLater, idealRest, replayRest, originalRest⟩ := ih (imageAfter _ visit.image) done
    obtain ⟨popped, poppedExact, polled⟩ := pop visit image
    have size : active.store.nodes.length = before.store.nodes.length := by rw [visit.popped]; rfl
    have time : active.observations = before.observations + 1 := by rw [visit.popped]; rfl
    have present := visit.present
    have rejectedExact := (queryBad_correct query profile node.key (valid_at visit.ready fetched)).trans
      (congrArg some rejected)
    have grown := frame.1.trans later
    refine ⟨size.ge.trans grown, by omega, ?_, ?_, ?_⟩
    · intro fuel enough
      cases fuel with
      | zero => omega
      | succ fuel =>
        have tailEnough : report.after.store.nodes.length - (next + 1) ≤ fuel := by omega
        rw [idealDrive]
        simp [poppedExact, ← polled, fetched, rejectedExact, emits, idealScanRan, idealRest fuel tailEnough]
    · intro cap' deadline' clock' fuel allowedKeys enough timely
      have allows := timely _ (Nat.le_refl _) (by omega)
      have scanTimely : ∀ i, active.observations ≤ i → i < after.observations → clock' i < deadline' :=
        fun i past upto => timely i (by omega) (by omega)
      have tailTimely : ∀ i, after.observations ≤ i → i < report.after.observations → clock' i < deadline' :=
        fun i past upto => timely i (by omega) upto
      have expands : RustSearchExpand.expand profile cap' next deadline' clock' active = some (.complete after) := by
        simp [RustSearchExpand.expand, fetched, emits, replayScan cap' deadline' clock' (later.trans allowedKeys) scanTimely]
      cases fuel with
      | zero => omega
      | succ fuel =>
        have tailEnough : report.after.store.nodes.length - (next + 1) ≤ fuel := by omega
        rw [RustSearchDriver.drive]
        simp [poppedExact, Nat.not_le_of_gt allows, ← polled, fetched, rejectedExact,
          expands, replayRest cap' deadline' clock' fuel allowedKeys tailEnough tailTimely]
    · intro fuel executed i past within
      rw [RustSearchDriver.drive] at executed
      cases fuel with
      | zero => simp [poppedExact] at executed
      | succ fuel =>
        have allows : clock before.observations < deadline := by
          by_contra late
          simp [poppedExact, Nat.le_of_not_gt late, ← polled] at executed
          subst report
          exact done
        obtain ⟨originalScan, scanTimely⟩ := scan_timing scan node visit.ready fetched
        have expands : RustSearchExpand.expand profile cap next deadline clock active = some (.complete after) := by
          simp [RustSearchExpand.expand, fetched, emits, originalScan]
        have ranTail : RustSearchDriver.drive profile cap deadline clock fuel after = some report := by
          simpa [poppedExact, Nat.not_le_of_gt allows, ← polled, fetched,
            rejectedExact, expands] using executed
        by_cases atHead : i = before.observations
        · exact atHead ▸ allows
        · by_cases atScan : i < after.observations
          · exact scanTimely i (by omega) atScan
          · exact originalRest fuel ranTail i (by omega) within

/-- Positive mathematical capacity gives a report even if the search cannot decide. -/
theorem run_total {query : Query} (profile : Profile query) (cap deadline : Nat)
    (clock : ObservationSupply) (positive : 0 < cap) :
    ∃ report, RustSearchDriver.run profile cap deadline clock = some report := by
  obtain ⟨report, ran, _⟩ := RustSearchDriver.run_admitted profile cap deadline (fanout query)
    (cap * fanout query) clock positive (Nat.le_refl _) (outgoing_bound query)
  exact ⟨report, ran⟩

@[simp] theorem run_zero_cap {query : Query} (profile : Profile query) (deadline : Nat)
    (clock : ObservationSupply) : RustSearchDriver.run profile 0 deadline clock = none := rfl

private theorem definitive_ready {query : Query} {profile : Profile query} {cap : Nat}
    {report : Report query} (safe : RustSearchDriver.StoreSafe profile cap report)
    (done : Definitive report) : Ready profile cap report.after := by
  cases report with
  | mk reason after => cases reason <;> first | exact safe | exact False.elim done

theorem transport_definitive {query : Query} (profile : Profile query) (cap deadline : Nat)
    (clock : ObservationSupply) (positive : 0 < cap) (report : Report query)
    (ran : RustSearchDriver.run profile cap deadline clock = some report) (done : Definitive report) :
    idealRun profile = some report ∧
    (∀ i < report.after.observations, clock i < deadline) ∧
    report.after.store.visited.length ≤ cap ∧
    0 < report.after.store.visited.length ∧
    ∀ cap' deadline' (clock' : ObservationSupply), report.after.store.visited.length ≤ cap' →
      (∀ i < report.after.observations, clock' i < deadline') →
      RustSearchDriver.run profile cap' deadline' clock' = some report := by
  obtain ⟨actual, initial, executed, safe, ⟨root, rootEq⟩, noWork, noPoll, trace⟩ :=
    RustSearchDriver.run_with_counted_trace profile cap deadline (fanout query) (cap * fanout query)
      clock positive (Nat.le_refl _) (outgoing_bound query)
  have same := Option.some.inj (executed.symm.trans ran)
  subst actual
  have startReady : Ready profile cap initial := by
    cases trace with
    | exhausted _ _ ready _ _ => exact ready
    | headTimeout visit _ => exact visit.beforeReady
    | found visit _ _ _ => exact visit.beforeReady
    | expansionTimeout visit _ _ _ => exact visit.beforeReady
    | stateLimit visit _ _ _ => exact visit.beforeReady
    | advance visit _ _ _ _ _ => exact visit.beforeReady
  have rootRead : nodeAt initial.store 0 = some ⟨root, none⟩ := by rw [rootEq]; rfl
  have starts : start query profile = some root := startReady.edges.initialized _ rootRead
  have initialEq : initial = ⟨rootStore root, 0, 0⟩ := by
    cases initial
    simp only [State.mk.injEq] at *
    exact ⟨rootEq, noWork, noPoll⟩
  have image : QueueImage initial 0 := by rw [initialEq]; exact ⟨Nat.zero_le _, rfl⟩
  obtain ⟨grows, _, ideal, replay, timely⟩ := match_driver trace image done
  have eventually := definitive_ready safe done
  have fits := RustSearchResources.visited_key_bound eventually.store
  have exactCount := eventually.counts
  have rootPos : 0 < report.after.store.visited.length := by
    rw [exactCount]
    refine Nat.lt_of_lt_of_le ?_ grows
    rw [initialEq]
    exact Nat.zero_lt_one
  have driveRan : RustSearchDriver.drive profile cap deadline clock cap initial = some report := by
    rw [RustSearchDriver.run, init_root profile cap positive root starts] at ran
    rw [initialEq]
    exact ran
  have capFits : report.after.store.visited.length ≤ cap := by
    rw [exactCount]
    exact eventually.store.nodesFit
  refine ⟨?_, ?_, capFits, rootPos, ?_⟩
  · have eventuallyFits : report.after.store.nodes.length - 0 ≤ keyBudget query := by
      rw [Nat.sub_zero, ← exactCount]
      exact fits
    rw [idealRun, starts]
    change idealDrive profile (keyBudget query) ⟨rootStore root, 0, 0⟩ = some report
    rw [← initialEq]
    exact ideal (keyBudget query) eventuallyFits
  · exact fun i within => timely cap driveRan i (by rw [noPoll]; exact Nat.zero_le _) within
  · intro cap' deadline' clock' keyFits polls
    have capacity := rootPos.trans_le keyFits
    have nodeFits : report.after.store.nodes.length ≤ cap' := by rwa [← exactCount]
    have replayed := replay cap' deadline' clock' cap' nodeFits ((Nat.sub_le ..).trans nodeFits)
      (fun i _ within => polls i within)
    rw [RustSearchDriver.run, init_root profile cap' capacity root starts]
    change RustSearchDriver.drive profile cap' deadline' clock' cap' ⟨rootStore root, 0, 0⟩ = some report
    rw [← initialEq]
    exact replayed

/-- The unguarded FIFO terminates within the number of canonical subset keys.
Its observation count is bounded using the representative fanout. -/
theorem ideal_complete {query : Query} (profile : Profile query) :
    ∃ ideal, idealRun profile = some ideal ∧ Definitive ideal ∧
      0 < ideal.after.store.visited.length ∧
      ideal.after.store.visited.length ≤ keyBudget query ∧
      ideal.after.observations ≤ keyBudget query * (fanout query + 1) := by
  let cap := keyBudget query
  have positive : 0 < cap := Nat.pow_pos (by decide)
  obtain ⟨report, ran, done⟩ := RustSearchResources.run_complete_of_envelope profile cap 1
    (cap * fanout query) (fun _ => 0) (Nat.le_refl _) (Nat.le_refl _) (fun _ _ => by decide)
  obtain ⟨ideal, _, keys, root, _⟩ := transport_definitive profile cap 1 (fun _ => 0) positive report ran done
  obtain ⟨_, _, polls, _, _⟩ := RustSearchResources.run_resource_bounds profile cap 1 (cap * fanout query)
    (fun _ => 0) positive (Nat.le_refl _) report ran
  exact ⟨report, ideal, done, root, keys, polls⟩

/-- The bounded driver agrees with the complete ideal report precisely inside its
capacity and poll requirements. This includes the same witness and queue contents. -/
theorem run_definitive_iff_fit {query : Query} (profile : Profile query) (cap deadline : Nat)
    (clock : ObservationSupply) :
    (∃ report, RustSearchDriver.run profile cap deadline clock = some report ∧ Definitive report) ↔
      Fit profile cap deadline clock := by
  constructor
  · rintro ⟨report, ran, done⟩
    have positive : 0 < cap := by
      by_contra h
      have zero : cap = 0 := by omega
      simp [zero] at ran
    obtain ⟨ideal, timely, fits, _, _⟩ := transport_definitive profile cap deadline clock positive report ran done
    exact ⟨report, ideal, fits, timely⟩
  · rintro ⟨ideal, computed, keyFits, polls⟩
    let size := keyBudget query
    have positive : 0 < size := Nat.pow_pos (by decide)
    obtain ⟨report, ran, done⟩ := RustSearchResources.run_complete_of_envelope profile size 1
      (size * fanout query) (fun _ => 0) (Nat.le_refl _) (Nat.le_refl _) (fun _ _ => by decide)
    obtain ⟨computes, _, _, _, replay⟩ := transport_definitive profile size 1 (fun _ => 0) positive report ran done
    have same := Option.some.inj (computed.symm.trans computes)
    subst report
    exact ⟨ideal, replay cap deadline clock keyFits polls, done⟩

theorem sufficient_fit {query : Query} (profile : Profile query) (cap deadline : Nat)
    (clock : ObservationSupply) (enough : keyBudget query ≤ cap)
    (timely : ∀ i < keyBudget query * (fanout query + 1), clock i < deadline) :
    Fit profile cap deadline clock := by
  obtain ⟨ideal, computed, _, _, keys, polls⟩ := ideal_complete profile
  exact ⟨ideal, computed, keys.trans enough, fun i inside => timely i (inside.trans_le polls)⟩

/-- A checked closed region may certify a smaller capacity than the full
subset bound. Its clock allowance still accounts for every possible head and edge. -/
theorem fit_of_checked_cover {query : Query} (profile : Profile query) (cover : List (Key query))
    (cap deadline wordMax : Nat) (clock : ObservationSupply)
    (checked : RustSearchRegion.checkCover profile cover = true) (enough : cover.length ≤ cap)
    (arithmetic : RustSearchRegionComplete.ArithmeticFits cap (fanout query) wordMax)
    (timely : ∀ i < cap * (fanout query + 1), clock i < deadline) :
    Fit profile cap deadline clock :=
  (run_definitive_iff_fit profile cap deadline clock).mp
    (RustSearchRegionComplete.run_complete_of_cover profile cover cap deadline wordMax clock
      checked enough arithmetic timely)

theorem run_unknown_iff_not_fit {query : Query} (profile : Profile query) (cap deadline : Nat)
    (clock : ObservationSupply) (report : Report query)
    (ran : RustSearchDriver.run profile cap deadline clock = some report) :
    ¬ Definitive report ↔ ¬ Fit profile cap deadline clock := by
  rw [← run_definitive_iff_fit profile cap deadline clock]
  exact not_congr ⟨fun done => ⟨report, ran, done⟩, fun ⟨other, executed, done⟩ =>
    Option.some.inj (executed.symm.trans ran) ▸ done⟩

theorem found_is_witness {query : Query} (profile : Profile query) (cap deadline : Nat)
    (clock : ObservationSupply) (positive : 0 < cap) (report : Report query) (word : List Scalar)
    (ran : RustSearchDriver.run profile cap deadline clock = some report) (found : report.reason = .found word) :
    word ∈ RustSearchFound.witnessLanguage query profile :=
  (RustSearchFound.run_found_minimum profile cap deadline (fanout query) (cap * fanout query) clock
    positive (Nat.le_refl _) (outgoing_bound query) report word ran found).1

theorem exhausted_is_empty {query : Query} (profile : Profile query) (cap deadline : Nat)
    (clock : ObservationSupply) (positive : 0 < cap) (report : Report query)
    (ran : RustSearchDriver.run profile cap deadline clock = some report) (exhausted : report.reason = .exhausted) :
    RustSearchFound.witnessLanguage query profile = ∅ :=
  RustSearchExhausted.run_exhausted_no_witness profile cap deadline (fanout query) (cap * fanout query) clock
    positive (Nat.le_refl _) (outgoing_bound query) report ran exhausted

/-- The ideal result determines the exact required capacity and the complete
range of clock indices. Clocks may be nonmonotone. -/
theorem fit_iff_requirements {query : Query} (profile : Profile query) (cap deadline : Nat)
    (clock : ObservationSupply) (ideal : Report query) (computed : idealRun profile = some ideal) :
    Fit profile cap deadline clock ↔
      ideal.after.store.visited.length ≤ cap ∧ ∀ i < ideal.after.observations, clock i < deadline := by
  constructor
  · rintro ⟨other, ran, keys, polls⟩
    have same := Option.some.inj (ran.symm.trans computed)
    subst other
    exact ⟨keys, polls⟩
  · exact fun ⟨keys, polls⟩ => ⟨ideal, computed, keys, polls⟩

theorem run_inside_fit {query : Query} (profile : Profile query) (cap deadline : Nat)
    (clock : ObservationSupply) (fit : Fit profile cap deadline clock) :
    ∃ report, RustSearchDriver.run profile cap deadline clock = some report ∧
      idealRun profile = some report ∧ Definitive report := by
  obtain ⟨report, ran, done⟩ := (run_definitive_iff_fit profile cap deadline clock).mpr fit
  have positive : 0 < cap := by
    by_contra h
    have zero : cap = 0 := by omega
    simp [zero] at ran
  exact ⟨report, ran, (transport_definitive profile cap deadline clock positive report ran done).1, done⟩

theorem revisit_at_capacity {query : Query} (profile : Profile query) (cap parent : Nat)
    (before : State query) (ready : Ready profile cap before) (node : Node query) (letter : Scalar)
    (key : Key query) (selected : nodeAt before.store parent = some node)
    (computed : step query profile node.key letter = some key)
    (member : key ∈ before.store.visited) :
    attempt profile cap before parent letter = some (.duplicate {before with generated := before.generated + 1}) := by
  simpa [counted, (visited_lookup_exact _ _).mpr member] using
    attempt_normal profile cap parent before letter node key selected computed
      ready.counts ready.queue ready.store.nodesFit

theorem fresh_at_capacity {query : Query} (profile : Profile query) (cap parent : Nat)
    (before : State query) (ready : Ready profile cap before) (node : Node query) (letter : Scalar)
    (key : Key query) (selected : nodeAt before.store parent = some node)
    (computed : step query profile node.key letter = some key)
    (absent : key ∉ before.store.visited) (full : before.store.nodes.length = cap) :
    attempt profile cap before parent letter = some (.limit
      {before with
        generated := before.generated + 1
        store := {before.store with visited := before.store.visited ++ [key]}}) := by
  have missing : visitedLookup before.store key = false := Bool.eq_false_iff.mpr
    (fun seen => absent ((visited_lookup_exact _ _).mp seen))
  have room : ¬ before.store.nodes.length < cap := by omega
  simpa [pendingKey, counted, missing, room] using
    attempt_normal profile cap parent before letter node key selected computed
      ready.counts ready.queue ready.store.nodesFit

theorem late_expansion_precedes_capacity {query : Query} (profile : Profile query)
    (cap parent deadline : Nat) (clock : ObservationSupply) (before : State query)
    (letter : Scalar) (rest : List Scalar) (late : deadline ≤ clock before.observations) :
    RustSearchExpand.run profile cap parent deadline clock (letter :: rest) before =
      some (.timeout (poll before) (letter :: rest)) := by
  simp [RustSearchExpand.run, late]

theorem exhaustion_without_poll {query : Query} (profile : Profile query) (cap deadline : Nat)
    (clock : ObservationSupply) (before : State query) (fuel : Nat) (empty : before.store.queue = []) :
    RustSearchDriver.drive profile cap deadline clock fuel before = some ⟨.exhausted, before⟩ :=
  (RustSearchDriver.run_control_projection profile cap deadline clock before fuel).1 empty

theorem limit_is_first_excess_key {query : Query} (profile : Profile query) (cap deadline : Nat)
    (clock : ObservationSupply) (positive : 0 < cap) (report : Report query) (head : Nat)
    (suffix : List Scalar) (ran : RustSearchDriver.run profile cap deadline clock = some report)
    (refused : report.reason = .stateLimit head suffix) :
    report.after.store.nodes.length = cap ∧ report.after.store.visited.length = cap + 1 ∧
    ∃ key, StoreWF (forCap cap) report.after.store (some key) ∧ key ∉ allocatedKeys report.after.store := by
  have safe := RustSearchDriver.run_store_safe profile cap deadline (fanout query) (cap * fanout query)
    clock positive (Nat.le_refl _) (outgoing_bound query) report ran
  have state : (∃ key, StoreWF (forCap cap) report.after.store (some key)) ∧ report.after.store.nodes.length = cap := by
    simpa only [RustSearchDriver.StoreSafe, refused] using safe
  obtain ⟨⟨key, pending⟩, full⟩ := state
  exact ⟨full, RustSearchResources.pending_at_cap pending full, key, pending, pending.pendingNew key rfl⟩

theorem deadline_stop_exact_observation {query : Query} (profile : Profile query) (cap deadline : Nat)
    (clock : ObservationSupply) (positive : 0 < cap) (report : Report query)
    (ran : RustSearchDriver.run profile cap deadline clock = some report)
    (expired : (∃ head, report.reason = .timeoutHead head) ∨
      ∃ head suffix, report.reason = .timeoutExpansion head suffix) :
    0 < report.after.observations ∧ deadline ≤ clock (report.after.observations - 1) := by
  have guard := (RustSearchResources.run_resource_bounds profile cap deadline (cap * fanout query)
    clock positive (Nat.le_refl _) report ran).2.2.2.1
  rcases expired with ⟨head, headStop⟩ | ⟨head, suffix, edgeStop⟩
  · simpa only [RustSearchResources.TimeoutGuard, headStop] using guard
  · simpa only [RustSearchResources.TimeoutGuard, edgeStop] using guard

namespace DriverControls

open RustSearchExhausted.Controls (emptyCycle cycleSide crossingEdge crossingSide exhausts)

theorem next_clock_sample_does_not_block_exhaustion :
    (RustSearchDriver.run (query := .single emptyCycle) cycleSide 1 1 id).map
      (fun report => (exhausts report, report.after.observations)) = some (true, 1) := by decide +kernel

theorem a_late_transition_poll_wins_over_the_fresh_key_limit :
    (RustSearchDriver.run (query := .single crossingEdge) crossingSide 1 1 id).map
      (fun report => match report.reason with
        | .timeoutExpansion 0 (_ :: _) => (true, report.after.generated, report.after.observations)
        | _ => (false, 0, 0)) = some (true, 0, 2) := by decide +kernel

end DriverControls

end RegexRel.RelationModel
