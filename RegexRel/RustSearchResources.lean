module

public import RegexRel.RustSearchExhausted

@[expose] public section

namespace RegexRel.RustSearchResources

open RustSearchMachine RustSearchWitness RustSearchStorage
open RustSearchExpand (Ready PrefixTrace ObservationSupply)
open RustSearchInit (State)
open RustSearchDriver (Report HeadVisit)
open RustNfaOutgoing (intervals labels)
open RustAstAdapter

def globalIntervals : Query → Nat
  | .single nfa => intervals (labels nfa.states)
  | .product _ a b => intervals (labels a.states) + intervals (labels b.states)

def fanout (query : Query) : Nat := 2 + 2 * globalIntervals query

theorem outgoing_bound (query : Query) (key : Key query) (collected : List RustAstAdapter.CheckedSet)
    (valid : Valid query key) (ran : RustSearchExpand.outgoing query key = some collected) :
    2 + 2 * intervals collected ≤ fanout query := by
  cases query with
  | single nfa =>
    obtain ⟨_, _, actual, bounded, _⟩ := RustNfaOutgoing.outgoing_contract nfa key valid
    have same := Option.some.inj (ran.symm.trans actual)
    rw [same]
    simp only [fanout, globalIntervals]
    omega
  | product kind a b =>
    obtain ⟨left, right⟩ := key
    obtain ⟨_, _, first, leftBound, _⟩ := RustNfaOutgoing.outgoing_contract a left valid.1
    obtain ⟨_, _, second, rightBound, _⟩ := RustNfaOutgoing.outgoing_contract b right valid.2
    have actual := RustNfaOutgoing.product_order _ _ _ _ _ _ first second
    have same := Option.some.inj (ran.symm.trans actual)
    rw [same]
    simp only [fanout, globalIntervals, intervals]
    rw [List.map_append, List.sum_append]
    unfold intervals at leftBound rightBound
    omega

private theorem scan_execution {query : Query} {profile : Profile query} {cap head deadline : Nat}
    {clock : ObservationSupply} {before : State query} {letters : List Scalar}
    {result : RustSearchExpand.Result query}
    (trace : PrefixTrace profile cap head deadline clock before letters result) :
    RustSearchExpand.run profile cap head deadline clock letters before = some result := by
  induction trace with
  | done => rfl
  | timeout _ _ _ expired => simp [RustSearchExpand.run, expired]
  | limit allowed attempted => simp [RustSearchExpand.run, allowed, attempted]
  | duplicate allowed attempted _ ih => simp [RustSearchExpand.run, allowed, attempted, ih]
  | enqueue allowed attempted _ ih => simp [RustSearchExpand.run, allowed, attempted, ih]

private def FailingScan {query : Query} (clock : ObservationSupply) (deadline : Nat) :
    RustSearchExpand.Result query → Prop
  | .timeout after _ => 0 < after.observations ∧ deadline ≤ clock (after.observations - 1)
  | _ => True

private theorem scan_guard {query : Query} {profile : Profile query} {cap head deadline : Nat}
    {clock : ObservationSupply} {before : State query} {letters : List Scalar}
    {result : RustSearchExpand.Result query}
    (trace : PrefixTrace profile cap head deadline clock before letters result) :
    FailingScan clock deadline result := by
  induction trace with
  | done => trivial
  | timeout _ _ _ expired => exact ⟨Nat.zero_lt_succ _, by simpa [RustSearchExpand.poll] using expired⟩
  | limit => trivial
  | duplicate _ _ _ ih => exact ih
  | enqueue _ _ _ ih => exact ih

private def ScanCost {query : Query} (before : State query) (events : Nat) :
    RustSearchExpand.Result query → Prop
  | .complete after | .timeout after _ | .limit after _ =>
    after.generated ≤ before.generated + events ∧ after.observations ≤ before.observations + events

private theorem scan_cost {query : Query} {profile : Profile query} {cap head deadline : Nat}
    {clock : ObservationSupply} {before : State query} {node : Node query} {letters : List Scalar}
    {result : RustSearchExpand.Result query}
    (ready : Ready profile cap before) (selected : nodeAt before.store head = some node)
    (trace : PrefixTrace profile cap head deadline clock before letters result) :
    ScanCost before letters.length result := by
  obtain ⟨actual, ran, accounting⟩ :=
    RustSearchExpand.expand_prefix_invariant profile cap head deadline (before.generated + letters.length)
      clock letters before node ready selected (Nat.le_refl _)
  have same := Option.some.inj (ran.symm.trans (scan_execution trace))
  subst actual
  cases result with
  | complete after =>
    exact ⟨accounting.2.2.1.le, accounting.2.2.2.le⟩
  | timeout after remaining =>
    obtain ⟨_, _, prefixWord, split, nonempty, generated, observations⟩ := accounting
    have positive : 0 < remaining.length := List.length_pos_iff.mpr nonempty
    rw [split, List.length_append]
    exact ⟨by omega, by omega⟩
  | limit after remaining =>
    obtain ⟨_, _, prefixWord, stopped, split, generated, observations, _⟩ := accounting
    rw [split, List.length_append, List.length_cons]
    exact ⟨by omega, by omega⟩

private theorem scan_fits {query : Query} {profile : Profile query} {cap head : Nat}
    {before after : State query} (visit : HeadVisit profile cap head before after)
    {node : Node query} {outgoing : List RustAstAdapter.CheckedSet}
    (selected : nodeAt after.store head = some node)
    (ran : RustSearchExpand.outgoing query node.key = some outgoing) :
    (RustSearchExpand.representatives outgoing).length ≤ fanout query := by
  have valid := visit.ready.store.admitted node.key ((visit.ready.store.synchronized node.key).mpr
    (Or.inl (List.mem_map_of_mem (List.mem_of_getElem? selected))))
  exact (RustSearchExpand.length_bound outgoing).trans (outgoing_bound query node.key outgoing valid ran)

private theorem visit_counters {query : Query} {profile : Profile query} {cap head : Nat}
    {before after : State query} (visit : HeadVisit profile cap head before after) :
    after.generated = before.generated ∧ after.observations = before.observations + 1 := by
  rw [visit.popped]
  exact ⟨rfl, rfl⟩

def TimeoutGuard {query : Query} (clock : ObservationSupply) (deadline : Nat) (report : Report query) : Prop :=
  match report.reason with
  | .timeoutHead _ | .timeoutExpansion .. =>
    0 < report.after.observations ∧ deadline ≤ clock (report.after.observations - 1)
  | _ => True

theorem trace_resource_bounds {query : Query} {profile : Profile query} {cap deadline head : Nat}
    {clock : ObservationSupply} {state : State query} {report : Report query}
    (trace : RustSearchDriver.DriverTrace profile cap deadline clock state head report)
    (generated : state.generated ≤ head * fanout query)
    (observed : state.observations ≤ head * (fanout query + 1)) :
    report.after.generated ≤ cap * fanout query ∧
      report.after.observations ≤ cap * (fanout query + 1) ∧ TimeoutGuard clock deadline report := by
  have load (head : Nat) (before active : State query) (visit : HeadVisit profile cap head before active)
      (generated : before.generated ≤ head * fanout query)
      (observed : before.observations ≤ head * (fanout query + 1)) :
      head + 1 ≤ cap ∧ active.generated + fanout query ≤ (head + 1) * fanout query ∧
        active.observations + fanout query ≤ (head + 1) * (fanout query + 1) := by
    obtain ⟨generatedSame, observedNext⟩ := visit_counters visit
    have inside := visit.present.trans_le visit.beforeReady.store.nodesFit
    rw [generatedSame, observedNext, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul]
    exact ⟨inside, by omega, by omega⟩
  induction trace with
  | exhausted state head ready queue _ =>
    have fits := queue.1.trans ready.store.nodesFit
    exact ⟨generated.trans (Nat.mul_le_mul_right _ fits), observed.trans (Nat.mul_le_mul_right _ fits), trivial⟩
  | @headTimeout before active head visit expired =>
    obtain ⟨fits, work, clocks⟩ := load head before active visit generated observed
    have advanced := (visit_counters visit).2
    refine ⟨(Nat.le_add_right ..).trans (work.trans (Nat.mul_le_mul_right _ fits)),
      (Nat.le_add_right ..).trans (clocks.trans (Nat.mul_le_mul_right _ fits)), ?_⟩
    exact ⟨advanced.symm ▸ Nat.zero_lt_succ _, by simpa [advanced] using expired⟩
  | @found before active head word node visit _ _ _ =>
    obtain ⟨fits, work, clocks⟩ := load head before active visit generated observed
    exact ⟨(Nat.le_add_right ..).trans (work.trans (Nat.mul_le_mul_right _ fits)),
      (Nat.le_add_right ..).trans (clocks.trans (Nat.mul_le_mul_right _ fits)), trivial⟩
  | @expansionTimeout before active after head suffix node offered visit selected outgoing scan =>
    obtain ⟨fits, work, clocks⟩ := load head before active visit generated observed
    have maximum := scan_fits visit selected outgoing
    obtain ⟨jobs, reads⟩ := scan_cost visit.ready selected scan
    exact ⟨jobs.trans ((Nat.add_le_add_left maximum _).trans (work.trans (Nat.mul_le_mul_right _ fits))),
      reads.trans ((Nat.add_le_add_left maximum _).trans (clocks.trans (Nat.mul_le_mul_right _ fits))),
      scan_guard scan⟩
  | @stateLimit before active after head suffix node offered visit selected outgoing scan =>
    obtain ⟨fits, work, clocks⟩ := load head before active visit generated observed
    have maximum := scan_fits visit selected outgoing
    obtain ⟨jobs, reads⟩ := scan_cost visit.ready selected scan
    exact ⟨jobs.trans ((Nat.add_le_add_left maximum _).trans (work.trans (Nat.mul_le_mul_right _ fits))),
      reads.trans ((Nat.add_le_add_left maximum _).trans (clocks.trans (Nat.mul_le_mul_right _ fits))), trivial⟩
  | @advance before active after head report node offered visit selected _ outgoing scan _ ih =>
    obtain ⟨_, work, clocks⟩ := load head before active visit generated observed
    have maximum := scan_fits visit selected outgoing
    obtain ⟨jobs, reads⟩ := scan_cost visit.ready selected scan
    exact ih (jobs.trans ((Nat.add_le_add_left maximum _).trans work))
      (reads.trans ((Nat.add_le_add_left maximum _).trans clocks))


def keyBudget (query : Query) : Nat := 2 ^ stateCount query

theorem visited_key_bound {query : Query} {reserve : Reserve} {store : Store query} {pending : Option (Key query)}
    (safe : StoreWF reserve store pending) : store.visited.length ≤ keyBudget query := by
  classical
  let _ := keyFintype query
  let key (id : Fin store.visited.length) : {key : Key query // Valid query key} :=
    ⟨store.visited[id.val], safe.admitted _ (List.getElem_mem id.isLt)⟩
  have unique : Function.Injective key := by
    intro a b same
    apply Fin.ext
    apply safe.uniqueKeys.eq_of_getElem_eq a.isLt b.isLt
    exact congrArg Subtype.val same
  exact (by simpa using Fintype.card_le_of_injective key unique :
    store.visited.length ≤ Fintype.card {key : Key query // Valid query key}).trans (finite_key_bound query)

theorem pending_at_cap {query : Query} {cap : Nat} {store : Store query} {key : Key query}
    (safe : StoreWF (forCap cap) store (some key)) (full : store.nodes.length = cap) :
    store.visited.length = cap + 1 := by
  have distinct : (key :: allocatedKeys store).Nodup :=
    List.nodup_cons.mpr ⟨safe.pendingNew key rfl, safe.uniqueNodes⟩
  have contained : (key :: allocatedKeys store) ⊆ store.visited := by
    intro word member
    apply (safe.synchronized word).mpr
    rcases List.mem_cons.mp member with rfl | old
    · exact Or.inr rfl
    · exact Or.inl old
  have lower := distinct.length_le_of_subset contained
  have upper := safe.keysFit
  change store.visited.length ≤ cap + 1 at upper
  rw [List.length_cons, show (allocatedKeys store).length = store.nodes.length by simp [allocatedKeys], full] at lower
  exact Nat.le_antisymm upper lower

theorem run_resource_bounds {query : Query} (profile : Profile query) (cap deadline wordLimit : Nat)
    (clock : ObservationSupply) (positive : 0 < cap) (wordRoom : cap * fanout query ≤ wordLimit)
    (report : Report query) (ran : RustSearchDriver.run profile cap deadline clock = some report) :
    report.after.store.nodes.length ≤ cap ∧ report.after.generated ≤ cap * fanout query ∧
      report.after.observations ≤ cap * (fanout query + 1) ∧ TimeoutGuard clock deadline report ∧
      RustSearchDriver.StoreSafe profile cap report := by
  obtain ⟨actual, initial, executed, safe, _, noWork, noPoll, trace⟩ :=
    RustSearchDriver.run_with_counted_trace profile cap deadline (fanout query) wordLimit clock positive
      wordRoom (outgoing_bound query)
  have same := Option.some.inj (executed.symm.trans ran)
  subst actual
  obtain ⟨work, polls, guard⟩ := trace_resource_bounds trace (by simp [noWork]) (by simp [noPoll])
  have nodes : report.after.store.nodes.length ≤ cap := by
    cases report with
    | mk reason after =>
      cases reason
      case stateLimit => exact safe.2.le
      all_goals exact safe.store.nodesFit
  exact ⟨nodes, work, polls, guard, safe⟩

def Definitive {query : Query} (report : Report query) : Prop :=
  match report.reason with | .found _ | .exhausted => True | _ => False

theorem run_complete_of_envelope {query : Query} (profile : Profile query) (cap deadline wordLimit : Nat)
    (clock : ObservationSupply) (enough : keyBudget query ≤ cap)
    (generationRoom : cap * fanout query ≤ wordLimit)
    (timely : ∀ index < cap * (fanout query + 1), clock index < deadline) :
    ∃ report, RustSearchDriver.run profile cap deadline clock = some report ∧ Definitive report := by
  have positive : 0 < cap := (Nat.pow_pos (by decide : 0 < 2)).trans_le enough
  obtain ⟨report, executed, _⟩ := RustSearchDriver.run_admitted profile cap deadline (fanout query) wordLimit
    clock positive generationRoom (outgoing_bound query)
  obtain ⟨_, _, calls, guard, safe⟩ := run_resource_bounds profile cap deadline wordLimit clock positive
    generationRoom report executed
  refine ⟨report, executed, ?_⟩
  cases report with
  | mk reason after =>
    cases reason with
    | exhausted => trivial
    | found => trivial
    | timeoutHead _ =>
      obtain ⟨nonzero, late⟩ := guard
      change 0 < after.observations at nonzero
      have available := timely (after.observations - 1) (by change after.observations ≤ _ at calls; omega)
      exact (Nat.not_lt_of_ge late available).elim
    | timeoutExpansion _ _ =>
      obtain ⟨nonzero, late⟩ := guard
      change 0 < after.observations at nonzero
      have available := timely (after.observations - 1) (by change after.observations ≤ _ at calls; omega)
      exact (Nat.not_lt_of_ge late available).elim
    | stateLimit _ _ =>
      obtain ⟨⟨key, table⟩, full⟩ := safe
      have size := pending_at_cap table full
      have bound := (visited_key_bound table).trans enough
      rw [size] at bound
      omega

theorem run_word_safe {query : Query} (profile : Profile query) (cap deadline maxWord : Nat)
    (clock : ObservationSupply) (positive : 0 < cap)
    (reserveFits : cap + 1 ≤ maxWord) (transitionFits : cap * fanout query ≤ maxWord)
    (pollFits : cap * (fanout query + 1) ≤ maxWord) (report : Report query)
    (executed : RustSearchDriver.run profile cap deadline clock = some report) :
    report.after.store.nodes.length ≤ maxWord ∧ report.after.store.visited.length ≤ maxWord ∧
      report.after.store.queue.length ≤ maxWord ∧
      report.after.generated ≤ maxWord ∧ report.after.observations ≤ maxWord := by
  obtain ⟨nodes, work, polls, _, safe⟩ := run_resource_bounds profile cap deadline maxWord clock positive
    transitionFits report executed
  have table {pending : Option (Key query)} (valid : StoreWF (forCap cap) report.after.store pending) :
      report.after.store.visited.length ≤ maxWord ∧ report.after.store.queue.length ≤ maxWord :=
    ⟨valid.keysFit.trans reserveFits, valid.queueFits.trans (Nat.le_succ cap |>.trans reserveFits)⟩
  have ⟨visited, queued⟩ : report.after.store.visited.length ≤ maxWord ∧ report.after.store.queue.length ≤ maxWord := by
    cases report with
    | mk reason after =>
      cases reason
      case stateLimit =>
        obtain ⟨⟨_, pending⟩, _⟩ := safe
        exact table pending
      all_goals exact table safe.store
  exact ⟨nodes.trans ((Nat.le_succ cap).trans reserveFits), visited, queued,
    work.trans transitionFits, polls.trans pollFits⟩

end RegexRel.RustSearchResources
