module

public import RegexRel.SourceMatch.Resource.SearchBlocks
public import RegexRel.SourceRelation.Checked.PairedReceipt

/-! Track allocation requests for the three top-level forward search collections.
A queue pop retains capacity. An attempted set insertion can resize the table even
if the key is already present. A fresh insertion resizes the table, arena and
queue in order, with each prior block released before the next operation. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.ForwardRows

open SourceRelation SourceRelation.Checked
open RustSearchMachine RustSearchStorage
open RustSearchInit (State rootStore)
open RustSearchSuccessor (Attempt attempt successor_contract)
open RustSearchExpand (Ready PrefixTrace poll)
open RustSearchDriver (DriverTrace HeadVisit Report)
open SearchStorage (Buffers)
open ReserveTrace (slots buckets attempted AtSize)

set_option maxHeartbeats 2000000

structure Frame where
  nodes : Nat
  keys : Nat
  queued : Nat
  water : Nat
  table : Nat
  deriving DecidableEq, Repr

def seed : Frame := ⟨1, 1, 1, 1, buckets 1⟩

def Frame.resident (f : Frame) : Buffers :=
  ⟨slots 1 f.nodes, f.table, slots 1 f.water, 0, 0, 0⟩

inductive Action where
  | pop | duplicate | enqueue | refusal
  deriving DecidableEq, Repr

def Frame.tableAfter (f : Frame) : Nat := attempted f.keys f.table

def Frame.next (f : Frame) : Action → Frame
  | .pop => { f with queued := f.queued - 1 }
  | .duplicate => { f with table := f.tableAfter }
  | .refusal => { f with keys := f.keys + 1, table := f.tableAfter }
  | .enqueue => ⟨f.nodes + 1, f.keys + 1, f.queued + 1, max f.water (f.queued + 1), f.tableAfter⟩

def prior (old fresh : Nat) := if old = fresh then 0 else old

/-- A successful push charges old and new backing together only during
that collection's resize. The logical lengths may change at an operation
whose backing allocation is unchanged. -/
def Frame.cuts (f : Frame) (op : Action) : List Buffers :=
  let before := f.resident
  let next := (f.next op).resident
  let table := { before with keys := next.keys, oldKeys := prior before.keys next.keys }
  match op with
  | .pop => [before]
  | .duplicate | .refusal => [table, next]
  | .enqueue =>
    let arena := { table with nodes := next.nodes, oldNodes := prior before.nodes next.nodes, oldKeys := 0 }
    let fifo := { arena with fifo := next.fifo, oldNodes := 0, oldFifo := prior before.fifo next.fifo }
    [table, arena, fifo, next]

def replay (f : Frame) : List Action → Frame × List Buffers
  | [] => (f, [])
  | op :: rest =>
    let (after, cuts) := replay (f.next op) rest
    (after, f.cuts op ++ cuts)

structure Frame.Bounded (cap : Nat) (f : Frame) : Prop where
  nodes : f.nodes ≤ cap
  keys : f.keys ≤ cap + 1
  queued : f.queued ≤ f.water
  water : f.water ≤ cap
  table : f.table = buckets f.keys ∨ (f.keys ≤ cap ∧ f.table = buckets (f.keys + 1))

def Frame.Matches (f : Frame) (s : Store q) : Prop :=
  f.nodes = s.nodes.length ∧ f.keys = s.visited.length ∧ f.queued = s.queue.length

def Action.Valid (cap : Nat) (f : Frame) : Action → Prop
  | .pop => 0 < f.queued
  | .duplicate => f.keys ≤ cap
  | .refusal => f.nodes = cap ∧ f.keys = cap
  | .enqueue => f.nodes < cap ∧ f.keys ≤ cap ∧ f.queued < cap

theorem seed_bounded {cap : Nat} (positive : 0 < cap) : seed.Bounded cap :=
  ⟨positive, Nat.succ_le_succ (Nat.zero_le _), le_rfl, positive, .inl rfl⟩

private theorem atSize {cap : Nat} {f : Frame} (h : f.Bounded cap) :
    AtSize f.keys f.table :=
  h.table.imp id And.right

private theorem table_history {cap : Nat} {f : Frame} (h : f.Bounded cap) :
    NativeTarget.Buckets (cap+1) f.table := by
  rcases h.table with same | ⟨room, same⟩
  · rw [same]
    exact (ReserveTrace.bucket_history _).lift h.keys
  · rw [same]
    exact (ReserveTrace.bucket_history _).lift (Nat.succ_le_succ room)

theorem next_bounded {f : Frame} {cap : Nat} {op : Action}
    (h : f.Bounded cap) (valid : op.Valid cap f) : (f.next op).Bounded cap := by
  have queue := h.queued
  have water := h.water
  cases op with
  | pop => exact ⟨h.nodes, h.keys, (Nat.sub_le _ _).trans queue, water, h.table⟩
  | duplicate =>
    exact ⟨h.nodes, h.keys, queue, water,
      .inr ⟨valid, ReserveTrace.attempt_exact (atSize h)⟩⟩
  | refusal =>
    exact ⟨h.nodes, Nat.succ_le_succ valid.2.le, queue, water,
      .inl (ReserveTrace.attempt_exact (atSize h))⟩
  | enqueue =>
    obtain ⟨nodes, keys, fifo⟩ := valid
    exact ⟨nodes, Nat.succ_le_succ keys, le_max_right _ _,
      max_le water fifo, .inl (ReserveTrace.attempt_exact (atSize h))⟩

private theorem old_vector {cap old fresh : Nat} (h : NativeTarget.History cap old) :
    NativeTarget.History cap (prior old fresh) := by
  unfold prior
  split
  · exact .exact 0 (Nat.zero_le _)
  · exact h

private theorem old_table {cap old fresh : Nat} (h : NativeTarget.Buckets cap old) :
    NativeTarget.Buckets cap (prior old fresh) := by
  unfold prior
  split
  · exact .empty
  · exact h

theorem resident_reachable {cap : Nat} {f : Frame} (h : f.Bounded cap) :
    NativeStorage.Reachable cap f.resident :=
  ⟨(ReserveTrace.vector_history _ _).1.lift h.nodes, .exact 0 (Nat.zero_le _),
    table_history h, .empty, (ReserveTrace.vector_history _ _).1.lift h.water,
    .exact 0 (Nat.zero_le _), .inl ⟨rfl, rfl⟩⟩

theorem cuts_reachable {cap : Nat} {f : Frame} {op : Action}
    (h : f.Bounded cap) (legal : op.Valid cap f) :
    ∀ c ∈ f.cuts op, NativeStorage.Reachable cap c := by
  have before := resident_reachable h
  have after := resident_reachable (next_bounded h legal)
  cases op with
  | pop =>
    simpa [Frame.cuts] using before
  | duplicate | refusal =>
    intro c member
    simp only [Frame.cuts, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact ⟨before.arena, before.oldArena, after.table, old_table before.table,
        before.queue, before.oldQueue, .inr (.inl ⟨rfl, rfl⟩)⟩
    · exact after
  | enqueue =>
    intro c member
    simp only [Frame.cuts, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact ⟨before.arena, before.oldArena, after.table, old_table before.table,
        before.queue, before.oldQueue, .inr (.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨after.arena, old_vector before.arena, after.table, .empty,
        before.queue, before.oldQueue, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨after.arena, after.oldArena, after.table, .empty,
        after.queue, old_vector before.queue, .inr (.inr ⟨rfl, rfl⟩)⟩
    · exact after

inductive History (cap : Nat) : Frame → List Action → Prop where
  | nil (f : Frame) : History cap f []
  | cons {f : Frame} {op : Action} {more : List Action}
      (legal : op.Valid cap f) (rest : History cap (f.next op) more) :
      History cap f (op :: more)

theorem History.append {cap : Nat} {f : Frame} {a b : List Action}
    (first : History cap f a) (second : History cap (replay f a).1 b) :
    History cap f (a ++ b) := by
  induction first with
  | nil => exact second
  | cons legal _ ih => exact .cons legal (ih second)

theorem replay_append (f : Frame) (a b : List Action) :
    replay f (a ++ b) =
      ((replay (replay f a).1 b).1, (replay f a).2 ++ (replay (replay f a).1 b).2) := by
  induction a generalizing f with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.cons_append, replay, ih, List.append_assoc]

theorem History.bounds {cap : Nat} {f : Frame} {ops : List Action}
    (history : History cap f ops) (initial : f.Bounded cap) :
    (replay f ops).1.Bounded cap ∧
      ∀ c ∈ (replay f ops).2, NativeStorage.Reachable cap c := by
  induction history with
  | nil => exact ⟨initial, by simp [replay]⟩
  | cons legal _ ih =>
    obtain ⟨final, tail⟩ := ih (next_bounded initial legal)
    refine ⟨final, ?_⟩
    intro c member
    rcases List.mem_append.mp member with first | later
    · exact cuts_reachable initial legal c first
    · exact tail c later


section Trace

variable {q : Query} {p : Profile q} {cap parent deadline : Nat}
    {clock : RustSearchExpand.ObservationSupply} {s : State q}

/-- Every action is attached to the logical store transition used by
the original forward search. Polls themselves leave the store intact. -/
inductive Recorded (p : Profile q) (cap : Nat) : Store q → List Action → Store q → Prop where
  | done (s : Store q) : Recorded p cap s [] s
  | pop {s active : State q} {index : Nat} {ops : List Action} {last : Store q}
      (visit : HeadVisit p cap index s active)
      (rest : Recorded p cap active.store ops last) :
      Recorded p cap s.store (.pop :: ops) last
  | duplicate {s after : State q} {index : Nat} {letter : Scalar} {ops : List Action} {last : Store q}
      (call : attempt p cap (poll s) index letter = some (.duplicate after))
      (rest : Recorded p cap after.store ops last) :
      Recorded p cap s.store (.duplicate :: ops) last
  | enqueue {s after : State q} {index id : Nat} {letter : Scalar} {ops : List Action} {last : Store q}
      (call : attempt p cap (poll s) index letter = some (.queued id after))
      (rest : Recorded p cap after.store ops last) :
      Recorded p cap s.store (.enqueue :: ops) last
  | refusal {s after : State q} {index : Nat} {letter : Scalar} {ops : List Action} {last : Store q}
      (call : attempt p cap (poll s) index letter = some (.limit after))
      (rest : Recorded p cap after.store ops last) :
      Recorded p cap s.store (.refusal :: ops) last

theorem Recorded.append {first middle last : Store q} {a b : List Action}
    (prior : Recorded p cap first a middle) (later : Recorded p cap middle b last) :
    Recorded p cap first (a ++ b) last := by
  induction prior with
  | done => exact later
  | pop visit _ ih => exact .pop visit (ih later)
  | duplicate call _ ih => exact .duplicate call (ih later)
  | enqueue call _ ih => exact .enqueue call (ih later)
  | refusal call _ ih => exact .refusal call (ih later)

private theorem attempt_history {f : Frame} {node : Node q} {letter : Scalar} {out : Attempt q}
    (ready : Ready p cap s) (selected : nodeAt s.store parent = some node)
    (relation : f.Matches s.store) (ran : attempt p cap (poll s) parent letter = some out) :
    match out with
    | .duplicate after =>
      Action.duplicate.Valid cap f ∧ (f.next .duplicate).Matches after.store ∧
        Ready p cap after ∧ nodeAt after.store parent = some node ∧
        (∀ next, RustSearchDriver.QueueImage s next → RustSearchDriver.QueueImage after next)
    | .queued _ after =>
      Action.enqueue.Valid cap f ∧ (f.next .enqueue).Matches after.store ∧
        Ready p cap after ∧ nodeAt after.store parent = some node ∧
        (∀ next, RustSearchDriver.QueueImage s next → RustSearchDriver.QueueImage after next)
    | .limit after =>
      Action.refusal.Valid cap f ∧ (f.next .refusal).Matches after.store := by
  obtain ⟨key, _, _, _, duplicate, limit, queued⟩ :=
    successor_contract p cap ((poll s).generated + 1) (poll s) parent node letter
      ready.store ready.parents ready.edges selected ready.counts ready.queue (Nat.lt_succ_self _)
  obtain ⟨n, k, w⟩ := relation
  have keys : f.keys ≤ cap := k.trans_le (ready.counts.trans_le ready.store.nodesFit)
  by_cases seen : key ∈ s.store.visited
  · cases Option.some.inj (ran.symm.trans (duplicate seen))
    exact ⟨keys, ⟨n, k, w⟩, ⟨ready.store, ready.parents, ready.edges, ready.counts, ready.queue⟩, selected, fun _ image => image⟩
  by_cases full : cap ≤ s.store.nodes.length
  · obtain ⟨after, call, _, nodes, queue, visited, _, _⟩ := limit seen full
    cases Option.some.inj (ran.symm.trans call)
    have reached : s.store.nodes.length = cap := Nat.le_antisymm ready.store.nodesFit full
    refine ⟨⟨n.trans reached, k.trans (ready.counts.trans reached)⟩, ?_⟩
    simp [Frame.Matches, Frame.next, nodes, queue, visited, n, k, w, poll]
  · have room := Nat.lt_of_not_ge full
    obtain ⟨after, call, store, parents, edges, _, preserved, nodes, visited, queue, _, _⟩ := queued seen room
    cases Option.some.inj (ran.symm.trans call)
    have counts : after.store.visited.length = after.store.nodes.length := by
      simp [nodes, visited, poll, ready.counts]
    have queueFit : after.store.queue.length ≤ after.store.nodes.length := by
      simpa [nodes, queue, poll] using ready.queue
    have fetched := (preserved parent (List.getElem?_eq_some_iff.mp selected).1).trans selected
    refine ⟨⟨n.trans_lt room, keys, w.trans_lt (ready.queue.trans_lt room)⟩,
      by simp [Frame.Matches, Frame.next, n, k, w, nodes, visited, queue, poll],
      ⟨store, parents, edges, counts, queueFit⟩, fetched, ?_⟩
    intro next ⟨bound, image⟩
    change after.store.nodes.length = s.store.nodes.length + 1 at nodes
    change after.store.queue = s.store.queue ++ [s.store.nodes.length] at queue
    unfold RustSearchDriver.QueueImage
    rw [nodes, queue, image]
    refine ⟨bound.trans (Nat.le_succ _), ?_⟩
    have atEnd := Nat.add_sub_of_le bound
    rw [show s.store.nodes.length + 1 - next = s.store.nodes.length - next + 1 by omega]
    simpa only [atEnd, List.range'_one] using
      (List.range'_append_1 (s := next) (m := s.store.nodes.length - next) (n := 1))

def afterStore : RustSearchExpand.Result q → Store q
  | .complete s | .timeout s _ | .limit s _ => s.store

def carriesQueue (out : RustSearchExpand.Result q) (next : Nat) : Prop :=
  match out with
  | .complete after => RustSearchDriver.QueueImage after next
  | _ => True

theorem prefix_history {letters : List Scalar} {out : RustSearchExpand.Result q}
    (scan : PrefixTrace p cap parent deadline clock s letters out) :
    ∀ {f : Frame} {node : Node q}, f.Matches s.store → Ready p cap s →
      nodeAt s.store parent = some node →
      (∃ ops, History cap f ops ∧ Recorded p cap s.store ops (afterStore out) ∧
        (replay f ops).1.Matches (afterStore out)) ∧
      ∀ next, RustSearchDriver.QueueImage s next → carriesQueue out next := by
  induction scan with
  | done => exact fun matchStore _ _ => ⟨⟨[], .nil _, .done _, matchStore⟩, fun _ image => image⟩
  | timeout => exact fun matchStore _ _ => ⟨⟨[], .nil _, .done _, matchStore⟩, fun _ _ => trivial⟩
  | limit _ tried =>
    intro f node relation ready selected
    obtain ⟨valid, eq⟩ := attempt_history ready selected relation tried
    exact ⟨⟨[.refusal], .cons valid (.nil _), .refusal tried (.done _), eq⟩, fun _ _ => trivial⟩
  | duplicate _ tried _ ih =>
    intro f node relation ready selected
    obtain ⟨valid, eq, nextReady, fetch, queue⟩ := attempt_history ready selected relation tried
    obtain ⟨⟨ops, history, records, final⟩, same⟩ := ih eq nextReady fetch
    exact ⟨⟨.duplicate :: ops, .cons valid history, .duplicate tried records, final⟩, fun n h => same n (queue n h)⟩
  | enqueue _ tried _ ih =>
    intro f node relation ready selected
    obtain ⟨valid, eq, nextReady, fetch, queue⟩ := attempt_history ready selected relation tried
    obtain ⟨⟨ops, history, records, final⟩, same⟩ := ih eq nextReady fetch
    exact ⟨⟨.enqueue :: ops, .cons valid history, .enqueue tried records, final⟩, fun n h => same n (queue n h)⟩

private theorem pop_history {f : Frame} {next : Nat} {active : State q}
    (visit : HeadVisit p cap next s active) (relation : f.Matches s.store)
    (queue : RustSearchDriver.QueueImage s next) :
    Action.pop.Valid cap f ∧ (f.next .pop).Matches active.store := by
  obtain ⟨n, k, w⟩ := relation
  rw [queue.2, List.length_range'] at w
  have present := visit.present
  refine ⟨by change 0 < f.queued; omega, ?_⟩
  rw [visit.popped]
  simp [Frame.Matches, Frame.next, poll, n, k, w]
  omega

theorem driver_history {next : Nat} {r : Report q}
    (walk : DriverTrace p cap deadline clock s next r) :
    ∀ {f : Frame}, f.Matches s.store → RustSearchDriver.QueueImage s next →
      ∃ ops, History cap f ops ∧ Recorded p cap s.store ops r.after.store ∧
        (replay f ops).1.Matches r.after.store := by
  induction walk with
  | exhausted => exact fun relation _ => ⟨[], .nil _, .done _, relation⟩
  | headTimeout visit _ | found visit _ _ _ =>
    intro f relation queue
    obtain ⟨valid, eq⟩ := pop_history visit relation queue
    exact ⟨[.pop], .cons valid (.nil _), .pop visit (.done _), eq⟩
  | expansionTimeout visit fetch _ scan | stateLimit visit fetch _ scan =>
    intro f relation queue
    obtain ⟨valid, eq⟩ := pop_history visit relation queue
    obtain ⟨⟨ops, history, records, final⟩, _⟩ := prefix_history scan eq visit.ready fetch
    exact ⟨.pop :: ops, .cons valid history, .pop visit records, final⟩
  | advance visit fetch _ _ scan _ ih =>
    intro f relation queue
    obtain ⟨valid, eq⟩ := pop_history visit relation queue
    obtain ⟨⟨ops, history, records, middle⟩, same⟩ := prefix_history scan eq visit.ready fetch
    obtain ⟨more, tail, recordedTail, final⟩ := ih middle (same _ visit.image)
    · refine ⟨.pop :: (ops ++ more), .cons valid (history.append tail), .pop visit (records.append recordedTail), ?_⟩
      simpa only [replay, replay_append] using final

end Trace

open OutputStorage (Fees charged)

theorem bucket_multiple {cap k : Nat} (h : NativeTarget.Buckets cap k) : 4 ∣ k := by
  induction h with
  | empty => exact Nat.dvd_zero _
  | full _ _ ih =>
    unfold NativeTarget.insert
    split
    · exact Nat.dvd_refl _
    · exact dvd_mul_of_dvd_right ih _

def padding (binary : Bool) (k : Nat) :=
  (16 - (NativeTarget.key binary).bytes * k % 16) % 16

theorem padding_zero (binary : Bool) {cap k : Nat} (h : NativeTarget.Buckets cap k) :
    padding binary k = 0 := by
  obtain ⟨n, rfl⟩ := bucket_multiple h
  cases binary <;> simp only [padding, NativeTarget.key, NativeTarget.vector, NativeTarget.pair,
    Bool.false_eq_true, ↓reduceIte] <;> omega

def cells (binary : Bool) (c : Buffers) : List Nat :=
  [(NativeTarget.node binary).bytes * c.nodes,
    NativeTarget.tableBytes binary c.keys (padding binary c.keys),
    NativeTarget.word.bytes * c.fifo,
    (NativeTarget.node binary).bytes * c.oldNodes,
    NativeTarget.tableBytes binary c.oldKeys (padding binary c.oldKeys),
    NativeTarget.word.bytes * c.oldFifo]

theorem payload (binary : Bool) (c : Buffers) :
    (cells binary c).sum = NativeStorage.allocated binary c (padding binary c.keys) (padding binary c.oldKeys) := by
  simp only [cells, List.sum_cons, List.sum_nil, Nat.add_zero, NativeStorage.allocated]
  omega

def bill (f : Fees) (binary : Bool) (c : Buffers) := WalkBudget.bill f (cells binary c)

def threshold (f : Fees) (binary : Bool) (ops : List Action) : Nat :=
  ((seed.resident :: (replay seed ops).2).map (bill f binary)).foldr max 0

theorem fold_max_iff (xs : List Nat) (room : Nat) :
    xs.foldr max 0 ≤ room ↔ ∀ x ∈ xs, x ≤ room := by
  induction xs with
  | nil => simp
  | cons first rest ih => simp [max_le_iff, ih]

theorem threshold_iff (f : Fees) (binary : Bool) (ops : List Action) (room : Nat) :
    threshold f binary ops ≤ room ↔
      ∀ c ∈ seed.resident :: (replay seed ops).2, bill f binary c ≤ room := by
  unfold threshold
  rw [fold_max_iff]
  simp

/-- Check the row part of the search heap against byte charges derived from
the allocation history. The history is justified separately by the walk. -/
def check (f : Fees) (binary : Bool) (ops : List Action) (room : Nat) : Bool :=
  decide (0 < f.alignment ∧ threshold f binary ops ≤ room ∧ room < 2^63)

theorem check_iff (f : Fees) (binary : Bool) (ops : List Action) (room : Nat) :
    check f binary ops room = true ↔ 0 < f.alignment ∧ room < 2^63 ∧
      ∀ c ∈ seed.resident :: (replay seed ops).2, bill f binary c ≤ room := by
  simp only [check, decide_eq_true_eq, threshold_iff]
  tauto

theorem tight {f : Fees} {binary : Bool} {ops : List Action} {room : Nat}
    (ok : check f binary ops room = true) :
    check f binary ops (threshold f binary ops) = true ∧
      ∀ n, n < threshold f binary ops → check f binary ops n = false := by
  obtain ⟨aligned, paid, width⟩ := of_decide_eq_true ok
  refine ⟨decide_eq_true ⟨aligned, le_rfl, paid.trans_lt width⟩, ?_⟩
  intro n below
  exact Bool.eq_false_iff.mpr fun h =>
    (Nat.not_le.mpr below) (of_decide_eq_true h : 0 < f.alignment ∧ threshold f binary ops ≤ n ∧ n < 2^63).2.1

theorem signed {f : Fees} {binary : Bool} {ops : List Action} {room : Nat}
    (ok : check f binary ops room = true) {c : Buffers}
    (atCut : c ∈ seed.resident :: (replay seed ops).2) :
    ∀ n ∈ PhaseBudget.live (cells binary c), n ≤ charged f n ∧ charged f n < 2^63 := by
  obtain ⟨aligned, width, paid⟩ := (check_iff ..).mp ok
  exact WalkBudget.signed aligned (paid c atCut) width

theorem row_bound (binary : Bool) {cap : Nat} {ops : List Action}
    (positive : 0 < cap) (history : History cap seed ops) :
    ∀ c ∈ seed.resident :: (replay seed ops).2,
      NativeStorage.Reachable cap c ∧ (cells binary c).sum ≤ SearchStorage.tables NativeStorage.policy cap := by
  intro c member
  have reaches : NativeStorage.Reachable cap c := by
    rcases List.mem_cons.mp member with rfl | later
    · exact resident_reachable (seed_bounded positive)
    · exact (history.bounds (seed_bounded positive)).2 c later
  refine ⟨reaches, ?_⟩
  rw [payload, padding_zero _ reaches.table, padding_zero _ reaches.oldTable]
  exact reaches.tables binary (by decide) (by decide)

theorem retained_cut (f : Fees) (q : RegexScalarCodec.QueryInput)
    (g : Query) {cap : Nat} {ops : List Action}
    (aligned : 0 < f.alignment) (positive : 0 < cap) (history : History cap seed ops)
    {c : Buffers} (seen : c ∈ seed.resident :: (replay seed ops).2) :
    WalkBudget.bill f (PhaseBudget.kept q g ++ cells (NativeStorage.binary g) c) ≤
      SearchBlocks.reserve f q g cap := by
  let bs := cells (NativeStorage.binary g) c
  have size := (row_bound (NativeStorage.binary g) positive history c seen).2
  have bound : SearchStorage.tables NativeStorage.policy cap ≤
      SearchStorage.peak NativeStorage.policy g cap :=
    (Nat.le_add_right _ _).trans
      ((Nat.le_add_right (SearchStorage.active NativeStorage.policy g cap) _).trans
        (SearchStorage.scan_space NativeStorage.policy g cap))
  have count : (PhaseBudget.live bs).length ≤ SearchBlocks.blockLimit g cap := by
    apply (PhaseBudget.live_facts _).2.2.trans
    change 6 ≤ SearchBlocks.blockLimit g cap
    unfold SearchBlocks.blockLimit
    omega
  exact SearchBlocks.paid (q := q) aligned (size.trans bound) count

theorem threshold_le_reserve (f : Fees) (q : RegexScalarCodec.QueryInput)
    (g : Query) {cap : Nat} {ops : List Action}
    (aligned : 0 < f.alignment) (positive : 0 < cap) (history : History cap seed ops) :
    threshold f (NativeStorage.binary g) ops ≤ SearchBlocks.reserve f q g cap := by
  apply (threshold_iff ..).mpr
  intro c seen
  have paid := retained_cut f q g aligned positive history seen
  rw [WalkBudget.bill_append] at paid
  exact (Nat.le_add_left _ _).trans paid

theorem certificate {b : RegexAbsenceCertificate.Prepared} {cap deadline room : Nat}
    {clock : RustSearchExpand.ObservationSupply} {r : Report b.query}
    (cert : SearchStorage.Certificate NativeStorage.policy b cap deadline room clock r) :
    0 < cap ∧ ∃ key ops, History cap seed ops ∧ Recorded b.profile cap (rootStore key) ops r.after.store ∧
      (replay seed ops).1.Matches r.after.store ∧
      ∀ c ∈ seed.resident :: (replay seed ops).2,
        NativeStorage.Reachable cap c ∧
          (cells (NativeStorage.binary b.query) c).sum ≤ SearchStorage.tables NativeStorage.policy cap := by
  obtain ⟨initial, ⟨key, rooted⟩, _, _, trace⟩ := cert.trace
  have start : seed.Matches initial.store := by simp [Frame.Matches, rooted, rootStore, seed]
  have queue : RustSearchDriver.QueueImage initial 0 := by
    simp [RustSearchDriver.QueueImage, rooted, rootStore]
  have positive : 0 < cap := by
    have nodes := (WalkBudget.initial_ready trace).store.nodesFit
    exact Nat.succ_le_iff.mp (by simpa [rooted, rootStore, forCap] using nodes)
  obtain ⟨ops, history, record, final⟩ := driver_history trace start queue
  rw [rooted] at record
  exact ⟨positive, key, ops, history, record, final, row_bound _ positive history⟩


section Receipt

open BudgetedHeaders (Limit)
open HeaderRoute (Launch)
open MeteredRoute (Price)
open RelationEvidence
open RouteEnvelope (env)

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
    {a : Limit} {l : Launch} {p : Price} {lim : Schema.Limits} {context : Context}
    {raw : List ClockSites.Reading} {pk : CommandTrace.Packet}

def ReceiptRows (pin : Canonical.Capture) (l : Launch) (p : Price)
    (pk : CommandTrace.Packet) : Prop :=
  let binary := NativeStorage.binary p.graphs.query
  let cap := (env pin l.route).cfg.cap.toNat
  0 < cap ∧ ∃ trace : Clock.Trace, ∃ report : Report p.graphs.query, ∃ key ops,
    pk.clock = trace ∧ pk.result.reply = RustNfaBackend.project p.graphs.profile report ∧
      History cap seed ops ∧ Recorded p.graphs.profile cap (rootStore key) ops report.after.store ∧
      (replay seed ops).1.Matches report.after.store ∧
      ∀ c ∈ seed.resident :: (replay seed ops).2,
        NativeStorage.Reachable cap c ∧ (cells binary c).sum ≤ SearchStorage.tables NativeStorage.policy cap

theorem packet_rows (price : MeteredRoute.quote pg l a.fees = some p)
    (request : context.request = l.route.val.fields.request)
    (ran : CommandTrace.run (env pin l.route) pg.guarded.image NativeStorage.policy
      context raw = some pk) : ReceiptRows pin l p pk := by
  have planned := (MeteredRoute.quote_iff.mp price).1
  obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨q, b, r, plan, observed, _, _, rfl⟩ := CommandTrace.produce_iff.mp made
  have expected := (congrArg (BudgetedOutput.plan (env pin l.route) pg.guarded.image.pipeline NativeStorage.policy) request).trans planned
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (expected.symm.trans plan))
  have cert := BudgetedOutput.certify_run plan observed
  obtain ⟨positive, key, ops, good, record, final, cuts⟩ := certificate cert.trace
  exact ⟨positive, r.timed.trace, r.timed.worker, key, ops, rfl, rfl, good, record, final, cuts⟩

/-- The allocation histories use the packet certified by the accepted
original observation in the paired reader. -/
theorem paired_rows {early : Bool} {file : ByteArray} {claim : Delivery.Seen}
    {ans : PairedReceipt.Pair} (price : MeteredRoute.quote pg l a.fees = some p)
    (accepted : PairedReceipt.inspect pg early a lim l p raw file claim = some ans) :
    ∃ pk, CommandTrace.run (env pin l.route) pg.guarded.image NativeStorage.policy
        (PinTransport.earlier lim l) raw = some pk ∧
      pk.file = file ∧ ReceiptRows pin l p pk := by
  obtain ⟨_, observed, original, _, _⟩ := PairedReceipt.inspect_iff.mp accepted
  obtain ⟨bytes, _, ran⟩ := PinTransport.forward price original
  exact ⟨_, ran, bytes.symm, packet_rows price rfl ran⟩

end Receipt
end RegexRel.SourceMatch.Resource.ForwardRows
