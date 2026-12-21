module

public import RegexRel.RustCostedResources

/-! Modeled payload bytes for prepared forward relation search. Each resize
charges both old and new buffers. Layout strides and capacity ceilings are
external policy contracts. Relocation moves headers without cloning the
backing vectors. Queue capacity uses its high water even after pops.

Graph owners and their backing arrays persist through validation.
Outgoing label references borrow them. Search nodes, visited keys and
queue remain live through witness reconstruction and are released before
normal validation. During validation the witness and old relation tag
remain live while NFA workspace and a new tag are used. Allocator metadata,
compiled frames, preparation, and internal-error formatting are external. -/

@[expose] public section
namespace RegexRel.SourceRelation.Resource.LiveStorage

open RustSearchMachine RustSearchStorage
open RustSearchInit (State)
open RustSearchDriver (Report DriverTrace)
open RustSearchExpand (ObservationSupply)
open RustNfaArena (Nfa)
open RustSearchResources (fanout)

structure Growth where
  initialSlots : Nat
  slotsPerEntry : Nat

def Growth.slots (growth : Growth) (highWater : Nat) : Nat :=
  growth.initialSlots + growth.slotsPerEntry * highWater

def Growth.frozen (growth : Growth) (stride highWater : Nat) : Nat :=
  stride * growth.slots highWater

def Growth.resizing (growth : Growth) (stride highWater : Nat) : Nat :=
  2 * growth.frozen stride highWater

theorem Growth.resizing_mono (growth : Growth) (stride : Nat) {a b : Nat} (le : a ≤ b) :
    growth.resizing stride a ≤ growth.resizing stride b :=
  Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left stride
    (Nat.add_le_add_left (Nat.mul_le_mul_left growth.slotsPerEntry le) growth.initialSlots))

theorem Growth.relocation_fits (growth : Growth) (stride highWater old fresh : Nat)
    (oldFits : old ≤ growth.slots highWater) (freshFits : fresh ≤ growth.slots highWater) :
    stride * old + stride * fresh ≤ growth.resizing stride highWater := by
  simpa [Growth.resizing, Growth.frozen, Nat.two_mul] using
    Nat.add_le_add (Nat.mul_le_mul_left stride oldFits) (Nat.mul_le_mul_left stride freshFits)

structure Layout where
  usize : Nat
  boolean : Nat
  scalar : Nat
  labelRef : Nat
  interval : Nat
  stateRow : Nat
  transitionRow : Nat
  nodeRow : Nat
  hashRow : Nat

structure Policy where
  vector : Growth
  hash : Growth
  layout : Layout

def graphPayload (policy : Policy) (graph : Nfa) : Nat :=
  let vec := policy.vector
  let size := policy.layout
  vec.frozen size.stateRow graph.states.length +
    (graph.states.map (fun row =>
      vec.frozen size.usize row.epsilon.length +
      vec.frozen size.transitionRow row.transitions.length +
      (row.transitions.map (fun t => vec.frozen size.interval t.label.val.length)).sum)).sum

/-- The shared constructor requires the caller's actual alias contract.
Equal graph contents also permit two distinct allocations. -/
inductive Owners : Query → Type where
  | unary (graph : Nfa) : Owners (.single graph)
  | distinct (kind : ProductQuery) (left right : Nfa) : Owners (.product kind left right)
  | shared (kind : ProductQuery) (graph : Nfa) : Owners (.product kind graph graph)

def retained (policy : Policy) {query : Query} : Owners query → Nat
  | .unary graph | .shared _ graph => graphPayload policy graph
  | .distinct _ left right => graphPayload policy left + graphPayload policy right

theorem separate_equal_graphs_charge_two (policy : Policy) (kind : ProductQuery) (graph : Nfa) :
    retained policy (.distinct kind graph graph) =
      retained policy (.shared kind graph) + graphPayload policy graph := rfl

def subsetPayload (policy : Policy) (cells : Nat) : Nat :=
  policy.vector.resizing policy.layout.usize cells

def keyPayload (policy : Policy) : (query : Query) → Key query → Nat
  | .single _, key => subsetPayload policy key.length
  | .product _ _ _, (left, right) => subsetPayload policy left.length + subsetPayload policy right.length

def keyCeiling (policy : Policy) : Query → Nat
  | .single graph => subsetPayload policy graph.states.length
  | .product _ left right => subsetPayload policy left.states.length + subsetPayload policy right.states.length

private theorem subset_length {states : Nat} {cells : List Nat}
    (valid : RustNfaSubset.Canonical states cells) : cells.length ≤ states := by
  have distinct : cells.Nodup := List.Pairwise.imp Nat.ne_of_lt valid.1
  have within : cells ⊆ List.range states := fun id got => List.mem_range.mpr (valid.2 id got)
  simpa using distinct.length_le_of_subset within

theorem key_payload_bound (policy : Policy) (query : Query) (key : Key query)
    (valid : Valid query key) : keyPayload policy query key ≤ keyCeiling policy query := by
  cases query with
  | single graph => exact policy.vector.resizing_mono _ (subset_length valid)
  | product kind left right =>
    exact Nat.add_le_add (policy.vector.resizing_mono _ (subset_length valid.1))
      (policy.vector.resizing_mono _ (subset_length valid.2))

/-- The layout charges inline parent fields in each node row and control
bytes in each hash row. Separately charge the owned key backing arrays. -/
def storePayload (policy : Policy) {query : Query} (cap : Nat) (store : Store query) : Nat :=
  policy.vector.resizing policy.layout.nodeRow store.nodes.length +
    policy.hash.resizing policy.layout.hashRow store.visited.length +
    policy.vector.resizing policy.layout.usize cap +
    ((allocatedKeys store).map (keyPayload policy query)).sum +
    (store.visited.map (keyPayload policy query)).sum

def storeCeiling (policy : Policy) (query : Query) (cap : Nat) : Nat :=
  policy.vector.resizing policy.layout.nodeRow cap +
    policy.hash.resizing policy.layout.hashRow (cap + 1) +
    policy.vector.resizing policy.layout.usize cap +
    cap * keyCeiling policy query +
    (cap + 1) * keyCeiling policy query

private theorem sum_for_keys {α : Type} (keys : List α) (cost : α → Nat) (ceiling : Nat)
    (fitted : ∀ key ∈ keys, cost key ≤ ceiling) :
    (keys.map cost).sum ≤ keys.length * ceiling := by
  induction keys with
  | nil => simp
  | cons key rest ih =>
    have head := fitted key (by simp)
    have tail := ih (fun elt member => fitted elt (List.mem_cons_of_mem _ member))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem store_payload_bound (policy : Policy) {query : Query} (cap : Nat) (store : Store query)
    {pending : Option (Key query)} (wf : StoreWF (forCap cap) store pending) :
    storePayload policy cap store ≤ storeCeiling policy query cap := by
  have nodes :
      ((allocatedKeys store).map (keyPayload policy query)).sum ≤ cap * keyCeiling policy query := by
    have each (key : Key query) (present : key ∈ allocatedKeys store) : Valid query key :=
      wf.admitted key ((wf.synchronized key).mpr (.inl present))
    have length : (allocatedKeys store).length ≤ cap := by
      simpa [allocatedKeys, forCap] using wf.nodesFit
    exact (sum_for_keys _ _ _ fun key present => key_payload_bound policy query key (each key present)).trans
      (Nat.mul_le_mul_right _ length)
  have visited :
      (store.visited.map (keyPayload policy query)).sum ≤ (cap + 1) * keyCeiling policy query :=
    (sum_for_keys _ _ _ fun key present => key_payload_bound policy query key (wf.admitted key present)).trans
      (Nat.mul_le_mul_right _ wf.keysFit)
  have nodeRows := policy.vector.resizing_mono policy.layout.nodeRow wf.nodesFit
  have hashRows := policy.hash.resizing_mono policy.layout.hashRow wf.keysFit
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add nodeRows hashRows) _) nodes) visited

theorem refusal_key_accounting {query : Query} {cap : Nat} {store : Store query} {key : Key query}
    (wf : StoreWF (forCap cap) store (some key)) (full : store.nodes.length = cap) :
    key ∈ store.visited ∧ key ∉ allocatedKeys store ∧ store.visited.length = cap + 1 :=
  ⟨(wf.synchronized key).mpr (.inr rfl), wf.pendingNew key rfl,
    RustSearchResources.pending_at_cap wf full⟩

def labelCeiling : Query → Nat
  | .single graph => (RustNfaOutgoing.labels graph.states).length
  | .product _ left right => (RustNfaOutgoing.labels left.states).length + (RustNfaOutgoing.labels right.states).length

private theorem labels_follow_rows {a b : List RustNfaArena.State} (part : a.Sublist b) :
    (RustNfaOutgoing.labels a).Sublist (RustNfaOutgoing.labels b) := by
  induction part with
  | slnil => exact .slnil
  | cons row _ ih =>
    simp only [RustNfaOutgoing.labels, List.flatMap_cons] at ih ⊢
    exact ih.trans (List.sublist_append_right _ _)
  | cons_cons row _ ih =>
    simp only [RustNfaOutgoing.labels, List.flatMap_cons] at ih ⊢
    exact List.Sublist.append (List.Sublist.refl _) ih

private theorem unary_label_count (graph : Nfa) (key : List Nat) (sets : List RustAstAdapter.CheckedSet)
    (valid : RustNfaSubset.Canonical graph.states.length key)
    (read : RustNfaOutgoing.outgoing graph key = some sets) :
    sets.length ≤ (RustNfaOutgoing.labels graph.states).length := by
  obtain ⟨selected, extraction, part⟩ := RustNfaOutgoing.selected_sublist graph.states key valid
  have emitted : RustNfaOutgoing.outgoing graph key = some (RustNfaOutgoing.labels selected) := by
    simp [RustNfaOutgoing.outgoing, extraction]
  have exactLabels := Option.some.inj (emitted.symm.trans read)
  rw [← exactLabels]
  exact (labels_follow_rows part).length_le

theorem label_count_bound (query : Query) (key : Key query) (sets : List RustAstAdapter.CheckedSet)
    (valid : Valid query key) (read : RustSearchExpand.outgoing query key = some sets) :
    sets.length ≤ labelCeiling query := by
  cases query with
  | single graph => exact unary_label_count graph key sets valid read
  | product kind left right =>
    obtain ⟨a, b⟩ := key
    obtain ⟨_, _, lread, _, _⟩ := RustNfaOutgoing.outgoing_contract left a valid.1
    obtain ⟨_, _, rread, _, _⟩ := RustNfaOutgoing.outgoing_contract right b valid.2
    have output := RustNfaOutgoing.product_order left right a b _ _ lread rread
    have same := Option.some.inj (output.symm.trans read)
    rw [← same, List.length_append]
    exact Nat.add_le_add (unary_label_count _ _ _ valid.1 lread) (unary_label_count _ _ _ valid.2 rread)

/-- Workspace contract for the targets and their moved iterator, the
closure stack, result and retained source subset, first operand result and
the two Boolean marks arrays. Subset and candidate clone storage is added
separately from this primitive contract. -/
def stepWorkspace (policy : Policy) (query : Query) : Nat :=
  6 * subsetPayload policy (stateCount query) +
    2 * policy.vector.resizing policy.layout.boolean (stateCount query)

def expansionCeiling (policy : Policy) (query : Query) : Nat :=
  stepWorkspace policy query + 2 * keyCeiling policy query +
    policy.vector.resizing policy.layout.labelRef (labelCeiling query) +
    2 * policy.vector.resizing policy.layout.scalar (fanout query)

def reconstruction (policy : Policy) (letters utf8Bytes : Nat) : Nat :=
  policy.vector.resizing policy.layout.scalar letters +
    policy.vector.resizing 1 utf8Bytes + policy.vector.resizing 1 11

def validation (policy : Policy) (query : Query) (utf8Bytes : Nat) : Nat :=
  policy.vector.resizing 1 utf8Bytes + 2 * policy.vector.resizing 1 11 +
    keyCeiling policy query + stepWorkspace policy query

def peakPayload (policy : Policy) {query : Query} (owners : Owners query) (cap : Nat) : Nat :=
  retained policy owners +
    max (storeCeiling policy query cap +
      max (expansionCeiling policy query) (reconstruction policy cap (4 * cap)))
      (validation policy query (4 * cap))

def expansionPayload (policy : Policy) {query : Query} (owners : Owners query)
    (cap : Nat) (store : Store query) (sets : List RustAstAdapter.CheckedSet) : Nat :=
  retained policy owners + storePayload policy cap store +
    (stepWorkspace policy query + 2 * keyCeiling policy query +
      policy.vector.resizing policy.layout.labelRef sets.length +
      policy.vector.resizing policy.layout.scalar (2 + 2 * RustNfaOutgoing.intervals sets) +
      policy.vector.resizing policy.layout.scalar (RustSearchExpand.representatives sets).length)

theorem expansion_payload_sound (policy : Policy) {query : Query} (owners : Owners query)
    (cap : Nat) (store : Store query) {pending : Option (Key query)}
    (wf : StoreWF (forCap cap) store pending) {key : Key query} (valid : Valid query key)
    {sets : List RustAstAdapter.CheckedSet} (read : RustSearchExpand.outgoing query key = some sets) :
    expansionPayload policy owners cap store sets ≤ peakPayload policy owners cap := by
  have storeBound := store_payload_bound policy cap store wf
  have labelRoom := policy.vector.resizing_mono policy.layout.labelRef
    (label_count_bound query key sets valid read)
  have boundaryCount := RustSearchResources.outgoing_bound query key sets valid read
  have boundaryRoom := policy.vector.resizing_mono policy.layout.scalar boundaryCount
  have representativeRoom := policy.vector.resizing_mono policy.layout.scalar
    ((RustSearchExpand.length_bound sets).trans boundaryCount)
  have scalarRoom := Nat.add_le_add boundaryRoom representativeRoom
  have branchBound := le_max_left (expansionCeiling policy query) (reconstruction policy cap (4 * cap))
  have searchBound := le_max_left (storeCeiling policy query cap +
      max (expansionCeiling policy query) (reconstruction policy cap (4 * cap)))
      (validation policy query (4 * cap))
  unfold expansionPayload peakPayload
  rw [Nat.add_assoc (retained policy owners)]
  refine Nat.add_le_add_left ?_ _
  apply le_trans _ searchBound
  refine Nat.add_le_add storeBound (le_trans ?_ branchBound)
  unfold expansionCeiling
  omega

def witnessPayload (policy : Policy) {query : Query} (owners : Owners query)
    (cap : Nat) (store : Store query) (word : List Scalar) : Nat :=
  let bytes := (RustSearchWitness.encode word).utf8ByteSize
  retained policy owners +
    max (storePayload policy cap store + reconstruction policy word.length bytes)
      (validation policy query bytes)

theorem witness_payload_sound (policy : Policy) {query : Query} (owners : Owners query)
    (cap : Nat) (store : Store query) {pending : Option (Key query)}
    (wf : StoreWF (forCap cap) store pending) (word : List Scalar) (length : word.length ≤ cap) :
    witnessPayload policy owners cap store word ≤ peakPayload policy owners cap := by
  have bytes := (RustCostedResources.witness_byte_bound word).trans (Nat.mul_le_mul_left 4 length)
  have storeBound := store_payload_bound policy cap store wf
  have reconstructBound : reconstruction policy word.length (RustSearchWitness.encode word).utf8ByteSize ≤
      reconstruction policy cap (4 * cap) :=
    Nat.add_le_add_right (Nat.add_le_add (policy.vector.resizing_mono _ length)
      (policy.vector.resizing_mono _ bytes)) _
  have validateBound : validation policy query (RustSearchWitness.encode word).utf8ByteSize ≤
      validation policy query (4 * cap) :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (policy.vector.resizing_mono _ bytes) _) _) _
  unfold witnessPayload peakPayload
  apply Nat.add_le_add_left
  apply max_le
  · exact (Nat.add_le_add storeBound (reconstructBound.trans (le_max_right _ _))).trans (le_max_left _ _)
  · exact validateBound.trans (le_max_right _ _)

def terminalPayload (policy : Policy) {query : Query} (owners : Owners query)
    (cap : Nat) (report : Report query) : Nat :=
  match report.reason with
  | .found word => witnessPayload policy owners cap report.after.store word
  | _ => retained policy owners + storePayload policy cap report.after.store + expansionCeiling policy query

private theorem trace_witness_length {query : Query} {profile : Profile query} {cap deadline next : Nat}
    {clock : ObservationSupply} {before : State query} {report : Report query}
    (trace : DriverTrace profile cap deadline clock before next report)
    (word : List Scalar) (found : report.reason = .found word) : word.length ≤ cap := by
  induction trace with
  | @found before active next candidate node visit fetched reconstructed bad =>
    have same : candidate = word := RustSearchDriver.Stop.found.inj found
    rw [← same]
    have length := (RustSearchWitness.reconstruct_length active.store visit.ready.parents next
      (List.getElem?_eq_some_iff.mp fetched).1 candidate reconstructed).1
    exact length.trans (visit.present.le.trans visit.beforeReady.store.nodesFit)
  | advance _ _ _ _ _ _ ih => exact ih found
  | exhausted | headTimeout | expansionTimeout | stateLimit => contradiction

private theorem terminal_store_sound (policy : Policy) {query : Query} (owners : Owners query)
    (cap : Nat) (store : Store query) {pending : Option (Key query)}
    (wf : StoreWF (forCap cap) store pending) :
    retained policy owners + storePayload policy cap store + expansionCeiling policy query ≤
      peakPayload policy owners cap := by
  have storeBound := store_payload_bound policy cap store wf
  unfold peakPayload
  rw [Nat.add_assoc]
  apply Nat.add_le_add_left
  exact (Nat.add_le_add storeBound (le_max_left _ _)).trans (le_max_left _ _)

def preflight (policy : Policy) {query : Query} (owners : Owners query)
    (cap maxWord available : Nat) : Bool :=
  decide (0 < cap ∧ cap + 1 ≤ maxWord ∧ stateCount query ≤ maxWord ∧
    cap * (fanout query + 1) ≤ maxWord ∧ 4 * cap ≤ maxWord ∧
    peakPayload policy owners cap ≤ maxWord ∧ peakPayload policy owners cap ≤ available)

def RefusalEvidence {query : Query} (cap : Nat) (report : Report query) : Prop :=
  match report.reason with
  | .stateLimit _ _ =>
    report.after.store.nodes.length = cap ∧
      ∃ key, key ∈ report.after.store.visited ∧ key ∉ allocatedKeys report.after.store ∧
        report.after.store.visited.length = cap + 1
  | _ => True

/-- A sufficient payload preflight transfers to the finite driver without a
successful execution premise. Timeout and refusal remain possible normal
outcomes. This theorem uses the declared expansion workspace ceiling as a
charge and the predecessor trace to derive the actual witness charge. -/
theorem live_payload_sound (policy : Policy) {query : Query} (owners : Owners query)
    (profile : Profile query) (cap deadline maxWord available : Nat) (clock : ObservationSupply)
    (accepted : preflight policy owners cap maxWord available = true) :
    ∃ report, RustSearchDriver.run profile cap deadline clock = some report ∧
      terminalPayload policy owners cap report ≤ available ∧ RefusalEvidence cap report := by
  have admitted : 0 < cap ∧ cap + 1 ≤ maxWord ∧ stateCount query ≤ maxWord ∧
    cap * (fanout query + 1) ≤ maxWord ∧ 4 * cap ≤ maxWord ∧
    peakPayload policy owners cap ≤ maxWord ∧ peakPayload policy owners cap ≤ available :=
    of_decide_eq_true accepted
  obtain ⟨positive, _, _, polls, _, _, payload⟩ := admitted
  have work := (Nat.mul_le_mul_left cap (Nat.le_succ (fanout query))).trans polls
  obtain ⟨report, initial, ran, safe, _, trace⟩ := RustSearchDriver.run_with_trace
    profile cap deadline (fanout query) maxWord clock positive work (RustSearchResources.outgoing_bound query)
  refine ⟨report, ran, ?_⟩
  obtain ⟨reason, after⟩ := report
  cases reason with
  | found word =>
    have wordLength := trace_witness_length trace word rfl
    exact ⟨(witness_payload_sound policy owners cap after.store safe.store word wordLength).trans payload,
      trivial⟩
  | stateLimit id suffix =>
    obtain ⟨⟨key, pending⟩, full⟩ := safe
    exact ⟨(terminal_store_sound policy owners cap after.store pending).trans payload,
      full, key, refusal_key_accounting pending full⟩
  | exhausted | timeoutHead | timeoutExpansion =>
    exact ⟨(terminal_store_sound policy owners cap after.store safe.store).trans payload, trivial⟩

namespace Controls

def policy : Policy := ⟨⟨4, 2⟩, ⟨16, 4⟩, ⟨8, 1, 4, 8, 8, 48, 32, 64, 64⟩⟩

def graph := RustSearchInit.Controls.noEdges

theorem simultaneous_buffers_exceed_either_alone :
    policy.vector.frozen 8 1 < policy.vector.resizing 8 1 := by decide +kernel

theorem retained_alias_through_validation :
    let shared := Owners.shared .inclusion graph
    let distinct := Owners.distinct .inclusion graph graph
    retained policy shared > 0 ∧
      peakPayload policy distinct 1 = peakPayload policy shared 1 + graphPayload policy graph := by decide +kernel

theorem admits_unary_and_product :
    preflight policy (.unary graph) 1 65536 65536 = true ∧
      preflight policy (.distinct .inclusion graph graph) 1 65536 65536 = true := by decide +kernel

theorem omitting_the_refusal_slot_undercharges_the_table :
    policy.hash.resizing policy.layout.hashRow 1 < policy.hash.resizing policy.layout.hashRow (1 + 1) := by
  decide +kernel

end Controls

end RegexRel.SourceRelation.Resource.LiveStorage
