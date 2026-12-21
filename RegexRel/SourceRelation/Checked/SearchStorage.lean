module

public import RegexRel.SourceRelation.Checked.LiveStorage
public import RegexRel.SourceRelation.Checked.Preflight
public import RegexRel.SourceRelation.Checked.Workers

/-! Peak payload of an admitted forward search, in bytes.

This projection counts independent key arrays in both the predecessor
arena and visited table. Relocating one collection copies row headers,
without cloning the backing arrays. Capacity bounds include a slot for
the first refused key and use queue high water. The producing step, clone
and insertion are sequential. At refusal the moved clone and the original
candidate coexist. Validation starts after the search store is released.

The caller owns the retained graphs throughout. Strides, growth envelopes,
the single-relocating-buffer contract, step scratch, normal returns and
the UTF-8 collection policy remain explicit model assumptions. Costs omit
stack, allocator metadata, diagnostics and publication. Peak is computed
using natural arithmetic before checking the modeled machine width. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.SearchStorage

open Resource.LiveStorage
open RustSearchMachine RustSearchStorage
open RustSearchDriver (Report DriverTrace HeadVisit StoreSafe)
open RustSearchExpand (Ready ObservationSupply PrefixTrace Result outgoing representatives)
open RustSearchInit (State)
open RustSearchResources (fanout outgoing_bound)
open RegexAbsenceCertificate (Prepared)
open MatchRelG3CliEndpoint (wordMax)

/-- These checks exclude zero charges and growth rates that cannot
accommodate an unbounded entry count. Actual byte strides for the
chosen target must independently be justified by the caller. -/
def adequate (p : Policy) : Bool :=
  decide (0 < p.vector.slotsPerEntry ∧ 0 < p.hash.slotsPerEntry ∧
    0 < p.layout.usize ∧ 0 < p.layout.boolean ∧ 4 ≤ p.layout.scalar ∧
    0 < p.layout.labelRef ∧ 0 < p.layout.nodeRow ∧ 0 < p.layout.hashRow)

def arena (p : Policy) (cap : Nat) := p.vector.frozen p.layout.nodeRow cap
def visited (p : Policy) (cap : Nat) := p.hash.frozen p.layout.hashRow (cap + 1)
def queue (p : Policy) (cap : Nat) := p.vector.frozen p.layout.usize cap

def tables (p : Policy) (cap : Nat) :=
  arena p cap + visited p cap + queue p cap +
    max (arena p cap) (max (visited p cap) (queue p cap))

/-- Capacities of parallel old and replacement allocations, in slots.
The zero fields identify collections that are not relocating. -/
structure Buffers where
  nodes : Nat
  keys : Nat
  fifo : Nat
  oldNodes : Nat
  oldKeys : Nat
  oldFifo : Nat

def Buffers.allowed (p : Policy) (cap : Nat) (a : Buffers) : Bool :=
  decide (a.nodes ≤ p.vector.slots cap ∧ a.oldNodes ≤ p.vector.slots cap ∧
    a.keys ≤ p.hash.slots (cap + 1) ∧ a.oldKeys ≤ p.hash.slots (cap + 1) ∧
    a.fifo ≤ p.vector.slots cap ∧ a.oldFifo ≤ p.vector.slots cap ∧
    ((a.oldKeys = 0 ∧ a.oldFifo = 0) ∨ (a.oldNodes = 0 ∧ a.oldFifo = 0) ∨
      (a.oldNodes = 0 ∧ a.oldKeys = 0)))

def Buffers.bytes (p : Policy) (a : Buffers) : Nat :=
  p.layout.nodeRow * a.nodes + p.layout.hashRow * a.keys + p.layout.usize * a.fifo +
  (p.layout.nodeRow * a.oldNodes + p.layout.hashRow * a.oldKeys + p.layout.usize * a.oldFifo)

theorem buffers_fit (p : Policy) (cap : Nat) (a : Buffers) (h : a.allowed p cap = true) :
    a.bytes p ≤ tables p cap := by
  simp only [Buffers.allowed,decide_eq_true_eq] at h
  obtain ⟨hn,on,hk,ok,hf,ofifo,chosen⟩ := h
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hn)
    (Nat.mul_le_mul_left _ hk)) (Nat.mul_le_mul_left _ hf)) ?_
  rcases chosen with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ <;> simp only [x,y,Nat.mul_zero,zero_add,add_zero]
  · exact (Nat.mul_le_mul_left _ on).trans (le_max_left _ _)
  · exact (Nat.mul_le_mul_left _ ok).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (Nat.mul_le_mul_left _ ofifo).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem tables_sharp (p : Policy) (cap : Nat) :
    ∃ a : Buffers, a.allowed p cap = true ∧ a.bytes p = tables p cap := by
  let v := p.vector.slots cap
  let h := p.hash.slots (cap + 1)
  by_cases n : max (visited p cap) (queue p cap) ≤ arena p cap
  · refine ⟨⟨v,h,v,v,0,0⟩,by simp [Buffers.allowed,v,h],?_⟩
    rw [tables,max_eq_left n]
    simp [Buffers.bytes,arena,visited,queue,Growth.frozen,v,h]
  · rw [tables,max_eq_right (le_of_not_ge n)]
    by_cases k : queue p cap ≤ visited p cap
    · refine ⟨⟨v,h,v,0,h,0⟩,by simp [Buffers.allowed,v,h],?_⟩
      rw [max_eq_left k]
      simp [Buffers.bytes,arena,visited,queue,Growth.frozen,v,h]
    · refine ⟨⟨v,h,v,0,0,v⟩,by simp [Buffers.allowed,v,h],?_⟩
      rw [max_eq_right (le_of_not_ge k)]
      simp [Buffers.bytes,arena,visited,queue,Growth.frozen,v,h]

/-- A stored key owns exactly one backing vector per side. Its capacity
allowance uses the graph state count even if the subset is sparse. -/
def key (p : Policy) : Query → Nat
  | .single g => p.vector.frozen p.layout.usize g.states.length
  | .product _ l r => p.vector.frozen p.layout.usize l.states.length +
      p.vector.frozen p.layout.usize r.states.length

def active (p : Policy) (q : Query) (cap : Nat) := tables p cap + (cap + cap) * key p q

def iterator (p : Policy) (refs bounds : Nat) :=
  p.vector.resizing p.layout.labelRef refs + 2 * p.vector.resizing p.layout.scalar bounds

def slotWork (p : Policy) (q : Query) :=
  max (stepWorkspace p q) (2 * key p q)

def scan (p : Policy) (q : Query) :=
  iterator p (labelCeiling q) (fanout q) + slotWork p q

def peak (p : Policy) (q : Query) (cap : Nat) :=
  max (active p q cap + max (scan p q) (reconstruction p (cap - 1) (4 * (cap - 1))))
    (validation p q (4 * (cap - 1)))

def check (p : Policy) (b : Prepared) (cap available : Nat) : Bool :=
  Resource.prepareCheck cap b && adequate p && decide (peak p b.query cap ≤ wordMax) &&
    decide (peak p b.query cap ≤ available)

theorem check_iff (p : Policy) (b : Prepared) (cap available : Nat) :
    check p b cap available = true ↔ Resource.prepareCheck cap b = true ∧ adequate p = true ∧
      peak p b.query cap ≤ wordMax ∧ peak p b.query cap ≤ available := by
  simp [check,and_assoc]

theorem check_least (p : Policy) (b : Prepared) (cap available : Nat)
    (ok : check p b cap available = true) :
    ∀ n, check p b cap n = true ↔ peak p b.query cap ≤ n := by
  obtain ⟨t,a,w,_⟩ := (check_iff _ _ _ _).mp ok
  intro n
  simp [check_iff,t,a,w]

variable {q : Query} {profile : Profile q} {cap deadline id : Nat}
  {clock : ObservationSupply} {before after : State q} {r : Report q}

theorem frozen_lower {g : Growth} {stride : Nat} (rg : 0 < g.slotsPerEntry)
    (rs : 0 < stride) (cells : Nat) : cells ≤ g.frozen stride cells := by
  have rate : cells ≤ g.slotsPerEntry * cells := Nat.le_mul_of_pos_left cells rg
  exact (rate.trans (Nat.le_add_left _ _)).trans (Nat.le_mul_of_pos_left _ rs)

theorem widths (p : Policy) (q : Query) (cap : Nat) (valid : adequate p = true) :
    cap + 1 ≤ peak p q cap ∧ stateCount q ≤ peak p q cap ∧
    4 * (cap - 1) ≤ peak p q cap ∧ fanout q ≤ peak p q cap := by
  simp only [adequate,decide_eq_true_eq] at valid
  obtain ⟨vg,hg,_,b,c,_,_,hash⟩ := valid
  have hk : cap + 1 ≤ visited p cap := frozen_lower hg hash _
  have state := frozen_lower vg b (stateCount q)
  have reps := frozen_lower vg (show 0 < p.layout.scalar from by omega) (fanout q)
  have bytes := frozen_lower vg (show 0 < (1:Nat) from by decide) (4 * (cap - 1))
  unfold peak active tables scan iterator slotWork stepWorkspace reconstruction Growth.resizing
  omega

abbrev Sets := List RustAstAdapter.CheckedSet

def demand (p : Policy) (a : Buffers) (store : Store q) (sets : Sets)
    (temporaries scratch : Nat) :=
  a.bytes p + (store.nodes.length + store.visited.length + temporaries) * key p q +
    iterator p sets.length (2 + 2 * RustNfaOutgoing.intervals sets) + scratch

theorem iter_fits (p : Policy) (source : Key q) (sets : Sets)
    (valid : Valid q source) (read : outgoing q source = some sets) :
    iterator p sets.length (2 + 2 * RustNfaOutgoing.intervals sets) ≤
      iterator p (labelCeiling q) (fanout q) :=
  Nat.add_le_add (p.vector.resizing_mono _ (label_count_bound _ _ _ valid read))
    (Nat.mul_le_mul_left _ (p.vector.resizing_mono _ (outgoing_bound _ _ _ valid read)))

variable {sets : Sets} {node : Node q} {source : Key q}

/-- The visited table already owns the clone. Exactly one original
candidate is still held locally. The same statement holds for a normal
insertion just before append and for refusal just before cleanup. -/
theorem pending_balance (p : Policy) (a : Buffers) (store : Store q) (sets : Sets)
    (candidate : Key q) (fresh : candidate ∉ store.visited)
    (wf : StoreWF (forCap cap) store none)
    (counts : store.visited.length = store.nodes.length)
    (valid : Valid q candidate) :
    ∃ staged, visitedInsert (forCap cap) store candidate = some (true,staged) ∧
      StoreWF (forCap cap) staged (some candidate) ∧
      staged.nodes = store.nodes ∧ staged.queue = store.queue ∧
      staged.visited = store.visited ++ [candidate] ∧
      demand p a staged sets 1 0 = demand p a store sets 2 0 := by
  have room : store.visited.length < (forCap cap).visited := by
    rw [counts]
    exact Nat.lt_succ_of_le wf.nodesFit
  obtain ⟨staged,enter,safe⟩ := inserted_pending (forCap cap) store candidate wf valid fresh room
  have shape := (visited_insert_contract (forCap cap) store candidate).2.1 fresh room
  have eq := congrArg Prod.snd (Option.some.inj (enter.symm.trans shape))
  change staged = _ at eq
  subst staged
  refine ⟨_, enter,safe,rfl,rfl,rfl,?_⟩
  simp [demand,Nat.add_assoc]

/-- One active expansion. Both temporary copies exist at insertion, even
when the visited test is negative for freshness and no entry survives. -/
structure StepBound (p : Policy) (cap : Nat) (store : Store q) (sets : Sets)
    (budget : Nat) : Prop where
  normal : StoreWF (forCap cap) store none
  steps : ∀ a : Buffers, a.allowed p cap = true →
    demand p a store sets 0 (stepWorkspace p q) ≤ budget
  clone : ∀ a : Buffers, a.allowed p cap = true → demand p a store sets 2 0 ≤ budget
  insert : ∀ k : Key q, Valid q k → k ∉ store.visited →
    ∃ staged, visitedInsert (forCap cap) store k = some (true,staged) ∧
      StoreWF (forCap cap) staged (some k) ∧
      staged.nodes = store.nodes ∧ staged.queue = store.queue ∧
      staged.visited = store.visited ++ [k] ∧
      ∀ a : Buffers, a.allowed p cap = true → demand p a staged sets 1 0 ≤ budget

theorem scan_space (p : Policy) (q : Query) (cap : Nat) :
    active p q cap + (iterator p (labelCeiling q) (fanout q) + slotWork p q) ≤ peak p q cap :=
  (Nat.add_le_add_left (le_max_left _ _) _).trans (le_max_left _ _)

theorem ready_bound (p : Policy) (ready : Ready profile cap before)
    (valid : Valid q source) (read : outgoing q source = some sets)
    {budget : Nat} (fits : peak p q cap ≤ budget) :
    StepBound p cap before.store sets budget := by
  have iter := iter_fits p source sets valid read
  have keys : (before.store.nodes.length + before.store.visited.length) * key p q ≤
      (cap + cap) * key p q := by
    rw [ready.counts]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add ready.store.nodesFit ready.store.nodesFit)
  have common := (scan_space p q cap).trans fits
  unfold active slotWork at common
  have clones (a : Buffers) (allowed : a.allowed p cap = true) :
      demand p a before.store sets 2 0 ≤ budget := by
    have tablesOK := buffers_fit p cap a allowed
    unfold demand
    rw [Nat.add_mul (before.store.nodes.length + before.store.visited.length) 2]
    omega
  refine ⟨ready.store, ?_, clones, ?_⟩
  · intro a allowed
    have tablesOK := buffers_fit p cap a allowed
    unfold demand
    rw [Nat.add_zero]
    omega
  · intro k inside fresh
    obtain ⟨staged,enter,safe,cells,fifo,keys',_⟩ :=
      pending_balance p ⟨0,0,0,0,0,0⟩ before.store sets k fresh ready.store ready.counts inside
    refine ⟨staged,enter,safe,cells,fifo,keys',?_⟩
    intro a allowed
    simpa only [demand,cells,keys',List.length_append,List.length_singleton,Nat.add_assoc]
      using clones a allowed

/-- The quantifier covers every prefix of the actual representative list,
including the empty prefix before the first poll and all completed
duplicate or enqueued transitions. -/
structure ScanBound (p : Policy) (profile : Profile q) (cap id deadline : Nat)
    (clock : ObservationSupply) (initial : State q) (sets : Sets) (budget : Nat) : Prop where
  inputs : sets.length ≤ labelCeiling q ∧ (representatives sets).length ≤ fanout q
  every : ∀ (letters : List Scalar), letters <+: representatives sets →
    ∀ result, RustSearchExpand.run profile cap id deadline clock letters initial = some result →
    match result with
    | .complete st | .timeout st _ => StepBound p cap st.store sets budget
    | .limit st _ =>
        st.store.nodes.length = cap ∧ st.store.visited.length = cap + 1 ∧
        (∃ k, k ∈ st.store.visited ∧ k ∉ allocatedKeys st.store) ∧
        ∀ a : Buffers, a.allowed p cap = true → demand p a st.store sets 1 0 ≤ budget

theorem scan_bound (p : Policy) (ready : Ready profile cap before)
    (fetch : nodeAt before.store id = some node)
    (read : outgoing q node.key = some sets)
    {budget : Nat} (fits : peak p q cap ≤ budget) (deadline : Nat) (clock : ObservationSupply) :
    ScanBound p profile cap id deadline clock before sets budget := by
  have valid : Valid q node.key := ready.store.admitted node.key
    ((ready.store.synchronized node.key).mpr (.inl (List.mem_map_of_mem (List.mem_of_getElem? fetch))))
  refine ⟨⟨label_count_bound _ _ _ valid read,(RustSearchExpand.length_bound sets).trans
    (outgoing_bound _ _ _ valid read)⟩,?_⟩
  intro letters _ result ran
  obtain ⟨out,executed,account⟩ :=
    RustSearchExpand.expand_prefix_invariant profile cap id deadline _ clock letters before node
      ready fetch (Nat.le_refl _)
  cases Option.some.inj (executed.symm.trans ran)
  cases result with
  | complete st | timeout st _ => exact ready_bound p account.1 valid read fits
  | limit st rest =>
    obtain ⟨⟨k,pending⟩,_,_,_,_,_,_,full⟩ := account
    obtain ⟨present,missing,count⟩ := refusal_key_accounting pending full
    refine ⟨full,count,⟨k,present,missing⟩,?_⟩
    intro a allows
    have table := buffers_fit p cap a allows
    have iter := iter_fits p node.key sets valid read
    have working := (scan_space p q cap).trans fits
    unfold active slotWork at working
    unfold demand
    rw [full,count,show cap + (cap + 1) + 1 = (cap + cap) + 2 by omega,Nat.add_mul (cap+cap) 2]
    omega

/-- Workload of one validation step. The target iterator owns its target
vector. The visited and transition mark arrays can overlap. Each side's
matching call finishes before the next one starts. -/
def sideStep (p : Policy) (current targets pending closed states : Nat) :=
  subsetPayload p current + subsetPayload p targets + subsetPayload p pending +
    subsetPayload p closed + 2 * p.vector.resizing p.layout.boolean states

theorem cells_bound {ids : List Nat} {states : Nat}
    (unique : ids.Nodup) (inside : ∀ i ∈ ids, i < states) : ids.length ≤ states := by
  have within : ids ⊆ List.range states := fun i member => List.mem_range.mpr (inside i member)
  simpa using unique.length_le_of_subset within

theorem step_workspace (p : Policy) {g : RustNfaArena.Nfa} (s : RustSearchMachine.Side g)
    (small : g.states.length ≤ stateCount q) (current : List Nat)
    (valid : RustNfaSubset.Canonical g.states.length current) (ch : Scalar) :
    ∃ targets closed,
      RustNfaStep.targets g s.capacity ch current = some targets ∧
      RustNfaStep.step g s.capacity current ch = some closed ∧
      RustNfaSubset.Canonical g.states.length closed ∧
      ∀ done work, RustNfaClosure.Invariant g targets done work →
        sideStep p current.length targets.length work.pending.length closed.length
          g.states.length ≤ stepWorkspace p q := by
  obtain ⟨targets,got,uniq,inside,_⟩ := RustNfaStep.targets_contract s.wellFormed s.capacity
    s.reserved ch current valid.2
  obtain ⟨_,closed,advanced,canonical,_,_⟩ := RustNfaStep.step_contract s.wellFormed s.capacity
    s.reserved current ch valid
  refine ⟨targets,closed,got,advanced,canonical,?_⟩
  intro done work invariant
  have fits {n : Nat} (le : n ≤ g.states.length) :
      subsetPayload p n ≤ subsetPayload p (stateCount q) :=
    p.vector.resizing_mono _ (le.trans small)
  have src := fits (cells_bound (List.Pairwise.imp Nat.ne_of_lt valid.1) valid.2)
  have tgt := fits (cells_bound uniq inside)
  have stk := fits ((Nat.le_add_right _ done.length).trans (RustNfaClosure.count_bound invariant))
  have dst := fits (cells_bound (List.Pairwise.imp Nat.ne_of_lt canonical.1) canonical.2)
  have marks := p.vector.resizing_mono p.layout.boolean small
  unfold sideStep stepWorkspace
  omega

/-- Prefixes include the empty prefix and all prefixes after an early
dead subset. This covers the shorter Rust path as well. -/
def SideReplay (p : Policy) (q : Query) {g : RustNfaArena.Nfa} (s : RustSearchMachine.Side g)
    (word : List Scalar) (budget : Nat) : Prop :=
  ∀ used ch rest, word = used ++ ch :: rest →
    ∃ current targets closed,
      RustNfaStep.runWord g s.capacity used = some current ∧
      RustNfaStep.targets g s.capacity ch current = some targets ∧
      RustNfaStep.step g s.capacity current ch = some closed ∧
      ∀ done work, RustNfaClosure.Invariant g targets done work →
        p.vector.resizing 1 (RustSearchWitness.encode word).utf8ByteSize +
          2 * p.vector.resizing 1 11 + keyCeiling p q +
          sideStep p current.length targets.length work.pending.length closed.length
            g.states.length ≤ budget

theorem side_replay (p : Policy) {g : RustNfaArena.Nfa} (s : RustSearchMachine.Side g)
    (small : g.states.length ≤ stateCount q) (word : List Scalar) {budget : Nat}
    (fits : validation p q (RustSearchWitness.encode word).utf8ByteSize ≤ budget) :
    SideReplay p q s word budget := by
  intro used ch rest _
  obtain ⟨current,read,canonical,_⟩ := RustNfaStep.run_word_contract s.wellFormed
    s.capacity s.reserved used
  obtain ⟨targets,closed,got,computed,_,covers⟩ := step_workspace p s small current canonical ch
  refine ⟨current,targets,closed,read,got,computed,?_⟩
  intro done work invariant
  exact (Nat.add_le_add_left (covers done work invariant) _).trans fits

def Replay (p : Policy) (word : List Scalar) (budget : Nat) : (q : Query) → Profile q → Prop
  | .single g, s => SideReplay p (.single g) s word budget
  | .product k l r, (left,right) =>
    SideReplay p (.product k l r) left word budget ∧
      SideReplay p (.product k l r) right word budget

theorem validation_replay (p : Policy) (profile : Profile q) (word : List Scalar) {budget : Nat}
    (fits : validation p q (RustSearchWitness.encode word).utf8ByteSize ≤ budget) :
    Replay p word budget q profile := by
  cases q with
  | single => exact side_replay p profile (Nat.le_refl _) word fits
  | product k l r =>
    exact ⟨side_replay p profile.1 (Nat.le_add_right _ _) word fits,
      side_replay p profile.2 (Nat.le_add_left _ _) word fits⟩

theorem predecessor_depth (walk : DriverTrace profile cap deadline clock before id r)
    {word : List Scalar} (found : r.reason = .found word) :
    word.length < cap := by
  induction walk with
  | @found prev st n candidate selected visit got computed _ =>
    have same := RustSearchDriver.Stop.found.inj found
    subst word
    have len := (RustSearchWitness.reconstruct_length st.store visit.ready.parents n
      (List.getElem?_eq_some_iff.mp got).1 candidate computed).1
    exact lt_of_le_of_lt len (visit.present.trans_le visit.beforeReady.store.nodesFit)
  | advance _ _ _ _ _ _ ih => exact ih found
  | exhausted | headTimeout | expansionTimeout | stateLimit => contradiction

theorem reconstruction_mono (p : Policy) {x y u v : Nat} (a : x ≤ y) (b : u ≤ v) :
    reconstruction p x u ≤ reconstruction p y v :=
  Nat.add_le_add_right (Nat.add_le_add (p.vector.resizing_mono _ a)
    (p.vector.resizing_mono _ b)) _

theorem validation_mono (p : Policy) (q : Query) {u v : Nat} (b : u ≤ v) :
    validation p q u ≤ validation p q v :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (p.vector.resizing_mono _ b) _) _) _

structure WitnessBound (p : Policy) (profile : Profile q) (cap : Nat) (word : List Scalar)
    (budget : Nat) : Prop where
  depth : word.length < cap
  bytes : (RustSearchWitness.encode word).utf8ByteSize ≤ 4 * (cap - 1)
  reconstructing : active p q cap +
    reconstruction p word.length (RustSearchWitness.encode word).utf8ByteSize ≤ budget
  validating : validation p q (RustSearchWitness.encode word).utf8ByteSize ≤ budget
  operands : Replay p word budget q profile

theorem witness_bound (p : Policy) (profile : Profile q) {word : List Scalar}
    (len : word.length < cap) {budget : Nat} (fits : peak p q cap ≤ budget) :
    WitnessBound p profile cap word budget := by
  have small : word.length ≤ cap - 1 := by omega
  have bytes := (RustCostedResources.witness_byte_bound word).trans (Nat.mul_le_mul_left 4 small)
  have read := (validation_mono p q bytes).trans ((le_max_right _ _).trans fits)
  refine ⟨len,bytes,?_,read,validation_replay p profile word read⟩
  apply le_trans _ ((le_max_left _ _).trans fits)
  exact Nat.add_le_add_left ((reconstruction_mono p small bytes).trans (le_max_right _ _)) _

def settled (p : Policy) (a : Buffers) (st : Store q) :=
  a.bytes p + (st.nodes.length + st.visited.length) * key p q

theorem normal_store (p : Policy) (ready : Ready profile cap before)
    (a : Buffers) (honest : a.allowed p cap = true) :
    settled p a before.store ≤ active p q cap := by
  unfold settled
  rw [ready.counts]
  exact Nat.add_le_add (buffers_fit _ _ _ honest)
    (Nat.mul_le_mul_right _ (Nat.add_le_add ready.store.nodesFit ready.store.nodesFit))

def terminal (p : Policy) (a : Buffers) (report : Report q) :=
  let current := settled p a report.after.store
  match report.reason with
  | .found word => max (current +
      reconstruction p word.length (RustSearchWitness.encode word).utf8ByteSize)
      (validation p q (RustSearchWitness.encode word).utf8ByteSize)
  | .stateLimit .. =>
      -- The table owns the clone. The unappended local is still live.
      current + key p q + iterator p (labelCeiling q) (fanout q)
  | .timeoutExpansion .. => current + iterator p (labelCeiling q) (fanout q)
  | _ => current

theorem terminal_covered (p : Policy) (walk : DriverTrace profile cap deadline clock before id r)
    (safe : StoreSafe profile cap r) (a : Buffers) (honest : a.allowed p cap = true) :
    terminal p a r ≤ peak p q cap ∧ RefusalEvidence cap r := by
  have work := scan_space p q cap
  have ordinary : active p q cap ≤ peak p q cap := (Nat.le_add_right _ _).trans work
  obtain ⟨reason,st⟩ := r
  cases reason with
  | found word =>
    have span := witness_bound p profile (predecessor_depth walk (word := word) rfl)
      (Nat.le_refl _)
    exact ⟨max_le ((Nat.add_le_add_right (normal_store p safe a honest) _).trans
      span.reconstructing) span.validating, trivial⟩
  | stateLimit id rest =>
    obtain ⟨⟨k,pending⟩,full⟩ := safe
    obtain ⟨present,absent,count⟩ := refusal_key_accounting pending full
    refine ⟨?_,full,k,present,absent,count⟩
    change settled p a st.store + key p q + iterator p (labelCeiling q) (fanout q) ≤ _
    have bound := buffers_fit _ _ _ honest
    change st.store.nodes.length = cap at full
    change st.store.visited.length = cap + 1 at count
    unfold settled
    rw [full,count,show cap + (cap+1) = cap + cap + 1 by omega,Nat.add_mul (cap+cap) 1,Nat.one_mul]
    unfold active slotWork at work
    omega
  | timeoutExpansion id rest =>
    refine ⟨?_,trivial⟩
    exact (Nat.add_le_add (normal_store p safe a honest) (Nat.le_add_right _ _)).trans work
  | exhausted | timeoutHead => exact ⟨(normal_store p safe a honest).trans ordinary,trivial⟩

/-- The initial two key owners fit the resident bound. Closure scratch
is already covered before both collections finish initialization. -/
theorem seed_covered (p : Policy) (q : Query) (cap : Nat) (positive : 0 < cap)
    (a : Buffers) (honest : a.allowed p cap = true) :
    a.bytes p + 2 * key p q + stepWorkspace p q ≤ peak p q cap := by
  have occupied := Nat.add_le_add (buffers_fit _ _ _ honest)
    (Nat.mul_le_mul_right (key p q) (show 2 ≤ cap + cap by omega))
  exact (Nat.add_le_add occupied ((le_max_left _ _).trans (Nat.le_add_left _ _))).trans
    (scan_space p q cap)

/-- Universal over the admissible collection capacities at each instant.
The head and prefix clauses are reusable at each visit of the very same
driver trace, including states that did not survive to the report. -/
structure Certificate (p : Policy) (b : Prepared) (cap deadline available : Nat)
    (clock : ObservationSupply) (report : Report b.query) : Prop where
  prepared : Resource.prepareCheck cap b = true
  adequatePolicy : adequate p = true
  reserved : peak p b.query cap ≤ available
  machine : peak p b.query cap ≤ wordMax
  trace : ∃ initial : State b.query, (∃ k, initial.store = RustSearchInit.rootStore k) ∧
    initial.generated = 0 ∧ initial.observations = 0 ∧
    DriverTrace b.profile cap deadline clock initial 0 report
  counted : report.after.store.nodes.length ≤ wordMax ∧ report.after.store.visited.length ≤ wordMax ∧
    report.after.store.queue.length ≤ wordMax ∧ report.after.generated ≤ wordMax ∧
    report.after.observations ≤ wordMax
  seed : ∀ a : Buffers, a.allowed p cap = true →
    a.bytes p + 2 * key p b.query + stepWorkspace p b.query ≤ available
  heads : ∀ (st : State b.query), Ready b.profile cap st →
    ∀ a : Buffers, a.allowed p cap = true → settled p a st.store ≤ available
  scans : ∀ (st : State b.query) i node sets, Ready b.profile cap st →
    nodeAt st.store i = some node → outgoing b.query node.key = some sets →
    ScanBound p b.profile cap i deadline clock st sets available
  stopped : ∀ a : Buffers, a.allowed p cap = true → terminal p a report ≤ available
  pending : RefusalEvidence cap report
  found : ∀ word, report.reason = .found word →
    WitnessBound p b.profile cap word available ∧
    RustNfaBackend.validate b.profile (RustNfaBackend.project b.profile report) =
      some (RustNfaBackend.project b.profile report)

/-- Existence follows from successful preflight even when the worker will
refuse a key or observe an expired deadline. All prefixes are covered
independently of the actual timing supply. -/
theorem worker_run (p : Policy) (b : Prepared) (cap deadline available : Nat)
    (clock : ObservationSupply) {worker : Worker b.query}
    (refines : worker.Refines) (ok : check p b cap available = true) :
    ∃ report, worker b.profile cap deadline clock = some report ∧
      Certificate p b cap deadline available clock report := by
  obtain ⟨checked,policy,width,room⟩ := (check_iff _ _ _ _).mp ok
  have counters := (Resource.prepare_check_width _ _ checked).2
  obtain ⟨report,initial,ran,safe,seeded,steps,reads,walk⟩ :=
    Worker.terminates refines b.profile cap deadline wordMax clock counters.positive counters.transitions
  have head : active p b.query cap ≤ peak p b.query cap :=
    (Nat.le_add_right _ _).trans (scan_space _ _ _)
  have zero : Buffers.allowed p cap ⟨0,0,0,0,0,0⟩ = true := by simp [Buffers.allowed]
  refine ⟨report,ran,checked,policy,room,width,⟨initial,seeded,steps,reads,walk⟩,
    Resource.checked_worker_word_safe _ _ _ refines checked clock report ran,
    fun a h => (seed_covered p _ cap counters.positive a h).trans room,
    fun _ ready a h => (normal_store p ready a h).trans (head.trans room),
    fun _ _ _ _ ready fetch offered => scan_bound p ready fetch offered room deadline clock,
    fun a h => (terminal_covered p walk safe a h).1.trans room,
    (terminal_covered p walk safe _ zero).2,?_⟩
  intro word got
  have valid := (Worker.found_minimum refines b.profile cap deadline clock counters.positive
    report ran word got).1
  exact ⟨witness_bound p b.profile (predecessor_depth walk got) room,
    (RustNfaBackend.validate_witness_accepts_generated b.profile report word got valid).2⟩

theorem checked_run {mir : String} {image : Checked.Image}
    (admitted : Checked.decode mir = some image) (p : Policy) (b : Prepared)
    (cap deadline available : Nat) (clock : ObservationSupply)
    (ok : check p b cap available = true) :
    ∃ report, Checked.execute image b.profile cap deadline clock = some report ∧
      Certificate p b cap deadline available clock report :=
  worker_run p b cap deadline available clock (worker_refines admitted b.query) ok

theorem key_double (p : Policy) (q : Query) : keyCeiling p q = 2 * key p q := by
  cases q <;> simp [keyCeiling,key,subsetPayload,Growth.resizing,Nat.mul_add]

theorem active_fits (p : Policy) (q : Query) (cap : Nat) :
    active p q cap ≤ storeCeiling p q cap := by
  have hkey : key p q ≤ keyCeiling p q := by rw [key_double]; omega
  have nodes := Nat.mul_le_mul_left cap hkey
  have keys : cap * key p q ≤ (cap + 1) * keyCeiling p q := Nat.mul_le_mul (Nat.le_succ cap) hkey
  unfold active tables arena visited queue storeCeiling Growth.resizing
  rw [Nat.add_mul cap cap]
  omega

theorem scan_fits (p : Policy) (q : Query) : scan p q ≤ expansionCeiling p q := by
  have hkey := key_double p q
  unfold scan iterator slotWork expansionCeiling
  omega

/-- Under the more precise phase and relocation contracts stated above,
including the same retained owners never increases the earlier envelope. -/
theorem improves_envelope (p : Policy) (owners : Owners q) (cap : Nat) :
    retained p owners + peak p q cap ≤ peakPayload p owners cap := by
  have len : cap - 1 ≤ cap := Nat.sub_le ..
  have bytes := Nat.mul_le_mul_left 4 len
  have work := scan_fits p q
  have store := active_fits p q cap
  have recover := reconstruction_mono p len bytes
  have validate := validation_mono p q bytes
  exact Nat.add_le_add_left (max_le_max
    (Nat.add_le_add store (max_le_max work recover)) validate) _

/-- A planned state cap can be reduced without increasing peak demand.
The new cap still needs its own preparation checks. -/
theorem peak_mono (p : Policy) (q : Query) {lo hi : Nat} (h : lo ≤ hi) :
    peak p q lo ≤ peak p q hi := by
  have sum := Nat.mul_le_mul_right (key p q) (Nat.add_le_add h h)
  have len : lo - 1 ≤ hi - 1 := by omega
  have bytes := Nat.mul_le_mul_left 4 len
  have recover := reconstruction_mono p len bytes
  have validate := validation_mono p q bytes
  have grow (g : Growth) (stride : Nat) {x y : Nat} (small : x ≤ y) :
      g.frozen stride x ≤ g.frozen stride y :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ small) _)
  have nodes := grow p.vector p.layout.nodeRow h
  have keys := grow p.hash p.layout.hashRow (Nat.add_le_add_right h 1)
  have fifo := grow p.vector p.layout.usize h
  have base : tables p lo ≤ tables p hi := Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add nodes keys) fifo) (max_le_max nodes (max_le_max keys fifo))
  exact max_le_max (Nat.add_le_add (Nat.add_le_add base sum)
    (max_le_max (Nat.le_refl (scan p q)) recover)) validate

end RegexRel.SourceRelation.Checked.SearchStorage
