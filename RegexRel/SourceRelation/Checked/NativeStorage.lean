module

public import RegexRel.SourceRelation.Checked.NativeTarget
public import RegexRel.SourceRelation.Checked.SearchStorage

/-! Specialize search accounting to the measured row strides. The set
observation reports usable slots. The backing allocation instead charges
buckets, control bytes, padding and a trailing control group. Relocation
moves row headers, leaving separately owned key vectors intact. Normal
allocator returns and the free-before-next-resize discipline are external.
The history hypotheses describe reserve requests, not a claim that all
allocators, targets or Rust implementations follow these rules. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.NativeStorage

open Resource.LiveStorage NativeTarget RustSearchMachine RustSearchStorage
open SearchStorage (Buffers Sets)
open RustSearchExpand (Ready outgoing)
open RustSearchInit (State)

def policy : Policy :=
  ⟨⟨8,2⟩,⟨16,4⟩,⟨word.bytes,1,4,word.bytes,8,pair.bytes,transition.bytes,(node true).bytes,64⟩⟩

def selectPolicy (captureBytes : String) : Option Policy :=
  if admitted captureBytes then some policy else none

theorem select_iff {bytes : String} {p : Policy} :
    selectPolicy bytes = some p ↔ bytes = capture 4096 ∧ policy = p := by
  simp [selectPolicy,admitted_iff]

theorem adequate : SearchStorage.adequate policy = true := by decide +kernel

theorem first_reserve :
    History 1 8 ∧ Resource.LiveStorage.Controls.policy.vector.slots 1 < 8 ∧
    8 ≤ policy.vector.slots 1 := by
  refine ⟨?_,by decide,by decide⟩
  exact History.reserve (History.exact 0 (Nat.zero_le 1)) 1 8 (by decide) (by decide)

theorem relocation {n k k' : Nat} (stride : Nat) (old : History n k) (fresh : History n k') :
    stride * k + stride * k' ≤ policy.vector.resizing stride n :=
  policy.vector.relocation_fits _ _ _ _ old.fits fresh.fits

structure Reachable (cap : Nat) (a : Buffers) : Prop where
  arena : History cap a.nodes
  oldArena : History cap a.oldNodes
  table : Buckets (cap+1) a.keys
  oldTable : Buckets (cap+1) a.oldKeys
  queue : History cap a.fifo
  oldQueue : History cap a.oldFifo
  move : (a.oldKeys = 0 ∧ a.oldFifo = 0) ∨ (a.oldNodes = 0 ∧ a.oldFifo = 0) ∨
    (a.oldNodes = 0 ∧ a.oldKeys = 0)

variable {cap : Nat} {a : Buffers}

theorem Reachable.allowed (h : Reachable cap a) : a.allowed policy cap = true := by
  unfold Buffers.allowed
  exact decide_eq_true ⟨h.arena.fits,h.oldArena.fits,h.table.fits,h.oldTable.fits,
    h.queue.fits,h.oldQueue.fits,h.move⟩

def allocated (binary : Bool) (a : Buffers) (pad oldPad : Nat) :=
  (node binary).bytes * a.nodes + tableBytes binary a.keys pad + word.bytes*a.fifo +
    ((node binary).bytes * a.oldNodes + tableBytes binary a.oldKeys oldPad + word.bytes*a.oldFifo)

theorem Reachable.allocated_le (h : Reachable cap a) (binary : Bool) {pad oldPad : Nat}
    (p : pad ≤ 15) (o : oldPad ≤ 15) :
    allocated binary a pad oldPad ≤ a.bytes policy := by
  have width := (node_fields binary).2.2
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ width) (table_bound binary h.table p))
      (Nat.le_refl _))
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ width) (table_bound binary h.oldTable o))
      (Nat.le_refl _))

theorem Reachable.tables (h : Reachable cap a) (binary : Bool) {pad oldPad : Nat}
    (p : pad ≤ 15) (o : oldPad ≤ 15) :
    allocated binary a pad oldPad ≤ SearchStorage.tables policy cap :=
  (h.allocated_le binary p o).trans (SearchStorage.buffers_fit policy cap a h.allowed)

def snapshot (s : Sample) : Buffers := ⟨s.nodes,s.buckets,s.queue,0,0,0⟩

theorem live_after (n : Nat) : Reachable n (snapshot (after n)) := by
  obtain ⟨eq,_,nodes,queue,table,_⟩ := all_steps n
  rw [eq] at nodes queue table
  exact ⟨nodes,.exact _ (Nat.zero_le _),table.lift (Nat.le_succ _),.empty,queue,
    .exact _ (Nat.zero_le _),.inl ⟨rfl,rfl⟩⟩

def binary : Query → Bool
  | .single _ => false
  | .product .. => true

/-- An allocation is charged once for each distinct backing array, even
when different arrays hold the same subset. -/
inductive KeyUse : Query → Nat → Prop
  | single {g : RustNfaArena.Nfa} {n} (owned : History g.states.length n) :
      KeyUse (.single g) (word.bytes*n)
  | product {kind} {l r : RustNfaArena.Nfa} {n m} (left : History l.states.length n) (right : History r.states.length m) :
      KeyUse (.product kind l r) (word.bytes*n + word.bytes*m)

variable {q : Query}

theorem KeyUse.fits {k : Nat} (h : KeyUse q k) : k ≤ SearchStorage.key policy q := by
  cases h with
  | single h => exact Nat.mul_le_mul_left _ h.fits
  | product l r => exact Nat.add_le_add (Nat.mul_le_mul_left _ l.fits) (Nat.mul_le_mul_left _ r.fits)

theorem key_sum {allocations : List Nat} (owned : ∀ k ∈ allocations, KeyUse q k) :
    allocations.sum ≤ allocations.length * SearchStorage.key policy q := by
  induction allocations with
  | nil => simp
  | cons k ks ih =>
    have head := (owned k (by simp)).fits
    have tail := ih (fun b hb => owned b (List.mem_cons_of_mem _ hb))
    rw [List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm k]
    exact Nat.add_le_add tail head

structure Cut where
  rows : Buffers
  padding : Nat
  oldPadding : Nat
  allocations : List Nat
  references : Nat
  priorReferences : Nat
  bounds : Nat
  priorBounds : Nat
  letters : Nat
  priorLetters : Nat
  workspace : Nat

def Cut.payload (q : Query) (c : Cut) :=
  allocated (binary q) c.rows c.padding c.oldPadding + c.allocations.sum +
    (word.bytes*c.priorReferences + word.bytes*c.references +
     ((4*c.priorBounds + 4*c.bounds) + (4*c.priorLetters + 4*c.letters))) + c.workspace

def endpoints (sets : Sets) := 2 + 2 * RustNfaOutgoing.intervals sets

structure Realizes (cap : Nat) (s : Store q) (sets : Sets) (extra scratch : Nat) (c : Cut) : Prop where
  buffers : Reachable cap c.rows
  pad : c.padding ≤ 15
  priorPad : c.oldPadding ≤ 15
  copies : c.allocations.length = s.nodes.length + s.visited.length + extra
  owned : ∀ k ∈ c.allocations, KeyUse q k
  references : History sets.length c.references
  priorReferences : History sets.length c.priorReferences
  bounds : History (endpoints sets) c.bounds
  priorBounds : History (endpoints sets) c.priorBounds
  letters : History (endpoints sets) c.letters
  priorLetters : History (endpoints sets) c.priorLetters
  space : c.workspace ≤ scratch

variable {s : Store q} {sets : Sets} {extra scratch : Nat} {c : Cut}

theorem Realizes.demand (h : Realizes cap s sets extra scratch c) :
    c.payload q ≤ SearchStorage.demand policy c.rows s sets extra scratch := by
  have keys := key_sum h.owned
  rw [h.copies] at keys
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (h.buffers.allocated_le (binary q) h.pad h.priorPad) keys) ?_) h.space
  unfold SearchStorage.iterator
  rw [Nat.two_mul]
  exact Nat.add_le_add (relocation _ h.priorReferences h.references)
    (Nat.add_le_add (relocation _ h.priorBounds h.bounds) (relocation _ h.priorLetters h.letters))

structure Bounded (cap : Nat) (s : Store q) (sets : Sets) (budget : Nat) : Prop where
  step : ∀ c, Realizes cap s sets 0 (stepWorkspace policy q) c → Cut.payload q c ≤ budget
  clone : ∀ c, Realizes cap s sets 2 0 c → Cut.payload q c ≤ budget
  insert : ∀ k : Key q, Valid q k → k ∉ s.visited →
    ∃ staged, visitedInsert (forCap cap) s k = some (true,staged) ∧
      StoreWF (forCap cap) staged (some k) ∧
      staged.nodes = s.nodes ∧ staged.queue = s.queue ∧ staged.visited = s.visited ++ [k] ∧
      ∀ c, Realizes cap staged sets 1 0 c → Cut.payload q c ≤ budget

theorem specialize {budget : Nat} (h : SearchStorage.StepBound policy cap s sets budget) :
    Bounded cap s sets budget := by
  refine ⟨fun c r => r.demand.trans (h.steps c.rows r.buffers.allowed),
    fun c r => r.demand.trans (h.clone c.rows r.buffers.allowed),?_⟩
  intro k valid fresh
  obtain ⟨staged,entered,safe,nodes,queue,keys,le⟩ := h.insert k valid fresh
  exact ⟨staged,entered,safe,nodes,queue,keys,fun c r => r.demand.trans (le c.rows r.buffers.allowed)⟩

theorem checked_step {profile : Profile q} {before : State q} {source : Key q} {budget : Nat}
    (ready : Ready profile cap before) (valid : Valid q source) (read : outgoing q source = some sets)
    (fits : SearchStorage.peak policy q cap ≤ budget) : Bounded cap before.store sets budget :=
  specialize (SearchStorage.ready_bound policy ready valid read fits)

end RegexRel.SourceRelation.Checked.NativeStorage
