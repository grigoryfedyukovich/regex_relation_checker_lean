module

public import RegexRel.SourceRelation.Checked.NativeStorage

/-! Reconstruct live search allocations from the owned store. The seed node
and FIFO have capacity one. The initial clone belongs to the node arena,
while later clones belong to the visited table. A pending refusal still owns
the original candidate. The FIFO high water may exceed its current length.

The modeled library uses exact clones, append growth with floor four,
deletion-free buckets and single collection relocation. A cut reserves both
old and new iterator buffers. These are sufficient charges under the growth
model. No inference about allocator success or OS residency is made here. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.ReserveTrace

open NativeTarget NativeStorage
open SearchStorage (Buffers Sets)
open RustSearchMachine RustSearchStorage
open RustSearchInit (State)
open RustSearchExpand (Ready outgoing representatives)
open Resource.LiveStorage (stepWorkspace)

set_option maxHeartbeats 1800000

/-- An exact seed is extended one push at a time. -/
def slots (seed : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if n < seed then n+1 else grow (slots seed n) (n+1) 4

theorem vector_history (seed n : Nat) :
    History n (slots seed n) ∧ n ≤ slots seed n := by
  induction n with
  | zero => exact ⟨.exact 0 (Nat.le_refl _),Nat.le_refl _⟩
  | succ n ih =>
    rw [slots]
    split
    · exact ⟨.exact _ (Nat.le_refl _),Nat.le_refl _⟩
    · have old := ih.1.lift (Nat.le_succ _)
      exact ⟨.reserve old _ _ (Nat.le_refl _) (by decide),
        (grow_bounds old.fits (Nat.le_refl _) (by decide : 4 ≤ 8)).2.1⟩

theorem vector_seed (seed n : Nat) (le : n ≤ seed) : slots seed n = n := by
  cases n with
  | zero => rfl
  | succ n => rw [slots, ite_eq_left (show n < seed from le)]

theorem vector_push (seed n : Nat) (le : seed ≤ n) :
    slots seed (n+1) = grow (slots seed n) (n+1) 4 := by
  rw [slots,ite_eq_right (Nat.not_lt.mpr le)]

theorem vector_mono (seed : Nat) : Monotone (slots seed) := by
  apply monotone_nat_of_le_succ
  intro n
  by_cases h : seed ≤ n
  · rw [vector_push _ _ h]
    exact (grow_bounds (((vector_history seed n).1.lift (Nat.le_succ _)).fits)
      (Nat.le_refl _) (by decide : 4 ≤ 8)).1
  · rw [vector_seed _ _ (by omega),vector_seed _ _ (by omega)]
    omega

/-- The sampled usable capacity and the bucket count differ at every
nonempty table. Count deletion-free insertions, including the seed. -/
def buckets (n : Nat) := (after n).buckets

theorem bucket_history (n : Nat) : Buckets n (buckets n) := by
  obtain ⟨e,_,_,_,k,_⟩ := all_steps n
  rw [e] at k
  exact k

theorem bucket_push (n : Nat) : buckets (n+1) =
    if usable (buckets n) < n+1 then NativeTarget.insert (buckets n) else buckets n := by
  simp only [buckets,after,Sample.step,(all_steps n).1]
  rfl

theorem bucket_room (n : Nat) : n ≤ usable (buckets n) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have shape := (bucket_history n).shape
    rw [bucket_push]
    split
    · unfold usable at ih ⊢
      unfold NativeTarget.insert
      split <;> omega
    · omega

theorem bucket_full (n : Nat) :
    buckets (n+1) ≠ buckets n ↔ usable (buckets n) = n := by
  have fits := bucket_room n
  rw [bucket_push]
  unfold NativeTarget.insert
  split
  · split <;> omega
  · omega

inductive Move where
  | idle | arena | table | fifo
  deriving DecidableEq, Repr

/-- A relocation can retain the previous backing array at the last push.
At a non-growing push, no duplicate allocation is booked. -/
def old (f : Nat → Nat) (n : Nat) : Nat :=
  if f (n-1) = f n then 0 else f (n-1)

theorem previous {n water : Nat} (seed : Nat) (le : n ≤ water) :
    History water (old (slots seed) n) := by
  unfold old
  split
  · exact .exact _ (Nat.zero_le _)
  · exact (vector_history _ _).1.lift (by omega)

theorem old_table {n water : Nat} (le : n ≤ water) : Buckets water (old buckets n) := by
  unfold old
  split
  · exact .empty
  · exact (bucket_history _).lift (by omega)

/-- A duplicate insertion may trigger a reserve before lookup finishes.
The live table can therefore be one attempted insertion ahead. -/
def attempted (n k : Nat) := if usable k < n+1 then NativeTarget.insert k else k

def AtSize (n k : Nat) := k = buckets n ∨ k = buckets (n+1)

theorem attempt_exact {n k : Nat} (h : AtSize n k) : attempted n k = buckets (n+1) := by
  rcases h with rfl | rfl
  · exact (bucket_push n).symm
  · exact ite_eq_right (Nat.not_lt.mpr (bucket_room _))

theorem duplicate_preserves {n k : Nat} (h : AtSize n k) :
    AtSize n (attempted n k) ∧ AtSize (n+1) (attempted n k) := by
  rw [attempt_exact h]
  exact ⟨.inr rfl,.inl rfl⟩

theorem hit_relocation {n k : Nat} (h : AtSize n k) (changed : attempted n k ≠ k) :
    usable k = n ∧ old buckets (n+1) = k := by
  rw [attempt_exact h] at changed
  rcases h with rfl | rfl
  · exact ⟨(bucket_full n).mp changed,by simp [old,Ne.symm changed]⟩
  · contradiction

theorem duplicate_grows :
    usable (buckets 3) = 3 ∧ usable (attempted 3 (buckets 3)) = 7 ∧
      attempted 3 (attempted 3 (buckets 3)) = attempted 3 (buckets 3) := by decide +kernel

def pressure (n v : Nat) := if v = n then v+1 else v

theorem pressure_bounds {n v cap : Nat} (nodes : n ≤ cap) (keys : v ≤ cap+1) :
    v ≤ pressure n v ∧ pressure n v ≤ cap+1 := by unfold pressure; split <;> omega

theorem seed_le (n : Nat) : slots 2 n ≤ slots 0 n := by
  match n with
  | 0 | 1 | 2 => decide
  | n+3 =>
    suffices eq : slots 2 (n+3) = slots 0 (n+3) from eq.le
    induction n with
    | zero => decide
    | succ n ih =>
      rw [vector_push _ _ (by omega),vector_push 0 _ (by omega),ih]

/-- If the filter reuses the boundary vector, its capacity still reflects
the input size. A freshly collected vector instead follows its output. -/
theorem filter_reuse {n used : Nat} (kept : used ≤ n) :
    max (slots 2 n) (slots 0 used) ≤ slots 0 n :=
  max_le (seed_le n) (vector_mono 0 kept)

def probeRow (i : Nat) :=
  let c := slots 1 i
  let n := slots 2 (max 2 i)
  String.intercalate "\t" ([i,c,c,c,usable (buckets i),usable (buckets (i+1)),
    slots 0 i,i,n,n].map toString)

def probe := String.intercalate "\n" ((List.range 256).map fun n => probeRow (n+1)) ++ "\n"

def accepts (transcript : String) := transcript == probe

theorem probe_exact (s : String) : accepts s = true ↔ s = probe := by simp [accepts]

def rows (n v w : Nat) (mode : Move) : Buffers :=
  ⟨slots 1 n,buckets (pressure n v),slots 1 w,
    if mode = .arena then old (slots 1) n else 0,
    if mode = .table then old buckets (pressure n v) else 0,
    if mode = .fifo then old (slots 1) w else 0⟩

theorem reachable {n v w cap : Nat} (hn : n ≤ cap) (hv : v ≤ cap+1)
    (hw : w ≤ cap) (mode : Move) : Reachable cap (rows n v w mode) := by
  have room := (pressure_bounds hn hv).2
  have empty : History cap 0 := .exact _ (Nat.zero_le _)
  refine ⟨(vector_history _ _).1.lift hn,?_,(bucket_history _).lift room,?_,
    (vector_history _ _).1.lift hw,?_,?_⟩
  · simp only [rows]; split
    · exact previous _ hn
    · exact empty
  · simp only [rows]; split
    · exact old_table room
    · exact .empty
  · simp only [rows]; split
    · exact previous _ hw
    · exact empty
  · cases mode <;> simp [rows]

theorem resident {n v w queued : Nat} (live : queued ≤ w) (mode : Move) :
    n ≤ (rows n v w mode).nodes ∧ v ≤ usable (rows n v w mode).keys ∧
      queued ≤ (rows n v w mode).fifo :=
  ⟨(vector_history _ _).2,(show v ≤ pressure n v by unfold pressure; split <;> omega).trans (bucket_room _),live.trans (vector_history _ _).2⟩

def cells (clone : Bool) (n : Nat) := if clone then n else slots 0 n

theorem cell_history {n limit : Nat} (clone : Bool) (le : n ≤ limit) :
    History limit (cells clone n) ∧ n ≤ cells clone n := by
  cases clone
  · exact ⟨(vector_history _ _).1.lift le,(vector_history _ _).2⟩
  · exact ⟨.exact _ le,Nat.le_refl _⟩

def keyBytes (clone : Bool) : (q : Query) → Key q → Nat
  | .single _, k => word.bytes * cells clone k.length
  | .product .., (l,r) => word.bytes * cells clone l.length + word.bytes * cells clone r.length

theorem valid_length {n : Nat} {a : List Nat} (ok : RustNfaSubset.Canonical n a) :
    a.length ≤ n :=
  SearchStorage.cells_bound (List.Pairwise.imp Nat.ne_of_lt ok.1) ok.2

theorem owned (clone : Bool) (q : Query) (k : Key q) (valid : Valid q k) :
    KeyUse q (keyBytes clone q k) := by
  cases q with
  | single _ => exact .single (cell_history _ (valid_length valid)).1
  | product _ _ _ =>
    exact .product (cell_history clone (valid_length valid.1)).1
      (cell_history clone (valid_length valid.2)).1

variable {q : Query} {s : Store q} {cap w : Nat} {pending : Option (Key q)}

/-- The first element follows the seed branch. Every later element has
the opposite ownership. No pointer equality between keys is assumed. -/
def column (seedClone : Bool) (q : Query) : List (Key q) → List Nat
  | [] => []
  | first::tail => keyBytes seedClone q first :: tail.map (keyBytes (!seedClone) q)

theorem column_length (c : Bool) (ks : List (Key q)) :
    (column c q ks).length = ks.length := by cases ks <;> simp [column]

theorem column_owns (c : Bool) {ks : List (Key q)} (ok : ∀ k ∈ ks, Valid q k) :
    ∀ n ∈ column c q ks, KeyUse q n := by
  cases ks with
  | nil => simp [column]
  | cons a rest =>
    intro n h
    rcases List.mem_cons.mp h with rfl | tail
    · exact owned c q a (ok a (by simp))
    · obtain ⟨k,mem,rfl⟩ := List.mem_map.mp tail
      exact owned _ q k (ok k (List.mem_cons_of_mem _ mem))

abbrev Local (q : Query) := List (Bool × Key q)

def owners (s : Store q) (tmp : Local q) :=
  column true q (allocatedKeys s) ++ column false q s.visited ++
  tmp.map fun k => keyBytes k.1 q k.2

theorem count (s : Store q) (tmp : Local q) :
    (owners s tmp).length = s.nodes.length + s.visited.length + tmp.length := by
  simp [owners,column_length,allocatedKeys,Nat.add_assoc]

theorem arrays (wf : StoreWF (forCap cap) s pending) (tmp : Local q)
    (valid : ∀ k ∈ tmp, Valid q k.2) : ∀ bytes ∈ owners s tmp, KeyUse q bytes := by
  intro bytes found
  rcases List.mem_append.mp found with old | dynamic
  · rcases List.mem_append.mp old with nodes | keys
    · exact column_owns true (fun k h => wf.admitted k ((wf.synchronized k).mpr (.inl h))) _ nodes
    · exact column_owns false wf.admitted _ keys
  · obtain ⟨k,mem,rfl⟩ := List.mem_map.mp dynamic
    exact owned _ q _ (valid k mem)

/-- Iterator buffers, including a second full buffer for any earlier
relocation and boundary reuse by the scalar filter. The two non-scalar sentinels seed the boundary vector. -/
def project (s : Store q) (sets : Sets) (tmp : Local q) (workspace w : Nat) (mode : Move) : Cut :=
  let n := endpoints sets
  ⟨rows s.nodes.length s.visited.length w mode,15,15,owners s tmp,
    slots 0 sets.length,slots 0 sets.length,
    slots 2 n,slots 2 n,slots 0 n,slots 0 n,workspace⟩

theorem realizes (wf : StoreWF (forCap cap) s pending) (water : w ≤ cap)
    (sets : Sets) (tmp : Local q) (valid : ∀ k ∈ tmp, Valid q k.2) (workspace : Nat) (mode : Move) :
    Realizes cap s sets tmp.length workspace (project s sets tmp workspace w mode) := by
  exact ⟨reachable wf.nodesFit wf.keysFit water mode,Nat.le_refl _,Nat.le_refl _,count s tmp,arrays wf tmp valid,
    (vector_history _ _).1,(vector_history _ _).1,(vector_history _ _).1,(vector_history _ _).1,
    (vector_history _ _).1,(vector_history _ _).1,Nat.le_refl _⟩

theorem row_room (s : Store q) (sets : Sets) (tmp : Local q) (workspace : Nat)
    (live : s.queue.length ≤ w) (mode : Move) :
    let c := project s sets tmp workspace w mode
    s.nodes.length ≤ c.rows.nodes ∧ s.visited.length ≤ usable c.rows.keys ∧
    s.queue.length ≤ c.rows.fifo ∧ sets.length ≤ c.references ∧ endpoints sets ≤ c.bounds ∧
    (representatives sets).length ≤ c.letters := by
  obtain ⟨a,b,d⟩ := resident (n := s.nodes.length) (v := s.visited.length) live mode
  exact ⟨a,b,d,(vector_history _ _).2,(vector_history _ _).2,
    (RustSearchExpand.length_bound sets).trans (vector_history _ _).2⟩

variable {profile : Profile q} {before : State q} {source : Key q} {sets : Sets} {budget : Nat}

def copies (q : Query) (k : Key q) : Local q := [(false,k),(true,k)]

def held (q : Query) (k : Key q) : Local q := [(false,k)]

theorem step_fit (ready : Ready profile cap before)
    (valid : Valid q source) (read : outgoing q source = some sets)
    (fits : SearchStorage.peak policy q cap ≤ budget) (water : w ≤ cap) (mode : Move) :
    (project before.store sets [] (stepWorkspace policy q) w mode).payload q ≤ budget := by
  exact (checked_step ready valid read fits).step _
    (realizes ready.store water sets [] (by simp) _ mode)

theorem clone_fit (ready : Ready profile cap before)
    (valid : Valid q source) (read : outgoing q source = some sets)
    (fits : SearchStorage.peak policy q cap ≤ budget) (water : w ≤ cap) (mode : Move)
    (k : Key q) (ok : Valid q k) :
    (project before.store sets (copies q k) 0 w mode).payload q ≤ budget := by
  exact (checked_step ready valid read fits).clone _
    (realizes ready.store water sets (copies q k) (by simp [copies,ok]) 0 mode)

theorem fresh_fit (ready : Ready profile cap before)
    (valid : Valid q source) (read : outgoing q source = some sets)
    (fits : SearchStorage.peak policy q cap ≤ budget) (water : w ≤ cap)
    (k : Key q) (ok : Valid q k) (fresh : k ∉ before.store.visited) :
    ∃ staged, visitedInsert (forCap cap) before.store k = some (true,staged) ∧
      staged.nodes = before.store.nodes ∧ staged.queue = before.store.queue ∧
      staged.visited = before.store.visited ++ [k] ∧
      (owners staged (held q k)).length = (owners before.store (copies q k)).length ∧
      (project staged sets (held q k) 0 w .table).payload q ≤ budget := by
  obtain ⟨staged,run,wf,nodes,fifo,keys,le⟩ := (checked_step ready valid read fits).insert k ok fresh
  refine ⟨staged,run,nodes,fifo,keys,?_,le _ (realizes wf water sets (held q k)
    (by simp [held,ok]) 0 .table)⟩
  simp [count,nodes,keys,held,copies,Nat.add_assoc]

/-- At a nonempty store, insertion moves the second copy into the table.
The charged owner bytes stay constant even if a bucket resize differs. -/
theorem column_push (c : Bool) (ks : List (Key q)) (nonempty : ks ≠ []) (k : Key q) :
    column c q (ks ++ [k]) = column c q ks ++ [keyBytes (!c) q k] := by
  cases ks with
  | nil => contradiction
  | cons => simp [column]

theorem insert_preserves {t : Store q} {k : Key q} (nonempty : s.visited ≠ [])
    (nodes : t.nodes = s.nodes) (keys : t.visited = s.visited ++ [k]) :
    (owners t (held q k)).sum = (owners s (copies q k)).sum := by
  simp only [owners,allocatedKeys,nodes,keys,column_push false _ nonempty,held,copies,
    List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Bool.not_false]
  omega

/-- What an arbitrary completed or interrupted prefix has to pay. -/
def Paid (cap : Nat) (sets : Sets) (budget : Nat) : RustSearchExpand.Result q → Prop
  | .complete st | .timeout st _ =>
      ∀ w, st.store.queue.length ≤ w → w ≤ cap → ∀ mode,
      (project st.store sets [] (stepWorkspace policy q) w mode).payload q ≤ budget ∧
      ∀ k, Valid q k → (project st.store sets (copies q k) 0 w mode).payload q ≤ budget
  | .limit st _ =>
      st.store.nodes.length = cap ∧ st.store.visited.length = cap + 1 ∧
      ∃ k, k ∈ st.store.visited ∧ k ∉ allocatedKeys st.store ∧
        (owners st.store (held q k)).length = 2*cap+2 ∧
        ∀ w, st.store.queue.length ≤ w → w ≤ cap →
          (project st.store sets (held q k) 0 w .table).payload q ≤ budget

theorem prefix_paid {parent deadline : Nat} {node : Node q}
    {clock : RustSearchExpand.ObservationSupply} {letters : List Scalar}
    {result : RustSearchExpand.Result q}
    (ready : Ready profile cap before) (fetch : nodeAt before.store parent = some node)
    (read : outgoing q node.key = some sets)
    (fits : SearchStorage.peak policy q cap ≤ budget)
    (pref : letters <+: representatives sets)
    (run : RustSearchExpand.run profile cap parent deadline clock letters before = some result) :
    Paid cap sets budget result := by
  have covered := (SearchStorage.scan_bound policy ready fetch read fits deadline clock).every
    letters pref result run
  obtain ⟨r,exec,account⟩ := RustSearchExpand.expand_prefix_invariant profile cap parent deadline
    _ clock letters before node ready fetch (Nat.le_refl _)
  cases Option.some.inj (exec.symm.trans run)
  cases result with
  | complete st | timeout st rest =>
    have wf := covered.normal
    intro w _ water mode
    have b := specialize covered
    exact ⟨b.step _ (realizes wf water sets [] (by simp) _ mode),
      fun k h => b.clone _ (realizes wf water sets (copies q k) (by simp [copies,h]) 0 mode)⟩
  | limit st rest =>
    obtain ⟨⟨k,wf⟩,_⟩ := account
    obtain ⟨full,eq,_,cost⟩ := covered
    have seen := (wf.synchronized k).mpr (.inr rfl)
    refine ⟨full,eq,k,seen,wf.pendingNew k rfl,?_,?_⟩
    · simp only [count,full,eq,held,List.length_cons,List.length_nil]; omega
    · intro w _ water
      have lives := realizes wf water sets (held q k)
        (by simp [held,wf.admitted k seen]) 0 .table
      exact lives.demand.trans (cost _ lives.buffers.allowed)

end RegexRel.SourceRelation.Checked.ReserveTrace
