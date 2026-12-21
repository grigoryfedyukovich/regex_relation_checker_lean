module

public import RegexRel.SourceRelation.Checked.PhaseBudget

/-! Per-phase allocation charges for the concrete prepared worker.
The retained front end is billed once at its own block boundaries. At a
found report the queue and tables are still live during reconstruction,
then the validator starts after the store has been released. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.WalkBudget

open RustSearchMachine RustSearchStorage
open RustSearchInit (State)
open RustSearchExpand (Ready outgoing representatives PrefixTrace ObservationSupply)
open RustSearchDriver (DriverTrace Report HeadVisit)
open RustSearchWitness (encode)
open RegexScalarCodec (QueryInput)
open RegexAbsenceCertificate (Prepared)
open OutputStorage (Fees charged)
open NativeStorage (policy)
open PhaseBudget (live live_facts scanCount inherited workspaceCells keyCells kept)
open SearchStorage (Sets peak active)
open ReserveTrace (Move owners copies held project)
open Resource.LiveStorage (stepWorkspace Growth validation reconstruction subsetPayload keyCeiling)

set_option maxHeartbeats 1900000
set_option maxRecDepth 8192

variable {q : QueryInput} {g : Query} {f : Fees} {cap i deadline : Nat}
    {p : Profile g} {s t : State g} {clock : ObservationSupply} {r : Report g}
    {sets : Sets} {node : Node g} {word : List Scalar}

def bill (f : Fees) (xs : List Nat) := ((live xs).map (charged f)).sum

theorem bill_append (f : Fees) (a b : List Nat) : bill f (a ++ b) = bill f a + bill f b := by
  simp only [bill,live,List.filter_append,List.map_append,List.sum_append]

theorem bill_bound {xs : List Nat} {bytes count : Nat} (align : 0 < f.alignment)
    (size : xs.sum ≤ bytes) (n : xs.length ≤ count) : bill f xs ≤ inherited f bytes count := by
  obtain ⟨pos,eq,h⟩ := live_facts xs
  exact PhaseBudget.partition align pos (eq.le.trans size) (h.trans n)

def retained (f : Fees) (q : QueryInput) (g : Query) := bill f (kept q g)

def reserve (f : Fees) (q : QueryInput) (g : Query) (cap : Nat) :=
  retained f q g + inherited f (peak policy g cap) (scanCount cap)

/-- The state and transition labels retained after building are read from
the actual graph, so they do not need a worst-case allowance per edge. -/
theorem retained_exact (q : QueryInput) (b : Prepared) :
    (live (kept q b.query)).sum = FrontendStorage.resident q b := by
  rw [(live_facts _).2.1,PhaseBudget.kept_total]

theorem paid {xs : List Nat} (align : 0 < f.alignment)
    (size : xs.sum ≤ peak policy g cap) (n : xs.length ≤ scanCount cap) :
    bill f (kept q g ++ xs) ≤ reserve f q g cap := by
  rw [bill_append]
  exact Nat.add_le_add_left (bill_bound align size n) _

/-- Two slots for the old and new images of a moving vector. -/
def resizing (stride entries : Nat) :=
  let b := policy.vector.frozen stride entries
  [b,b]

theorem resizing_sum (stride entries : Nat) :
    (resizing stride entries).sum = policy.vector.resizing stride entries := by
  simp [resizing,Growth.resizing,Nat.two_mul]

def subsets : Query → List Nat
  | .single a => resizing policy.layout.usize a.states.length
  | .product _ a b => resizing policy.layout.usize a.states.length ++
      resizing policy.layout.usize b.states.length

theorem subsets_layout (g : Query) :
    (subsets g).sum = keyCeiling policy g ∧ (subsets g).length ≤ 4 := by
  cases g <;> simp [subsets,keyCeiling,subsetPayload,resizing,Growth.resizing,Nat.two_mul,Nat.add_assoc]

def checking (g : Query) (bytes : Nat) :=
  resizing 1 bytes ++ resizing 1 11 ++ resizing 1 11 ++ subsets g ++ workspaceCells g

theorem checking_layout (g : Query) (bytes : Nat) :
    (checking g bytes).sum = validation policy g bytes ∧ (checking g bytes).length ≤ 26 := by
  obtain ⟨sz,num⟩ := subsets_layout g
  obtain ⟨slots,scratch⟩ := PhaseBudget.workspace_exact g
  simp only [checking,List.sum_append,List.length_append,resizing_sum,sz,scratch,slots,validation]
  constructor
  · omega
  · change 2 + 2 + 2 + _ + _ ≤ _
    omega

def building (letters bytes : Nat) := resizing policy.layout.scalar letters ++
  resizing 1 bytes ++ resizing 1 11

theorem building_layout (letters bytes : Nat) :
    (building letters bytes).sum = reconstruction policy letters bytes ∧
      (building letters bytes).length = 6 := by
  simp only [building,List.sum_append,resizing_sum,reconstruction]
  exact ⟨trivial,rfl⟩

def storeCells {g : Query} (st : Store g) (water : Nat) :=
  let a := ReserveTrace.rows st.nodes.length st.visited.length water .idle
  let d := NativeStorage.binary g
  [(NativeTarget.node d).bytes * a.nodes, NativeTarget.tableBytes d a.keys 15,
    NativeTarget.word.bytes * a.fifo] ++ keyCells st []

theorem store_layout (ready : Ready p cap s) {w : Nat} (water : w ≤ cap) :
    (storeCells s.store w).sum ≤ active policy g cap ∧
      (storeCells s.store w).length ≤ 3 + 4*cap := by
  have room := ReserveTrace.reachable ready.store.nodesFit ready.store.keysFit water .idle
  have rows := room.tables (NativeStorage.binary g) (Nat.le_refl _) (Nat.le_refl _)
  have keys := NativeStorage.key_sum (ReserveTrace.arrays ready.store [] (by simp))
  obtain ⟨sz,count⟩ := PhaseBudget.split_keys (PhaseBudget.owners_split s.store [])
  have bound : (owners s.store []).length ≤ cap + cap := by
    rw [ReserveTrace.count,ready.counts,List.length_nil,Nat.add_zero]
    exact Nat.add_le_add ready.store.nodesFit ready.store.nodesFit
  have key := keys.trans (Nat.mul_le_mul_right _ bound)
  unfold storeCells
  simp only [List.sum_append,List.sum_cons,List.sum_nil,sz,List.length_append,
    List.length_cons,List.length_nil, Nat.add_zero]
  constructor
  · apply Nat.add_le_add _ key
    unfold NativeStorage.allocated at rows
    simp only [forCap] at rows
    omega
  · omega

theorem head (align : 0 < f.alignment) (ready : Ready p cap s) {w : Nat} (water : w ≤ cap) :
    bill f (kept q g ++ storeCells s.store w) ≤ reserve f q g cap := by
  obtain ⟨sz,num⟩ := store_layout ready water
  exact paid align (sz.trans ((Nat.le_add_right _ _).trans
    (SearchStorage.scan_space policy g cap))) (by unfold scanCount; omega)

/-- Bound the live suffix at any predecessor frame, even for a malformed
walk that failed to produce an output at a different starting index. -/
theorem suffix_frame {st : Store g} {fuel : Nat} {acc : List Scalar}
    (ok : RustSearchWitness.walk st fuel i acc = some word) : acc <:+ word := by
  induction fuel generalizing i acc with
  | zero => contradiction
  | succ fuel ih =>
    rw [RustSearchWitness.walk] at ok
    obtain ⟨n,_,h⟩ := Option.bind_eq_some_iff.mp ok
    cases inc : n.incoming with
    | none =>
      simp only [inc] at h
      split at h
      · cases h; exact List.suffix_refl _
      · contradiction
    | some pair =>
      obtain ⟨parent,a⟩ := pair
      simp only [inc] at h
      split at h
      · exact (List.suffix_cons _ _).trans (ih h)
      · contradiction

def WitnessPaid (f : Fees) (q : QueryInput) {g : Query} (cap : Nat) (st : Store g)
    (word : List Scalar) : Prop :=
  (∀ w, w ≤ cap → ∀ acc : List Scalar, acc <:+ word → ∀ bytes, bytes ≤ (encode word).utf8ByteSize →
    bill f (kept q g ++ (storeCells st w ++ building acc.length bytes)) ≤ reserve f q g cap) ∧
  bill f (kept q g ++ checking g (encode word).utf8ByteSize) ≤ reserve f q g cap

theorem witness (align : 0 < f.alignment) (ready : Ready p cap s) (len : word.length < cap) :
    WitnessPaid f q cap s.store word := by
  have bound := SearchStorage.witness_bound policy p len (Nat.le_refl _)
  constructor
  · intro w water acc suffix bytes fit
    obtain ⟨sz,num⟩ := store_layout ready water
    obtain ⟨sum,cnt⟩ := building_layout acc.length bytes
    apply paid align
    · rw [List.sum_append,sum]
      exact (Nat.add_le_add sz (SearchStorage.reconstruction_mono policy suffix.length_le fit)).trans
        bound.reconstructing
    · rw [List.length_append,cnt,scanCount]
      omega
  · obtain ⟨sz,num⟩ := checking_layout g (encode word).utf8ByteSize
    exact paid align (sz.le.trans bound.validating) (by unfold scanCount; omega)

theorem seed (align : 0 < f.alignment) (ready : Ready p cap s) :
    bill f (kept q g ++ (storeCells s.store cap ++ workspaceCells g)) ≤ reserve f q g cap := by
  obtain ⟨a,b⟩ := store_layout ready (Nat.le_refl _)
  obtain ⟨n,k⟩ := PhaseBudget.workspace_exact g
  apply paid align
  · rw [List.sum_append,k]
    exact (Nat.add_le_add a ((le_max_left _ _).trans (Nat.le_add_left _ _))).trans
      (SearchStorage.scan_space policy g cap)
  · rw [List.length_append,n,scanCount]
    omega

open PhaseBudget (expansionCells normal_count workspace_exact ChargedPrefix)

theorem expansion {letters : List Scalar} {out : RustSearchExpand.Result g}
    (align : 0 < f.alignment) (ready : Ready p cap s) (fetch : nodeAt s.store i = some node)
    (read : outgoing g node.key = some sets) (pref : letters <+: representatives sets)
    (run : RustSearchExpand.run p cap i deadline clock letters s = some out) :
    ChargedPrefix q g f sets cap (reserve f q g cap) out := by
  have charge (st : Store g) (tmp : ReserveTrace.Local g) (scratch : List Nat)
      (w : Nat) (mode : Move) (count : (owners st tmp).length ≤ 2*cap+2)
      (few : scratch.length ≤ 16)
      (payload : (project st sets tmp scratch.sum w mode).payload g ≤ peak policy g cap) :
      ((expansionCells q st sets tmp scratch w mode).map (charged f)).sum ≤ reserve f q g cap := by
    obtain ⟨sz,num⟩ := PhaseBudget.scan_cells (q := g)
      (c := project st sets tmp scratch.sum w mode) (PhaseBudget.owners_split st tmp)
      count (Nat.le_refl scratch.sum) few
    exact paid align (sz.trans payload) num
  have bounded := ReserveTrace.prefix_paid ready fetch read (Nat.le_refl _) pref run
  obtain ⟨result,exec,account⟩ := RustSearchExpand.expand_prefix_invariant p cap i deadline
    _ clock letters s node ready fetch (Nat.le_refl _)
  cases Option.some.inj (exec.symm.trans run)
  cases out with
  | complete st | timeout st rest =>
    have final : Ready p cap st := account.1
    intro w valid water mode
    obtain ⟨step,clone⟩ := bounded w valid water mode
    constructor
    · apply charge _ _ _ _ _ (normal_count final [] (Nat.zero_le _)) (workspace_exact _).1.le
      rw [(workspace_exact _).2]
      exact step
    · intro k hk
      exact charge _ _ _ _ _ (normal_count final (copies _ k) (by simp [copies])) (by decide)
        (clone k hk)
  | limit st rest =>
    obtain ⟨full,total,k,inside,absent,count,h⟩ := bounded
    exact ⟨full,total,k,inside,absent,fun w valid water =>
      charge _ _ _ _ _ count.le (by decide) (h w valid water)⟩

theorem trace_run {letters : List Scalar} {out : RustSearchExpand.Result g}
    (walk : PrefixTrace p cap i deadline clock s letters out) :
    RustSearchExpand.run p cap i deadline clock letters s = some out := by
  induction walk with
  | done => rfl
  | timeout _ _ _ expired => simp only [RustSearchExpand.run,expired,ite_true]
  | limit allowed h => simp only [RustSearchExpand.run,ite_eq_right allowed,h,Bind.bind,Option.bind_some]
  | duplicate allowed h _ ih | enqueue allowed h _ ih =>
    simp only [RustSearchExpand.run,ite_eq_right allowed,h,Bind.bind,Option.bind_some,ih]

/-- Concrete last scan, including the original position and the pending
frontier. The supplied word is the worker's own reconstruction. -/
def Finish (f : Fees) (q : QueryInput) {g : Query} (p : Profile g) (cap deadline : Nat)
    (clock : ObservationSupply) (r : Report g) : Prop :=
  let paid := fun (i : Nat) (out : RustSearchExpand.Result g) =>
    ∃ (start : State g), ∃ node labels, Ready p cap start ∧
      nodeAt start.store i = some node ∧ outgoing g node.key = some labels ∧
      RustSearchExpand.run p cap i deadline clock (representatives labels) start = some out ∧
      ChargedPrefix q g f labels cap (reserve f q g cap) out
  match r.reason with
  | .found w => (∃ id, RustSearchWitness.reconstruct r.after.store id = some w) ∧
      WitnessPaid f q cap r.after.store w
  | .timeoutExpansion i rest => paid i (.timeout r.after rest)
  | .stateLimit i rest => paid i (.limit r.after rest)
  | .timeoutHead _ | .exhausted =>
      bill f (kept q g ++ storeCells r.after.store cap) ≤ reserve f q g cap

theorem finish (align : 0 < f.alignment) (walk : DriverTrace p cap deadline clock s i r) :
    Finish f q p cap deadline clock r := by
  induction walk with
  | exhausted _ _ ready _ _ => exact head align ready (Nat.le_refl _)
  | headTimeout visit _ => exact head align visit.ready (Nat.le_refl _)
  | @found before after index w current visit got path _ =>
    have depth := (RustSearchWitness.reconstruct_length after.store visit.ready.parents index
      (List.getElem?_eq_some_iff.mp got).1 w path).1
    exact ⟨⟨index,path⟩,witness align visit.ready
      (depth.trans_lt (visit.present.trans_le visit.beforeReady.store.nodesFit))⟩
  | stateLimit visit got read scan | expansionTimeout visit got read scan =>
    exact ⟨_,_,_,visit.ready,got,read,trace_run scan,expansion align visit.ready got read
      (List.prefix_refl _) (trace_run scan)⟩
  | advance _ _ _ _ _ _ ih => exact ih

theorem initial_ready (walk : DriverTrace p cap deadline clock s i r) : Ready p cap s := by
  cases walk with
  | exhausted _ _ ready _ _ => exact ready
  | headTimeout v _ | found v _ _ _ | stateLimit v _ _ _ | expansionTimeout v _ _ _
  | advance v _ _ _ _ _ => exact v.beforeReady

structure Covered (f : Fees) (q : QueryInput) (b : Prepared) (cap deadline : Nat)
    (clock : ObservationSupply) (r : Report b.query) : Prop where
  seed : ∃ start, DriverTrace b.profile cap deadline clock start 0 r ∧
    bill f (kept q b.query ++ (storeCells start.store cap ++ workspaceCells b.query)) ≤
      reserve f q b.query cap
  heads : ∀ (s : State b.query), Ready b.profile cap s →
    ∀ w, w ≤ cap → bill f (kept q b.query ++ storeCells s.store w) ≤ reserve f q b.query cap
  scans : ∀ (s : State b.query) i node sets, Ready b.profile cap s →
    nodeAt s.store i = some node → outgoing b.query node.key = some sets →
    ∀ letters, letters <+: representatives sets → ∀ result,
      RustSearchExpand.run b.profile cap i deadline clock letters s = some result →
      ChargedPrefix q b.query f sets cap (reserve f q b.query cap) result
  terminal : Finish f q b.profile cap deadline clock r

theorem covered {b : Prepared} {report : Report b.query} {available : Nat}
    (align : 0 < f.alignment) (cert : SearchStorage.Certificate policy b cap deadline available clock report) :
    Covered f q b cap deadline clock report := by
  obtain ⟨initial,_,_,_,walk⟩ := cert.trace
  exact ⟨⟨initial,walk,seed align (initial_ready walk)⟩,fun _ ready _ h => head align ready h,
    fun _ _ _ _ ready got read _ pref _ run => expansion align ready got read pref run,
    finish align walk⟩

/-- A block and its rounded payload fit the signed allocation width
whenever the billed live cut fits the accepted phase cap. -/
theorem signed {xs : List Nat} {heap : Nat} (align : 0 < f.alignment)
    (fit : bill f xs ≤ heap) (width : heap < 2^63) :
    ∀ n ∈ live xs, n ≤ charged f n ∧ charged f n < 2^63 :=
  PhaseBudget.block_width align fit width

end RegexRel.SourceRelation.Checked.WalkBudget
