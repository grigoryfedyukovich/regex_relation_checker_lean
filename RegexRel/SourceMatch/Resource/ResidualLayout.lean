module

public import RegexRel.SourceMatch.Resource.ResidualWorkspace

/-! Byte regions for the modeled residual collection layout on the pinned
target. Table capacity follows the existing bucket history. A table's
values precede its aligned control group. The modeled entry sizes and
bucket counts make rounding unnecessary at those sites. Allocation success,
the library implementation and growth, and native frame overhead remain
external. A collected Reg vector and the sort's selected vacant buffer have
separate address-space checks. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.ResidualLayout

open MatchRelD1MirResidualLayouts (regStride regStrideAlign usizeStride tailedStride)
open SourceRelation.Checked.NativeTarget (Buckets bucketLimit)
open ResidualLifetime (Site)
open MatchRelD1MirInit (Worker)
open RustResidualAlgebra (Reg)
open RustAntimirovSearch (NormalForm Plan)
open ResidentScratch (Budget)
open ResidualCheck (Rates Allowance Iterations)
open MatchRelG3RawNfa (NativeConfig)
open RustParserRecursive (Parsed)
open RegexConfig (Selection)

def controlOffset (stride buckets : Nat) := ((stride*buckets+15)/16)*16

def tableBytes (stride buckets : Nat) :=
  if buckets = 0 then 0 else controlOffset stride buckets + buckets + 16

/-- At the first allocation there are four buckets, and every later
capacity doubles. This property also holds on a duplicate insert
attempt, which can change capacity without changing the logical set. -/
theorem buckets_multiple {water n : Nat} (h : Buckets water n) : n % 4 = 0 := by
  induction h with
  | empty => rfl
  | full _ _ ih =>
    unfold SourceRelation.Checked.NativeTarget.insert
    split <;> omega

theorem control_aligned {stride n : Nat} (strideFit : stride % 8 = 0) (count : n % 4 = 0) :
    stride*n % 16 = 0 := by
  have e : stride = 8*(stride/8) := by omega
  have f : n = 4*(n/4) := by omega
  have mul : stride*n = 32*((stride/8)*(n/4)) := by
    calc
      stride*n = (8*(stride/8))*(4*(n/4)) := congrArg₂ Nat.mul e f
      _ = (8*4)*((stride/8)*(n/4)) := by ac_rfl
      _ = _ := rfl
  simp [mul,Nat.mul_mod]

theorem offset_exact {stride n : Nat} (strideFit : stride % 8 = 0) (count : n % 4 = 0) :
    controlOffset stride n = stride*n := by
  unfold controlOffset
  have := control_aligned strideFit count
  omega

theorem table_exact {stride n : Nat} (strideFit : stride % 8 = 0) (count : n % 4 = 0)
    (positive : n ≠ 0) :
    tableBytes stride n = (stride+1)*n+16 := by
  rw [tableBytes,ite_eq_right positive,offset_exact strideFit count,Nat.add_mul,Nat.one_mul]

theorem table_saves_padding {stride water n : Nat} (strideFit : stride % 8 = 0)
    (history : Buckets water n) (positive : n ≠ 0) :
    tableBytes stride n + 15 = ResidualLifetime.tableBytes stride n := by
  rw [table_exact strideFit (buckets_multiple history) positive,
    ResidualLifetime.tableBytes,ite_eq_right positive]

theorem table_le_prior {stride water n : Nat} (strideFit : stride % 8 = 0)
    (history : Buckets water n) :
    tableBytes stride n ≤ ResidualLifetime.tableBytes stride n := by
  by_cases none : n = 0
  · simp [none,tableBytes,ResidualLifetime.tableBytes]
  · rw [← table_saves_padding strideFit history none]
    exact Nat.le_add_right ..

/-- The physical data index is reversed relative to the control index.
The final control group may be read from the start of the trailing
control region, even when there are fewer than sixteen data slots. -/
def dataOffset (stride buckets i : Nat) := stride*(buckets - (i+1))

structure TableRegion (stride buckets : Nat) : Prop where
  control : controlOffset stride buckets = stride*buckets
  aligned : controlOffset stride buckets % 16 = 0
  value : ∀ i < buckets, dataOffset stride buckets i % 8 = 0 ∧
    dataOffset stride buckets i + stride ≤ controlOffset stride buckets
  disjoint : ∀ i j, i < j → j < buckets →
    dataOffset stride buckets j + stride ≤ dataOffset stride buckets i
  group : ∀ i ≤ buckets, 0 < buckets →
    controlOffset stride buckets + i + 16 ≤ tableBytes stride buckets

theorem table_region {stride n : Nat} (strideFit : stride % 8 = 0) (count : n % 4 = 0) :
    TableRegion stride n := by
  have ctrl := offset_exact strideFit count
  refine ⟨ctrl,?_,?_,?_,?_⟩
  · rw [ctrl]
    exact control_aligned strideFit count
  · intro i h
    have reach : n-(i+1)+1 ≤ n := by omega
    constructor
    · simp [dataOffset,Nat.mul_mod,strideFit]
    · rw [dataOffset,ctrl,← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ reach
  · intro i j order bound
    rw [dataOffset,dataOffset,← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  · intro i h live
    rw [tableBytes,ite_eq_right (Nat.ne_of_gt live)]
    omega

def siteBytes (s : Site) (w : Worker) (slots : Nat) :=
  match s with
  | .state => s.stride w * slots
  | _ => tableBytes (s.stride w) slots

theorem site_stride (s : Site) (w : Worker) : 0 < s.stride w ∧ s.stride w % 8 = 0 := by
  cases s <;> cases w <;> decide

private theorem state_slots_step (rows : Nat) :
    ResidualLifetime.stateSlots rows ≤ ResidualLifetime.stateSlots (rows+1) := by
  cases rows with
  | zero => decide
  | succ n =>
    change ResidualLifetime.stateSlots (n+1) ≤ SourceRelation.Checked.NativeTarget.grow
      (ResidualLifetime.stateSlots (n+1)) (n+2) 4
    have prior := (ResidualLifetime.state_history (n+1)).lift (Nat.le_succ _)
    exact (SourceRelation.Checked.NativeTarget.grow_bounds prior.fits (Nat.le_refl (n+2))
      (show 4 ≤ 8 by decide)).1

private theorem bucket_slots_step (rows : Nat) :
    ResidualLifetime.bucketSlots rows ≤ ResidualLifetime.bucketSlots (rows+1) := by
  unfold ResidualLifetime.bucketSlots
  change (SourceRelation.Checked.NativeTarget.after rows).buckets ≤
    (SourceRelation.Checked.NativeTarget.Sample.step (SourceRelation.Checked.NativeTarget.after rows)).buckets
  unfold SourceRelation.Checked.NativeTarget.Sample.step SourceRelation.Checked.NativeTarget.insert
  dsimp only
  split
  · split <;> omega
  · exact le_rfl

theorem slots_mono (s : Site) {n m : Nat} (within : n ≤ m) : s.slots n ≤ s.slots m := by
  have adjacent (k : Nat) : s.slots k ≤ s.slots (k+1) := by
    cases s with
    | state => exact state_slots_step k
    | id | transition | memo => exact bucket_slots_step k
  induction within with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (adjacent _)

theorem table_mono (stride : Nat) {n m : Nat} (h : n ≤ m) : tableBytes stride n ≤ tableBytes stride m := by
  unfold tableBytes
  by_cases empty : n = 0
  · rw [ite_eq_left empty]
    exact Nat.zero_le _
  · rw [ite_eq_right empty,ite_eq_right (by omega : m ≠ 0)]
    unfold controlOffset
    have grown := Nat.mul_le_mul_left stride h
    have rounded := Nat.mul_le_mul_right 16 (Nat.div_le_div_right
      (Nat.add_le_add_right grown 15) (c := 16))
    exact Nat.add_le_add_right (Nat.add_le_add rounded h) _

theorem site_mono (s : Site) (w : Worker) {n m : Nat} (h : n ≤ m) :
    siteBytes s w n ≤ siteBytes s w m := by
  cases s with
  | state => exact Nat.mul_le_mul_left _ h
  | id | transition | memo => exact table_mono _ h

def allocated (s : Site) (w : Worker) (t : Residual.Tables K J V) :=
  siteBytes s w (s.slots (s.rows t))

def resident (w : Worker) (t : Residual.Tables K J V) :=
  ResidualLifetime.total (fun s => allocated s w t)

def prior (s : Site) (w : Worker) (a b : Residual.Tables K J V) :=
  if s.slots (s.rows a) = s.slots (s.rows b) then 0 else allocated s w a

def relocation (w : Worker) (a b : Residual.Tables K J V) :=
  resident w b + ResidualLifetime.total (fun s => prior s w a b)

def reserve (s : Site) (w : Worker) (rows : Nat) := siteBytes s w (s.slots rows)

def extra (w : Worker) (r : Rows) :=
  max (max (reserve .state w (Site.state.water r - 1)) (reserve .id w (Site.id.water r - 1)))
    (max (reserve .transition w (Site.transition.water r - 1))
      (reserve .memo w (Site.memo.water r - 1)))

def ceiling (w : Worker) (r : Rows) :=
  ResidualLifetime.total (fun s => reserve s w (s.water r)) + extra w r

theorem resident_bound (w : Worker) {r : Rows} {t : Residual.Tables K J V} (h : r.Covers t) :
    resident w t ≤ ResidualLifetime.total (fun s => reserve s w (s.water r)) :=
  ResidualLifetime.total_mono (fun s => site_mono s w (slots_mono s (s.rows_bound h)))

theorem extra_bound (s : Site) (w : Worker) (r : Rows) :
    reserve s w (s.water r - 1) ≤ extra w r := by
  unfold extra
  cases s
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem relocation_bound {K J V : Type} [DecidableEq J]
    {inner : Residual.Key K} {outer : Residual.Key MatchRelD1MirInit.EdgeKey} {hash : J → UInt64}
    {cap : Nat} {a b : Residual.Tables K J V} (w : Worker) {r : Rows}
    (write : Residual.Write inner outer hash cap a b) (new : r.Covers b) :
    relocation w a b ≤ ceiling w r := by
  obtain ⟨site,added,unchanged⟩ := ResidualLifetime.write_site write
  have one : (fun s => prior s w a b) = fun s => if s = site then prior s w a b else 0 := by
    funext s
    split
    · next h => subst s; rfl
    · next h => simp [prior,unchanged s h]
  have single : ResidualLifetime.total (fun s => prior s w a b) = prior site w a b := by
    rw [one]
    cases site <;> simp [ResidualLifetime.total]
  unfold relocation ceiling
  rw [single]
  apply Nat.add_le_add (resident_bound w new)
  unfold prior
  split
  · exact Nat.zero_le _
  · have rows := site.rows_bound new
    have before : site.rows a ≤ site.water r - 1 := by omega
    exact (site_mono _ _ (slots_mono site before)).trans (extra_bound site w r)

theorem reserve_le_previous (s : Site) (w : Worker) {rows bound : Nat} (h : rows ≤ bound) :
    reserve s w rows ≤ s.allowance w (match s with
      | .state | .id => ⟨bound,0,0⟩
      | .transition => ⟨0,bound,0⟩
      | .memo => ⟨0,0,bound⟩) := by
  have within := s.slots_bound h
  cases s with
  | state => exact Nat.mul_le_mul_left _ within
  | id | transition | memo =>
    exact (table_le_prior (site_stride _ w).2 (ResidualLifetime.bucket_history rows)).trans
      (ResidualLifetime.table_bytes_mono _ within)

private theorem reserve_old (s : Site) (w : Worker) (r : Rows) {n : Nat} (h : n ≤ s.water r) :
    reserve s w n ≤ s.allowance w r := by
  have bound := reserve_le_previous s w h
  cases s <;> exact bound

theorem ceiling_le_prior (w : Worker) (r : Rows) : ceiling w r ≤ ResidualLifetime.ceiling w r := by
  have kept := ResidualLifetime.total_mono (fun s => reserve_old s w r le_rfl)
  have spare (s : Site) : reserve s w (s.water r - 1) ≤ s.allowance w r :=
    reserve_old s w r (Nat.sub_le ..)
  exact Nat.add_le_add kept (max_le_max (max_le_max (spare _) (spare _)) (max_le_max (spare _) (spare _)))


/-- Each occupied worker allocation has the signed width certified by
the common live-block budget. For a table site, the same witness gives
the disjoint data/control regions, including the trailing group. -/
def WorkerRegions (w : Worker) (t : Residual.Tables K J V) : Prop :=
  ∀ s : Site,
    allocated s w t < 2^63 ∧
    (s ≠ .state → TableRegion (s.stride w) (s.slots (s.rows t)))

theorem worker_regions (w : Worker) {t : Residual.Tables K J V} {r : Rows}
    (rows : r.Covers t) (signed : ceiling w r < 2^63) : WorkerRegions w t := by
  intro s
  have live : allocated s w t ≤ resident w t := by
    unfold resident ResidualLifetime.total
    dsimp only
    cases s <;> omega
  have addressable := live.trans_lt ((resident_bound w rows).trans_lt
    ((Nat.le_add_right ..).trans_lt signed))
  refine ⟨addressable,?_⟩
  intro table
  have align := (site_stride s w).2
  cases s with
  | state => contradiction
  | id | transition | memo =>
    exact table_region align (buckets_multiple (ResidualLifetime.bucket_history _))

/-- The worker's state vector and its three map buffers can be checked
at an actual write. The pre-write arrays also have their own signed
regions, even when the old and new layouts differ. -/
theorem write_regions {K J V : Type} [DecidableEq J]
    {inner : Residual.Key K} {outer : Residual.Key MatchRelD1MirInit.EdgeKey} {hash : J → UInt64}
    {cap : Nat} {a b : Residual.Tables K J V} (w : Worker) {r : Rows}
    (write : Residual.Write inner outer hash cap a b) (new : r.Covers b) (signed : ceiling w r < 2^63) :
    WorkerRegions w a ∧ WorkerRegions w b ∧ relocation w a b < 2^63 :=
  ⟨worker_regions w (new.before (.add .nil write)) signed,worker_regions w new signed,
    (relocation_bound w write new).trans_lt signed⟩

open ResidualLifetime.DagVisitor (Buffers Walk Valid)
open MatchRelD3MirDag (State)
open SourceRelation.Checked.NativeTarget (usable)

def visitorResident (b : Buffers) :=
  tableBytes usizeStride b.epsilon + tableBytes tailedStride b.tailed +
    tableBytes regStride b.survivors

def visitorRetired (stride old next : Nat) :=
  if old = next then 0 else tableBytes stride old

/-- Reprice the same DAG walk, retaining both allocations only for the
one set whose insert attempts to reserve. Branches preserve their
maximum rather than adding unrelated lifetimes. -/
inductive VisitorLayout : State → Buffers → State → Buffers → Nat → Nat → Prop where
  | nil (s b) : VisitorLayout s b s b 0 (visitorResident b)
  | epsilon (s b) (key : MatchRelD3MirDag.Address) :
      VisitorLayout s b {s with epsilon := insert key s.epsilon} (b.epsilonReserve s) 1
        (visitorResident (b.epsilonReserve s) + visitorRetired usizeStride b.epsilon (b.epsilonReserve s).epsilon)
  | tailed (s b) (key : MatchRelD3MirDag.Address × Reg) :
      VisitorLayout s b {s with tailed := insert key s.tailed} (b.tailedReserve s) 1
        (visitorResident (b.tailedReserve s) + visitorRetired tailedStride b.tailed (b.tailedReserve s).tailed)
  | survivor (s b) (key : Reg) :
      VisitorLayout s b {s with seen := insert key s.seen} (b.survivorReserve s) 1
        (visitorResident (b.survivorReserve s) + visitorRetired regStride b.survivors (b.survivorReserve s).survivors)
  | thenDo {s t u old mid new n k p q} (first : VisitorLayout s old t mid n p)
      (later : VisitorLayout t mid u new k q) : VisitorLayout s old u new (n+k) (max p q)

private theorem visitor_resident_le {n : Nat} {b : Buffers} (h : Valid n b) :
    visitorResident b ≤ ResidualLifetime.DagVisitor.allocated b :=
  Nat.add_le_add (Nat.add_le_add (table_le_prior (by decide) h.1)
    (table_le_prior (by decide) h.2.1)) (table_le_prior (by decide) h.2.2)

private theorem visitor_retired_le {stride old new n : Nat}
    (aligned : stride % 8 = 0) (h : Buckets n old) :
    visitorRetired stride old new ≤ ResidualLifetime.DagVisitor.retired stride old new := by
  unfold visitorRetired ResidualLifetime.DagVisitor.retired
  split
  · exact le_rfl
  · exact table_le_prior aligned h

theorem visitor_replay {s t : State} {before after : Buffers} {n p w : Nat}
    (walk : Walk s before t after n p) (valid : Valid w before) (steps : RouteStorage.count s+n ≤ w) :
    ∃ new, VisitorLayout s before t after n new ∧ new ≤ p ∧
      Valid w after ∧ RouteStorage.count t ≤ RouteStorage.count s+n := by
  induction walk with
  | nil => exact ⟨_,.nil _ _,visitor_resident_le valid,valid,le_rfl⟩
  | epsilon s b key =>
    have room : s.epsilon.card+1 ≤ w := by unfold RouteStorage.count at steps; omega
    have after : Valid w (b.epsilonReserve s) :=
      ⟨ResidualLifetime.DagVisitor.buckets_after_attempt valid.1 room,valid.2⟩
    have rows := Finset.card_insert_le key s.epsilon
    exact ⟨_,.epsilon s b key,Nat.add_le_add (visitor_resident_le after)
      (visitor_retired_le (by decide) valid.1),after,by simp only [RouteStorage.count]; omega⟩
  | tailed s b key =>
    have room : s.tailed.card+1 ≤ w := by unfold RouteStorage.count at steps; omega
    have after : Valid w (b.tailedReserve s) :=
      ⟨valid.1,ResidualLifetime.DagVisitor.buckets_after_attempt valid.2.1 room,valid.2.2⟩
    have rows := Finset.card_insert_le key s.tailed
    exact ⟨_,.tailed s b key,Nat.add_le_add (visitor_resident_le after)
      (visitor_retired_le (by decide) valid.2.1),after,by simp only [RouteStorage.count]; omega⟩
  | survivor s b key =>
    have room : s.seen.card+1 ≤ w := by unfold RouteStorage.count at steps; omega
    have after : Valid w (b.survivorReserve s) :=
      ⟨valid.1,valid.2.1,ResidualLifetime.DagVisitor.buckets_after_attempt valid.2.2 room⟩
    have rows := Finset.card_insert_le key s.seen
    exact ⟨_,.survivor s b key,Nat.add_le_add (visitor_resident_le after)
      (visitor_retired_le (by decide) valid.2.2),after,by simp only [RouteStorage.count]; omega⟩
  | thenDo first later left right =>
    obtain ⟨a,beginning,firstBound,inside,grown⟩ := left valid (by omega)
    obtain ⟨b,ending,lastBound,done,finished⟩ := right inside (by omega)
    exact ⟨_,.thenDo beginning ending,max_le_max firstBound lastBound,done,by omega⟩

def inputBytes (n : Nat) := regStride*n

theorem input_width_gap :
    let n := 2^60
    ResidualWorkspace.heapBytes n < 2^63 ∧ inputBytes n = 2^63 := by decide

theorem input_slots {n : Nat} (valid : inputBytes n < 2^63) :
    ∀ i < n, regStride*i % regStrideAlign = 0 ∧ regStride*i+regStride ≤ inputBytes n ∧
      regStride*i+regStride < 2^63 := by
  intro i h
  have fits : regStride*i+regStride ≤ inputBytes n := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ h
  exact ⟨by simp [regStride,regStrideAlign],fits,fits.trans_lt valid⟩

theorem scratch_signed {n : Nat} (heap : ResidualWorkspace.heapBytes n < 2^63) :
    inputBytes (ResidualBudget.scratchSlots n) < 2^63 := by
  unfold inputBytes ResidualBudget.scratchSlots ResidualWorkspace.heapBytes at *
  by_cases small : n ≤ 20
  · simp [small]
  · have large := Nat.lt_of_not_ge small
    simp only [small,large,ite_false,true_and] at *
    unfold RustStableEntryWorkspace.selected
    unfold ResidualWorkspace.request at heap
    by_cases inline : RustStableEntryWorkspace.requested n regStride ≤ RustStableEntryWorkspace.stackCapacity regStride
    · rw [ite_eq_left inline]
      decide
    · rw [ite_eq_right inline]
      rwa [ite_eq_left (Nat.lt_of_not_ge inline)] at heap


/-- A conservative input-vector charge for the derivative alternation
sort. Antimirov already pays the collected vector in its finish budget. -/
def collectorReserve (native : NativeConfig) (sel : Selection) (pattern subject : String) (tree : Parsed) :=
  match MatchOrient.worker sel.backend with
  | .derivative =>
    let dir := MatchOrient.mode sel.orientation
    let key := Reg.fromExpr (MatchOrient.orient dir tree.expr)
    let sent := MatchOrient.send dir subject
    let cap := (Anti.config (native.request pattern subject)).cap
    inputBytes (ResidualWorkspace.derivativeWidth (ResidentScratch.derivative key sent cap))
  | _ => 0

structure Price where
  worker : Allowance
  collector : Nat
  deriving DecidableEq, Repr

def Price.heap (p : Price) := p.worker.worker + p.collector

def Price.accepts (p : Price) (heap stack : Nat) :=
  decide (p.heap ≤ heap ∧ p.heap < 2^63 ∧ p.worker.stack ≤ stack ∧ p.worker.stack < 2^63)

def priced (r : Rates) (native : NativeConfig) (sel : Selection) (pattern subject : String) (tree : Parsed) :
    Option Price :=
  (ResidualWorkspace.selectedPlan r native sel pattern subject tree).map fun allow =>
    ⟨allow,collectorReserve native sel pattern subject tree⟩

def estimate (r : Rates) (native : NativeConfig) (sel : Selection) (pattern subject : String) :
    Except Refusal (Option Price) := (prepare native pattern subject).map (priced r native sel pattern subject)

def precheck (r : Rates) (native : NativeConfig) (sel : Selection) (pattern subject : String)
    (heap stack : Nat) : Bool :=
  match estimate r native sel pattern subject with
  | .ok (some price) => price.accepts heap stack
  | _ => false

private theorem prechecked {r : Rates} {native : NativeConfig} {sel : Selection} {pattern subject : String}
    {heap stack : Nat} (fit : precheck r native sel pattern subject heap stack = true) :
    ∃ tree a, prepare native pattern subject = .ok tree ∧
      ResidualWorkspace.selectedPlan r native sel pattern subject tree = some a ∧
      (Price.mk a (collectorReserve native sel pattern subject tree)).accepts heap stack = true := by
  unfold precheck estimate priced at fit
  cases parsed : prepare native pattern subject with
  | error => simp [parsed,Except.map] at fit
  | ok tree =>
    cases workerPrice : ResidualWorkspace.selectedPlan r native sel pattern subject tree with
    | none => simp [parsed,Except.map,workerPrice] at fit
    | some a =>
      exact ⟨tree,a,rfl,workerPrice,by simpa only [parsed,Except.map,workerPrice,Option.map_some] using fit⟩

open MatchOrient (mode orient send)
open MatchConfig (Job)
open MatchRelG3Domain (Receipt)
open MatchRelD1MirInit (antimirovInitial)
open MatchRelD2Steps (Memo MemoKey)
open MatchRelD3MemoWalk (FormMemo TermKey)
open MatchRelD2MirDerivative (recursiveMemoWithConstructs)
open MatchRelD3MirRawConstruct (inspectedMemo)
open RustPublicParsedMatch (sourceWord)
open Residual (Certificate Journal Tables)
open ResidualWorkspace (FrameBelow altWindows heapBytes)

structure SortRegions (entries : List Reg) (state : RustOwnedEagerFallback.State Reg) : Prop where
  lengths : state.buffer.input.length = entries.length ∧
    state.buffer.scratch.length = ResidualBudget.scratchSlots entries.length
  inputSigned : inputBytes entries.length < 2^63
  scratchSigned : inputBytes state.buffer.scratch.length < 2^63

theorem sorted_regions {entries : List Reg} {state : RustOwnedEagerFallback.State Reg}
    (ran : ResidualBudget.sortOwned entries = some state) (input : inputBytes entries.length < 2^63)
    (heap : heapBytes entries.length < 2^63) : SortRegions entries state := by
  open ResidualBudget in
  have fits : (window entries.length).Fits (inputBuffer entries) := by
    simp [RustOwnedWindow.Pair.Fits,RustOwnedWindow.Window.Fits,window,inputBuffer,
      RustOwnedStorage.Buffer.ofList]
  have live : (ResidualBudget.window entries.length).input.slice
      (ResidualBudget.inputBuffer entries).input = RustOwnedPartition.liveSlots entries := by
    simp [RustOwnedWindow.Window.slice,ResidualBudget.window,ResidualBudget.inputBuffer,
      RustOwnedStorage.Buffer.ofList,RustOwnedPartition.liveSlots]
  have vacant : RustOwnedEagerFallback.VacantScratch (ResidualBudget.window entries.length)
      (ResidualBudget.inputBuffer entries) := by
    simp [RustOwnedEagerFallback.VacantScratch,RustOwnedWindow.Window.slice,ResidualBudget.window,
      ResidualBudget.inputBuffer,RustOwnedStorage.Buffer.ofList,RustOwnedStorage.projectSlots,
      List.map_replicate,RustOwnedStorage.Cell.owned]
  have reserveFits (wide : 20 < entries.length) :
      RustStableEntryWorkspace.selected entries.length regStride
        (RustStableEntryWorkspace.requested entries.length regStride) ≤
          (ResidualBudget.window entries.length).scratch.width := by
    simp [ResidualBudget.window,ResidualBudget.scratchSlots,Nat.not_le_of_gt wide]
  obtain ⟨out,outRan,_,_,layout,_,_⟩ := RustOwnedStableEntry.run_contract _ Reg.orderKey true regStride
    (RustStableEntryWorkspace.requested entries.length regStride) entries _ fits live (by decide)
    (ResidualWorkspace.scale_of_heap heap) (fun _ => le_rfl) reserveFits vacant
  have same := Option.some.inj (ran.symm.trans outRan)
  subst out
  have first : state.buffer.input.length = entries.length := by
    rw [layout.1]
    simp [ResidualBudget.inputBuffer,RustOwnedStorage.Buffer.ofList]
  have second : state.buffer.scratch.length = ResidualBudget.scratchSlots entries.length := by
    rw [layout.2.1]
    simp [ResidualBudget.inputBuffer,RustOwnedStorage.Buffer.ofList]
  exact ⟨⟨first,second⟩,input,second.symm ▸ scratch_signed heap⟩

/-- A certified sort on a derivative child miss obtains its actual
survivor count from the constructor operands. The source price supplies
the addressable input vector while the established scratch budget
supplies the independent backing layout. -/
theorem derivative_sort_regions {b : Budget} {key current : Reg} {c : Scalar}
    {parts entries : List Reg} {state : RustOwnedEagerFallback.State Reg}
    (normal : key.Normal) (small : Deep.words key ≤ b.key)
    (frame : FrameBelow key current) (site : parts ∈ altWindows c current)
    (owners : entries.Perm (Reg.canonicalAlt parts))
    (ran : ResidualBudget.sortOwned entries = some state)
    (input : inputBytes (ResidualWorkspace.derivativeWidth b) < 2^63)
    (heap : heapBytes (ResidualWorkspace.derivativeWidth b) < 2^63) :
    SortRegions entries state := by
  have count := (ResidualWorkspace.derivative_window small normal frame site owners).1
  exact sorted_regions ran ((Nat.mul_le_mul_left _ count).trans_lt input)
    ((ResidualWorkspace.heap_mono count).trans_lt heap)

theorem partial_sort_regions {r : ResidualBudget.Rates} {b : Budget}
    {hash : TermKey → UInt64} {f : NormalForm} {c : Scalar} {t : Tables NormalForm TermKey Plan}
    {entries : List Reg} {heap : Nat}
    (endCall : ResidualBudget.Completion r b hash f c t entries heap)
    (signed : ResidualBudget.allowance r b < 2^63) :
    SortRegions entries endCall.output := by
  have finish : ResidualBudget.finishBytes r (RouteStorage.plans b) < 2^63 :=
    (Nat.le_add_left ..).trans_lt signed
  have n := endCall.proven.width
  have one : inputBytes entries.length < 2^63 := by
    unfold inputBytes
    apply (Nat.mul_le_mul_left regStride n).trans_lt
    unfold ResidualBudget.finishBytes at finish
    omega
  have heapPart : ResidualWorkspace.heapBytes entries.length ≤ inputBytes
      (ResidualBudget.scratchSlots entries.length) := by
    unfold ResidualWorkspace.heapBytes
    split
    next h =>
      obtain ⟨wide,needsHeap⟩ := h
      unfold ResidualWorkspace.request at needsHeap
      simp [inputBytes,ResidualBudget.scratchSlots,Nat.not_le_of_gt wide,
        RustStableEntryWorkspace.selected,Nat.not_le_of_gt needsHeap,ResidualWorkspace.request]
    next => exact Nat.zero_le _
  have physical : inputBytes (ResidualBudget.scratchSlots entries.length) < 2^63 :=
    (Nat.mul_le_mul_left _ (ResidualBudget.scratch_bound n)).trans_lt (by
      unfold inputBytes ResidualBudget.finishBytes at *
      omega)
  exact sorted_regions endCall.proven.ran one (heapPart.trans_lt physical)


def CollectionCuts {K J V : Type} [DecidableEq J]
    (w : Worker) (inner : Residual.Key K) (outer : Residual.Key MatchRelD1MirInit.EdgeKey)
    (hash : J → UInt64) (cap : Nat) (last : Tables K J V) (_r : Rows) : Prop :=
  (∀ cut, Journal inner outer hash cap cut last → WorkerRegions w cut) ∧
  ∀ before after, Residual.Write inner outer hash cap before after →
    Journal inner outer hash cap after last →
    WorkerRegions w before ∧ WorkerRegions w after ∧ relocation w before after < 2^63

theorem collection_cuts {K J V : Type} [DecidableEq J]
    {w : Worker} {inner : Residual.Key K} {outer : Residual.Key MatchRelD1MirInit.EdgeKey}
    {hash : J → UInt64} {cap : Nat} {t : Tables K J V} {r : Rows}
    (rows : r.Covers t) (signed : ResidualLifetime.ceiling w r < 2^63) :
    CollectionCuts w inner outer hash cap t r := by
  have width := (ceiling_le_prior w r).trans_lt signed
  exact ⟨fun _ cut => worker_regions w (rows.before cut) width,
    fun _ _ write cut => write_regions w write (rows.before cut) width⟩

/-- Layout testimony preserves the prior work evidence. In particular,
a derivative resolver may have no alternate constructor site, and the
sort and visitor in a partial resolver retain their actual owner count. -/
def DerivativeBlocks (r : Rates) (price : Price) (hash : MemoKey → UInt64)
    (key : Reg) (c : Scalar) (t : Tables Reg MemoKey Reg) : Prop :=
  ResidualWorkspace.DerivativeWork r price.worker.worker price.worker.stack hash key c t ∧
  ∀ current, FrameBelow key current → ∀ parts ∈ altWindows c current,
    ∀ owners, owners.Perm (Reg.canonicalAlt parts) →
    ∃ state, ResidualBudget.sortOwned owners = some state ∧
      ResidualBudget.readResult owners.length state = some (Reg.canonicalAlt parts) ∧
      SortRegions owners state ∧
      ResidualCheck.DerivativeWork r (price.heap - heapBytes owners.length - inputBytes owners.length)
        hash key c t

def PartialBlocks (r : Rates) (b : Budget) (price : Price) (hash : TermKey → UInt64)
    (key : NormalForm) (c : Scalar) (t : Tables NormalForm TermKey Plan) : Prop :=
  ResidualWorkspace.PartialWork r b price.worker.worker price.worker.stack hash key c t ∧
  ∀ owners, owners.Perm (ResidualBudget.collected (ResidentScratch.grouped hash c key t.memo)) →
    ∃ completion : ResidualBudget.Completion r.finish b hash key c t owners price.worker.worker,
      SortRegions owners completion.output ∧
      ∃ last n peak, VisitorLayout MatchRelD3MirDag.empty ResidualLifetime.DagVisitor.zero
        (RouteStorage.visitPlan (ResidentScratch.grouped hash c key t.memo)) last n peak ∧
        peak < 2^63

private theorem refine_iterations {K J V : Type} [DecidableEq K] [DecidableEq J]
    {model : RustResidualMatch.Model K} {ops : MatchRelD2MemoWalk.PrivateMemo model (Residual.Memo J V)}
    {w : Worker} {inner : Residual.Key K} {outer : Residual.Key MatchRelD1MirInit.EdgeKey}
    {rule : Residual.Rule ops} {cap : Nat} {first : K} {s : String}
    {out : Residual.Result K (Residual.Memo J V)} {a b : K → Scalar → Tables K J V → Prop}
    (actual : Iterations w inner outer ops rule cap first s out a)
    (extend : ∀ table key c, Journal inner outer rule.hash cap table (Residual.tables out.live out.memo) →
      key ∈ table.states → a key c table → b key c table) :
    Iterations w inner outer ops rule cap first s out b := by
  intro n counted
  obtain ⟨st,memo,c,move,path,index,letter,step,tail,call⟩ := actual n counted
  refine ⟨st,memo,c,move,path,index,letter,step,tail,?_⟩
  intro absent
  obtain ⟨key,next,atKey,resolved,effect⟩ := call absent
  exact ⟨key,next,atKey,resolved,extend _ key c tail (List.mem_of_getElem? atKey) effect⟩

def Certified (r : Rates) (p : Price) (job : Job) (clock : Public.Time)
    (native : NativeConfig) (sel : Selection) (receipt : Receipt) : Prop :=
  let dir := mode sel.orientation
  let sent := send dir job.subject
  let expr := orient dir receipt.analysis.tree.expr
  let key := Reg.fromExpr expr
  let req := native.request job.pattern job.subject
  let cfg := Anti.config req
  match MatchOrient.worker sel.backend with
  | .nfa => False
  | .derivative =>
    let b := ResidentScratch.derivative key sent cfg.cap
    let h := Builtin.hashes.derivative
    ∃ result,
      Certificate .brzozowski Residual.reg Residual.edge (Residual.derivativeRule h)
        key sent cfg clock.worker (MatchRelD1MirCallKeyBudget.derivativeRouteCharge key sent) result ∧
      MatchOrient.receive dir (Brzo.answer clock.worker expr sent req) = receipt.analysis.raw ∧
      CollectionCuts .brzozowski Residual.reg Residual.edge h cfg.cap (Residual.tables result.live result.memo) b.rows ∧
      Iterations .brzozowski Residual.reg Residual.edge (recursiveMemoWithConstructs h)
        (Residual.derivativeRule h) cfg.cap key sent result (DerivativeBlocks r p h)
  | .antimirov =>
    let form := antimirovInitial key (Reg.fromExpr_normal expr)
    let b := ResidentScratch.antimirov form sent cfg.cap
    let h := Builtin.hashes.partials
    ∃ result,
      Certificate .antimirov Residual.form Residual.edge (Residual.formRule h)
        form sent cfg clock.worker (MatchRelD1MirCallKeyBudget.partialRouteCharge form sent) result ∧
      MatchOrient.receive dir (Anti.raw clock.worker expr sent req) = receipt.analysis.raw ∧
      CollectionCuts .antimirov Residual.form Residual.edge h cfg.cap (Residual.tables result.live result.memo) b.rows ∧
      Iterations .antimirov Residual.form Residual.edge (inspectedMemo h)
        (Residual.formRule h) cfg.cap form sent result (PartialBlocks r b p h)


/-- Passing the source guard supplies physical layout widths on both
workers' checked writes and allocated sort states. No pointer-offset
allowance accompanies the certificate. The derivative worker prices
its collection buffer and its scratch as separate simultaneous blocks. -/
theorem checked {files : BuiltinPin.Files} {ext : RegexConfig.Error → String}
    {j : Job} {clock : Public.Time} {native : NativeConfig} {sel : Selection} {receipt : Receipt}
    (detail : Builtin.Detail files ext j clock native sel receipt)
    (domain : Public.Domain j.rs clock native j.pattern j.subject)
    {r : Rates} {heap stack : Nat} (admission : precheck r native sel j.pattern j.subject heap stack = true) :
    ∃ p, estimate r native sel j.pattern j.subject = .ok (some p) ∧
      p.heap ≤ heap ∧ p.heap < 2^63 ∧ p.worker.stack ≤ stack ∧ p.worker.stack < 2^63 ∧
      Certified r p j clock native sel receipt := by
  obtain ⟨tree,a,parsed,plan,fit⟩ := prechecked admission
  have same := Except.ok.inj (detail.ideal.1.symm.trans (prepare_ok.mp parsed).2.1)
  subst tree
  let p := Price.mk a (collectorReserve native sel j.pattern j.subject receipt.analysis.tree)
  have limits : p.heap ≤ heap ∧ p.heap < 2^63 ∧ a.stack ≤ stack ∧ a.stack < 2^63 :=
    of_decide_eq_true fit
  refine ⟨p,?_,limits.1,limits.2.1,limits.2.2.1,limits.2.2.2,?_⟩
  · simp only [p,estimate,priced,parsed,Except.map,plan,Option.map_some]
  have oldWidth : a.worker < 2^63 := (Nat.le_add_right ..).trans_lt limits.2.1
  have collectWidth : p.collector < 2^63 := (Nat.le_add_left ..).trans_lt limits.2.1
  unfold Certified ResidualWorkspace.selectedPlan at *
  dsimp only at plan ⊢
  cases route : MatchOrient.worker sel.backend with
  | nfa => simp [route] at plan
  | derivative =>
    rw [route,Option.some.injEq] at plan
    subst a
    obtain ⟨result,cert,rows,answer⟩ := routed_derivative_rows detail domain route
    obtain ⟨_,iterations⟩ := ResidualWorkspace.derivative_iterations cert rows r _ _
      le_rfl oldWidth (le_max_right _ _)
    have tableWidth := (Nat.le_add_right ..).trans_lt ((Nat.le_add_right ..).trans_lt oldWidth)
    refine ⟨result,cert,answer,collection_cuts rows tableWidth,?_⟩
    apply refine_iterations iterations
    intro t key c tail present work
    refine ⟨work,?_⟩
    intro current descent parts site owners order
    obtain ⟨⟨state,ran,resultEq,_⟩,room,_⟩ := work.2 current descent parts site owners order
    have normal := cert.last.keys key ((ResidentScratch.writes_keep tail).1.subset present)
    let b := ResidentScratch.derivative (Reg.fromExpr (orient (mode sel.orientation) receipt.analysis.tree.expr))
      (send (mode sel.orientation) j.subject) (Anti.config (native.request j.pattern j.subject)).cap
    have keyWidth : Deep.words key ≤ b.key :=
      ideal_key_bound _ Deep.words _ _ (ResidentScratch.state_reachable cert tail present)
    have collectedSize := (ResidualWorkspace.derivative_window (b := b) keyWidth normal descent site order).1
    have vectorLe := Nat.mul_le_mul_left regStride collectedSize
    have vectorWidth := collectWidth
    simp only [p,collectorReserve,route] at vectorWidth
    have scratchWidth := (Nat.le_add_left ..).trans_lt oldWidth
    have regions := derivative_sort_regions (b := b) normal keyWidth descent site order ran vectorWidth scratchWidth
    refine ⟨state,ran,resultEq,regions,?_⟩
    have load : ResidualCheck.DerivativeWork r (p.worker.worker - heapBytes owners.length)
        Builtin.hashes.derivative key c t := room
    have paid : inputBytes owners.length ≤ p.collector := by
      simp only [p,collectorReserve,route]
      exact vectorLe
    unfold ResidualCheck.DerivativeWork at load ⊢
    unfold Price.heap
    omega
  | antimirov =>
    rw [route,Option.some.injEq] at plan
    subst a
    obtain ⟨result,cert,rows,answer⟩ := routed_partial_rows detail domain route
    have admitted := ResidualBudget.accepts_iff.mpr ⟨le_rfl,oldWidth⟩
    obtain ⟨_,iterations⟩ := ResidualWorkspace.partial_iterations cert rows r _ _
      admitted (le_max_right _ _)
    have tableWidth := (Nat.le_add_right ..).trans_lt ((Nat.le_add_right ..).trans_lt oldWidth)
    refine ⟨result,cert,answer,collection_cuts rows tableWidth,?_⟩
    apply refine_iterations iterations
    intro t key c tail present work
    refine ⟨work,?_⟩
    intro owners order
    obtain ⟨endCall,_,_⟩ := work owners order
    refine ⟨endCall,partial_sort_regions endCall oldWidth,?_⟩
    obtain ⟨last,n,before,walk,width,_,signed⟩ := endCall.allocation
    have empty : RouteStorage.count MatchRelD3MirDag.empty = 0 := by
      simp [RouteStorage.count,MatchRelD3MirDag.empty]
    obtain ⟨peak,measured,le,_,_⟩ := visitor_replay walk ⟨.empty,.empty,.empty⟩
      (by simpa only [empty,Nat.zero_add] using width)
    have visitorWidth : before < 2^63 := by
      unfold ResidualBudget.finishDemand at signed
      omega
    exact ⟨last,n,peak,measured,le.trans_lt visitorWidth⟩

end RegexRel.SourceMatch.Resource.ResidualLayout
