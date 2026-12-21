module

public import RegexRel.SourceMatch.Resource.ResidualLifetime
public import RegexRel.RustOwnedStableEntry
public import RegexRel.RustOwnedDebugRepresentatives
public import RegexRel.RustQuickSortRecursiveResourceEnvelope

/-! Owned completion of the Antimirov flatten route. The survivor set
determines the live input cells, and the normal stable entry determines
the scratch request and the initial vacant cells. Structural order keys
are proof indices for the decoded callback. Rust compares the Reg
constructors directly. The allocation model prices initialized handles
and vacant scratch slots. The selected library branch, exact-size
collection and heap requests, native frame overhead, and normal allocator
returns remain service contracts. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.ResidualBudget

open RustResidualAlgebra (Reg)
open RustAntimirovSearch (Plan NormalForm)
open RustOwnedStorage (Buffer projectSlots)
open RustOwnedPartition (liveSlots)
open RustOwnedWindow (Pair Window)
open RustOwnedEagerFallback (State PhysicalFrame VacantScratch)
open RustOwnedDebugRepresentatives (readOwners readOwners_live)
open RustStableEntryWorkspace (selected stackCapacity requested)
open RustStableSmallSort (StableContract generalScratchLength)
open MatchRelD1MirResidualLayouts (regStride)
open RustDriftDriver (scaleBase)
open MatchRelD3MirOrder (capturedOrder sortSurvivors)
open RouteStorage (visitPlan)
open Deep.Partial (planWords)

theorem callback (a b : Reg) :
    RustInsertionSort.keyLess Reg.orderKey a b =
      (MatchRelD3MirOrder.execute capturedOrder a b == .lt) := by
  apply Bool.eq_iff_iff.mpr
  simp only [RustInsertionSort.keyLess,decide_eq_true_eq,beq_iff_eq]
  exact (MatchRelD3MirOrder.captured_order_exact a b).1.symm

/-- The selected normal entry bypasses the general scratch buffer on
the insertion path. On the heap path the modeled allocation supplies
exactly the requested slots. -/
def scratchSlots (n : Nat) : Nat :=
  if n ≤ 20 then 0 else selected n regStride (requested n regStride)

def window (n : Nat) : Pair :=
  ⟨⟨0,n⟩,⟨0,scratchSlots n⟩⟩

def inputBuffer (entries : List Reg) : Buffer Reg :=
  Buffer.ofList entries (scratchSlots entries.length)

def sortOwned (entries : List Reg) : Option (State Reg) :=
  RustOwnedStableEntry.run (window entries.length) Reg.orderKey true regStride
    (requested entries.length regStride) (inputBuffer entries)

def readResult (n : Nat) (result : State Reg) : Option (List Reg) :=
  readOwners (projectSlots ((window n).input.slice result.buffer.input))

def buildSort (entries : List Reg) : Option (List Reg) := do
  let result ← sortOwned entries
  readResult entries.length result

private theorem initial_fits (entries : List Reg) :
    (window entries.length).Fits (inputBuffer entries) := by
  simp [Pair.Fits,Window.Fits,window,inputBuffer,Buffer.ofList]

private theorem initial_live (entries : List Reg) :
    (window entries.length).input.slice (inputBuffer entries).input = liveSlots entries := by
  simp [Window.slice,window,inputBuffer,Buffer.ofList,liveSlots]

private theorem initial_vacant (entries : List Reg) :
    VacantScratch (window entries.length) (inputBuffer entries) := by
  simp [VacantScratch,Window.slice,window,inputBuffer,Buffer.ofList,projectSlots,
    List.map_replicate,RustOwnedStorage.Cell.owned]

private theorem sorted_ordered {entries out : List Reg}
    (h : StableContract Reg.orderKey entries out) :
    out.Pairwise (fun a b => a.ordered b = true) := by
  apply h.sorted.imp
  intro a b le
  exact decide_eq_true (not_lt_of_ge le)

private theorem sorted_agrees {entries out : List Reg}
    (unique : entries.Nodup) (nonNull : .null ∉ entries)
    (h : StableContract Reg.orderKey entries out) :
    out = sortSurvivors capturedOrder entries := by
  have canonical : RustLinearForm.Canonical out :=
    ⟨h.perm.nodup_iff.mpr unique, sorted_ordered h, fun hit => nonNull (h.perm.mem_iff.mp hit)⟩
  apply RustLinearForm.form_unique _ _ canonical
    (MatchRelD3MirOrder.captured_sort_canonical entries unique nonNull)
  ext reg
  simp only [List.mem_toFinset,MatchRelD3MirOrder.sort_membership,h.perm.mem_iff]

/-- Execute the known owned stable entry, including its actual descriptor
arrays on the large path, using a window derived solely from the input.
The result reinstalls every owner in the input and leaves scratch vacant. -/
theorem owned_sort (entries : List Reg) (unique : entries.Nodup) (nonNull : .null ∉ entries)
    (scale : entries.length < scaleBase) :
    let n := entries.length
    let ordered := sortSurvivors capturedOrder entries
    ∃ result, sortOwned entries = some result ∧
      readResult n result = some ordered ∧
      (window n).input.slice result.buffer.input = liveSlots ordered ∧
      PhysicalFrame (window n) (inputBuffer entries) result.buffer ∧
      VacantScratch (window n) result.buffer ∧
      (20 < n → result.numeric.scan = n ∧ result.numeric.active = 2 ∧
        result.numeric.arrays.1.length = 66 ∧ result.numeric.arrays.2.length = 66) := by
  have reserved (large : 20 < entries.length) :
      selected entries.length regStride (requested entries.length regStride) ≤
        (window entries.length).scratch.width := by
    simp [window,scratchSlots,show ¬ entries.length ≤ 20 from Nat.not_le.mpr large]
  obtain ⟨result,ran,live,contract,frame,vacant,descriptors⟩ :=
    RustOwnedStableEntry.run_contract (window entries.length) Reg.orderKey true regStride
      (requested entries.length regStride) entries (inputBuffer entries)
      (initial_fits entries) (initial_live entries) (by decide) scale
      (fun _ => le_rfl) reserved (initial_vacant entries)
  have same := sorted_agrees unique nonNull contract
  rw [same] at live
  refine ⟨result,ran,?_,live,frame,vacant,fun large => ?_⟩
  · unfold readResult
    rw [live,RustOwnedQuickSort.live_projects,readOwners_live]
  · obtain ⟨scan,active,runs,depths,_⟩ := descriptors large
    exact ⟨scan,active,runs,depths⟩

theorem sort_result (entries : List Reg) (unique : entries.Nodup) (nonNull : .null ∉ entries)
    (scale : entries.length < scaleBase) :
    buildSort entries = some (sortSurvivors capturedOrder entries) := by
  obtain ⟨result,ran,read,_⟩ := owned_sort entries unique nonNull scale
  simp only [buildSort,ran,Bind.bind,Option.bind_some,read]

open MatchRelD3MirDag (flattenWithThen)
open RustPartialDag (render)
open RustAntimirovSearch (compile emptyCursor)
open MatchRelD1MirConstruct (thenImage capturedConstruct captured_then_exact)
open RustDerivativeCarrier (thenReg)

def collected (p : Plan) : List Reg := render (visitPlan p).seen

theorem collected_nonNull (p : Plan) : .null ∉ collected p := by
  have implementation : thenImage capturedConstruct = thenReg :=
    funext fun a => funext fun b => captured_then_exact a b
  unfold collected visitPlan
  simp only [RustPartialDag.render_mem,implementation,MatchRelD3MirDag.captured_survivors]
  exact (RustPartialDag.eager_good ..).1

theorem flatten_sort (p : Plan) :
    flattenWithThen p = sortSurvivors capturedOrder (render (visitPlan p).seen) := rfl

theorem collected_sort {p : Plan} {entries : List Reg} (iterator : entries.Perm (collected p)) :
    sortSurvivors capturedOrder entries = flattenWithThen p := by
  have nonNull : .null ∉ (visitPlan p).seen := by
    simpa only [collected,RustPartialDag.render_mem] using collected_nonNull p
  have leftNull : .null ∉ entries := fun h => collected_nonNull p (iterator.mem_iff.mp h)
  have leftUnique : entries.Nodup := iterator.nodup_iff.mpr ((RustPartialDag.render_canonical _ nonNull).1)
  have canonical := RustPartialDag.render_canonical (visitPlan p).seen nonNull
  rw [flatten_sort]
  apply RustLinearForm.form_unique _ _
    (MatchRelD3MirOrder.captured_sort_canonical _ leftUnique leftNull)
    (MatchRelD3MirOrder.captured_sort_canonical _ canonical.1 canonical.2.2)
  ext reg
  simp only [List.mem_toFinset,MatchRelD3MirOrder.sort_membership,iterator.mem_iff,
    collected,RustPartialDag.render_mem]

theorem collected_width {p : Plan} {entries : List Reg} {w : Nat}
    (iterator : entries.Perm (collected p)) (fits : planWords p ≤ w) :
    entries.length ≤ 2*w := by
  have h := (RouteStorage.visitor_plan p).1
  have card := iterator.length_eq
  simp only [collected,RustPartialDag.render,Finset.length_sort] at card
  unfold RouteStorage.count at h
  omega

/-- Draining preserves the identities and multiplicities of all owners.
The iterator backing array can still be live when the vector contains
the whole prefix. The next push moves the first pending owner. -/
theorem drain_at (entries : List Reg) (n : Nat) (inRange : n ≤ entries.length) :
    (entries.take n ++ entries.drop n) = entries ∧
      (entries.take n).length = n ∧ (entries.drop n).length = entries.length - n := by
  exact ⟨List.take_append_drop n entries,by simp [Nat.min_eq_left inRange],List.length_drop⟩

theorem drain_next (entries : List Reg) (n : Nat) (inRange : n < entries.length) :
    ∃ next, entries.drop n = next :: entries.drop (n+1) ∧
      entries.take (n+1) = entries.take n ++ [next] :=
  ⟨entries[n],List.drop_eq_getElem_cons inRange,List.take_succ_eq_append_getElem inRange⟩

def scratchLimit (n : Nat) := max (stackCapacity regStride) (max n generalScratchLength)

theorem scratch_bound {n m : Nat} (within : n ≤ m) : scratchSlots n ≤ scratchLimit m := by
  unfold scratchSlots
  split
  · exact Nat.zero_le _
  · unfold selected scratchLimit
    split
    · exact le_max_left _ _
    · exact ((RustQuickSortRecursiveResourceEnvelope.requested_le_max_length_scratch _ _).trans
        (max_le_max_right _ within)).trans (le_max_right _ _)

def pairBytes (n : Nat) := regStride*n + regStride*scratchSlots n

/-- The rate for each slot of the two descriptor arrays and any fixed
services accompanies the measured Reg-handle size. -/
structure Rates where
  word : Nat
  runDescriptor : Nat
  depthDescriptor : Nat
  fixed : Nat

def finishBytes (l : Rates) (w : Nat) :=
  2 * ResidualLifetime.DagVisitor.ceiling (2*w) +
    (regStride * (2*w) + regStride * scratchLimit (2*w)) +
    l.word * ((2*w) * RouteStorage.keyLimit w) +
    66 * l.runDescriptor + 66 * l.depthDescriptor + l.fixed

theorem finish_scale (l : Rates) (w : Nat) (width : finishBytes l w < 2^63) :
    2*w < scaleBase := by
  unfold finishBytes at width
  unfold scaleBase
  rw [show regStride = 8 from rfl] at width
  omega

theorem pair_bytes_bound {n m : Nat} (within : n ≤ m) :
    pairBytes n ≤ regStride*m + regStride*scratchLimit m :=
  Nat.add_le_add (Nat.mul_le_mul_left _ within) (Nat.mul_le_mul_left _ (scratch_bound within))

noncomputable def finishDemand (l : Rates) (p : Plan) (result : State Reg) (peak : Nat) :=
  peak + (regStride * result.buffer.input.length + regStride * result.buffer.scratch.length) +
    l.word * RouteStorage.owned (visitPlan p) +
    result.numeric.arrays.1.length * l.runDescriptor +
    result.numeric.arrays.2.length * l.depthDescriptor + l.fixed

/-- The sort's live owners and descriptor lengths are read from its
returning state, while the visitor allowance comes from its attempt
trace. The same allowance covers draining at every collected prefix. -/
structure Finish (p : Plan) (entries : List Reg) (result : State Reg) (l : Rates) (w : Nat) where
  ran : sortOwned entries = some result
  outcome : readResult entries.length result = some (flattenWithThen p)
  live : (window entries.length).input.slice result.buffer.input = liveSlots (flattenWithThen p)
  vacant : VacantScratch (window entries.length) result.buffer
  frame : PhysicalFrame (window entries.length) (inputBuffer entries) result.buffer
  width : entries.length ≤ 2*w
  descriptorBound : result.numeric.arrays.1.length = 66 ∧ result.numeric.arrays.2.length = 66
  visitor : ∃ last n peak, ResidualLifetime.DagVisitor.Walk MatchRelD3MirDag.empty
    ResidualLifetime.DagVisitor.zero (visitPlan p) last n peak ∧ n ≤ 2*w ∧
    finishDemand l p result peak ≤ finishBytes l w

private theorem descriptor_sizes {entries : List Reg} {result : State Reg}
    (ran : sortOwned entries = some result)
    (large : 20 < entries.length →
      result.numeric.arrays.1.length = 66 ∧ result.numeric.arrays.2.length = 66) :
    result.numeric.arrays.1.length = 66 ∧ result.numeric.arrays.2.length = 66 := by
  by_cases short : entries.length ≤ 20
  · have small : (window entries.length).input.width ≤ 20 := short
    have enough : (window entries.length).input.base + (window entries.length).input.width ≤
        (inputBuffer entries).input.length := (initial_fits entries).1
    unfold sortOwned RustOwnedStableEntry.run at ran
    rw [ite_eq_left enough] at ran
    by_cases tiny : (window entries.length).input.width < 2
    · rw [ite_eq_left tiny] at ran
      cases ran
      exact ⟨rfl,rfl⟩
    · rw [ite_eq_right tiny,ite_eq_left small] at ran
      cases sorted : RustOwnedInsertionSort.runWindow (window entries.length).input
          (RustInsertionSort.keyLess Reg.orderKey) (inputBuffer entries) none with
      | none => simp [sorted] at ran
      | some out =>
        obtain ⟨cells,tmp⟩ := out
        simp only [sorted,Option.bind_some] at ran
        split at ran <;> cases ran
        exact ⟨rfl,rfl⟩
  · exact large (Nat.lt_of_not_ge short)

theorem finish (p : Plan) (entries : List Reg) (l : Rates) (w : Nat)
    (iterator : entries.Perm (collected p)) (plans : planWords p ≤ w)
    (signed : finishBytes l w < 2^63) :
    ∃ result, Finish p entries result l w := by
  have count := collected_width iterator plans
  have scale := count.trans_lt (finish_scale l w signed)
  have noNull : .null ∉ (visitPlan p).seen := by
    simpa only [collected,RustPartialDag.render_mem] using collected_nonNull p
  have unique := iterator.nodup_iff.mpr (RustPartialDag.render_canonical _ noNull).1
  have nonNull : .null ∉ entries := fun h => collected_nonNull p (iterator.mem_iff.mp h)
  obtain ⟨result,ran,reads,live,frames,vacant,large⟩ := owned_sort entries unique nonNull scale
  have same := collected_sort iterator
  rw [same] at reads live
  have descriptors (wide : 20 < entries.length) := (large wide).2.2
  have sizes := descriptor_sizes ran descriptors
  refine ⟨result,ran,reads,live,vacant,frames,count,sizes,?_⟩
  obtain ⟨last,n,peak,walk,attempts,peakBound⟩ := ResidualLifetime.DagVisitor.plan_attempts p plans
  refine ⟨last,n,peak,walk,attempts,?_⟩
  have fitted := pair_bytes_bound count
  unfold finishDemand
  rw [frames.1,frames.2.1]
  simp only [inputBuffer,Buffer.ofList,List.length_map,List.length_replicate]
  change peak + pairBytes entries.length + l.word * RouteStorage.owned (visitPlan p) +
    result.numeric.arrays.1.length*l.runDescriptor + result.numeric.arrays.2.length*l.depthDescriptor +
    l.fixed ≤ finishBytes l w
  rw [sizes.1,sizes.2]
  have keys := RouteStorage.owned_bound
    (show RouteStorage.Inside (visitPlan p) (visitPlan p) from ⟨le_rfl,le_rfl,le_rfl⟩) plans
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add peakBound fitted) (Nat.mul_le_mul_left _ keys)) _) _) _

open ResidentScratch (Budget antimirov size copied liveWords duplicate grouped formFrame)
open Residual (Certificate Tables Journal)
open MatchRelD1MirInit (EdgeKey antimirovInitial)
open MatchRelD3MemoWalk (FormMemo TermKey)
open MatchRelD3MirRawConstruct (inspectedMemo)
open MatchRelD3MirAntimirov (Config)
open RustPublicParsedMatch (sourceWord)

def allowance (l : Rates) (b : Budget) :=
  ResidualLifetime.payload .antimirov b l.word true false + finishBytes l (RouteStorage.plans b)

def accepts (l : Rates) (b : Budget) (available : Nat) : Bool :=
  decide (allowance l b ≤ available ∧ allowance l b < 2^63)

theorem accepts_iff {l : Rates} {b : Budget} {available : Nat} :
    accepts l b available = true ↔ allowance l b ≤ available ∧ allowance l b < 2^63 := by
  simp [accepts]

def resolverDemand (l : Rates) (hash : TermKey → UInt64) (g : NormalForm) (c : Scalar)
    (cut : Tables NormalForm TermKey Plan) :=
  ResidualLifetime.resident .antimirov cut + l.word *
    (liveWords true size copied cut + formFrame hash c g cut.memo 0)

structure Completion (l : Rates) (b : Budget) (hash : TermKey → UInt64) (g : NormalForm)
    (c : Scalar) (cut : Tables NormalForm TermKey Plan) (entries : List Reg) (available : Nat) where
  output : State Reg
  proven : Finish (grouped hash c g cut.memo) entries output l (RouteStorage.plans b)
  exactResult : readResult entries.length output =
    some ((inspectedMemo hash).resolve cut.memo g c).1.val
  allocation : ∃ last n peak, ResidualLifetime.DagVisitor.Walk MatchRelD3MirDag.empty
    ResidualLifetime.DagVisitor.zero (visitPlan (grouped hash c g cut.memo)) last n peak ∧
    n ≤ 2 * RouteStorage.plans b ∧
    let bytes := resolverDemand l hash g c cut +
      finishDemand l (grouped hash c g cut.memo) output peak
    bytes ≤ available ∧ bytes < 2^63

variable {input : String} {cfg : Config} {samples : MatchSource.Samples} {limit : Nat}
  {hash : TermKey → UInt64} {f g : NormalForm} {c : Scalar}
  {result : Residual.Result NormalForm FormMemo} {cut : Tables NormalForm TermKey Plan}

/-- The actual resolver output is obtained by the owned sort of its
visitor's survivors. The preflight covers the resident worker and
flatten demand together. Only the enumeration order is external to
the visitor result, through the iterator permutation contract. -/
theorem completion (l : Rates) (available : Nat) (entries : List Reg)
    (cert : Certificate .antimirov Residual.form Residual.edge (Residual.formRule hash)
      f input cfg samples limit result)
    (rows : (partialRows f input cfg.cap).Covers (Residual.tables result.live result.memo))
    (tail : Journal Residual.form Residual.edge hash cfg.cap cut (Residual.tables result.live result.memo))
    (present : g ∈ cut.states) (charged : c ∈ (sourceWord input).take result.live.generated)
    (iterator : entries.Perm (collected (grouped hash c g cut.memo)))
    (check : accepts l (antimirov f input cfg.cap) available = true) :
    Nonempty (Completion l (antimirov f input cfg.cap) hash g c cut entries available) := by
  have plan := RouteStorage.grouped_bound (c := c) cert tail present
  obtain ⟨room,width⟩ := accepts_iff.mp check
  have signed : finishBytes l (RouteStorage.plans (antimirov f input cfg.cap)) < 2^63 :=
    (Nat.le_add_left ..).trans_lt width
  obtain ⟨output,sorted⟩ := finish _ entries l _ iterator plan signed
  have shape := ResidentScratch.partial_shape_before cert tail
  have stack := ResidentScratch.partial_stack (cap := cfg.cap) (ResidentScratch.state_reachable cert tail present)
    (ResidentScratch.generated_member cert charged) hash cut.memo shape (Or.inl (Eq.refl 0))
  have main : resolverDemand l hash g c cut ≤
      ResidualLifetime.payload .antimirov (antimirov f input cfg.cap) l.word true false := by
    have keep := (ResidualLifetime.partial_allocations cert rows).stable cut tail l.word true false _ stack
    exact keep
  have returned := ResidentScratch.grouped_output hash cut.memo g c
  have aligned := sorted.outcome.trans (congrArg some returned.symm)
  obtain ⟨last,n,peak,walk,nsteps,scope⟩ := sorted.visitor
  have total := Nat.add_le_add main scope
  exact ⟨⟨output,sorted,aligned,last,n,peak,walk,nsteps,total.trans room,total.trans_lt width⟩⟩

open MatchOrient (mode orient send)
open MatchRelG3Domain (Receipt)
open MatchRelG3RawNfa (NativeConfig)
open MatchConfig (Job)
open RegexConfig (Selection)

variable {files : BuiltinPin.Files} {ext : RegexConfig.Error → String}
  {j : Job} {r : Receipt} {t : Public.Time} {native : NativeConfig} {sel : Selection}

/-- Specialize the budgeted completion to the chosen, orientation-aware
built-in Antimirov route. The routed worker supplies its own checked write
history, and the completion can use any cut of that history. -/
theorem routed_completion (l : Rates) (available : Nat)
    (detail : Builtin.Detail files ext j t native sel r)
    (domain : Public.Domain j.rs t native j.pattern j.subject)
    (selectedWorker : MatchOrient.worker sel.backend = .antimirov) :
    let direction := mode sel.orientation
    let s := send direction j.subject
    let expr := orient direction r.analysis.tree.expr
    let start := antimirovInitial (Reg.fromExpr expr) (Reg.fromExpr_normal expr)
    let request := native.request j.pattern j.subject
    let cfg := Anti.config request
    let b := antimirov start s cfg.cap
    accepts l b available = true →
    ∃ result,
      Certificate .antimirov Residual.form Residual.edge (Residual.formRule Builtin.hashes.partials)
        start s cfg t.worker (MatchRelD1MirCallKeyBudget.partialRouteCharge start s) result ∧
      MatchOrient.receive direction (Anti.raw t.worker expr s request) = r.analysis.raw ∧
      ∀ cut g c entries,
        Journal Residual.form Residual.edge Builtin.hashes.partials cfg.cap cut
          (Residual.tables result.live result.memo) →
        g ∈ cut.states → c ∈ (sourceWord s).take result.live.generated →
        entries.Perm (collected (grouped Builtin.hashes.partials c g cut.memo)) →
        Nonempty (Completion l b Builtin.hashes.partials g c cut entries available) := by
  dsimp only
  intro ready
  obtain ⟨result,cert,rows,answer⟩ := routed_partial_rows detail domain selectedWorker
  exact ⟨result,cert,answer,fun _ _ _ entries tail present charged iterator =>
    completion l available entries cert rows tail present charged iterator ready⟩

/-! The structural comparator holds one Reg frame while a child pair
is compared. The zip loop reuses its parent frame. Mismatched ranks or
vector lengths avoid that child recursion. Endpoint comparisons and
primitive iterator work are local service charges. -/
mutual
  def regFrames : Reg → Reg → Nat
    | .concat left, .concat right | .alt left, .alt right =>
      if left.length = right.length then 1 + zipFrames left right else 1
    | .star left, .star right => 1 + regFrames left right
    | _, _ => 1
  termination_by a _ => sizeOf a

  def zipFrames : List Reg → List Reg → Nat
    | a :: as, b :: bs =>
      let depth := regFrames a b
      if MatchRelD3MirOrder.execute capturedOrder a b = .eq then
        max depth (zipFrames as bs)
      else depth
    | _, _ => 0
  termination_by as _ => sizeOf as
end

mutual
  theorem reg_frames (a b : Reg) : regFrames a b ≤ Deep.words a := by
    cases a <;> cases b <;> simp only [regFrames]
    all_goals try exact ResidentScratch.positive _
    case concat.concat left right =>
      rw [(Deep.branch_words left).1]
      split
      · have seen := zip_frames left right
        omega
      · omega
    case alt.alt left right =>
      rw [(Deep.branch_words left).2]
      split
      · have seen := zip_frames left right
        omega
      · omega
    case star.star left right =>
      rw [ResidentScratch.star_words]
      have child := reg_frames left right
      omega
  termination_by sizeOf a

  theorem zip_frames (as bs : List Reg) : zipFrames as bs ≤ Deep.payload as := by
    cases as with
    | nil => cases bs <;> simp [zipFrames]
    | cons a as =>
      cases bs with
      | nil => simpa only [zipFrames] using Nat.zero_le (Deep.payload (a :: as))
      | cons b bs =>
        rw [zipFrames,Deep.payload_cons]
        have head := reg_frames a b
        split
        · have rest := zip_frames as bs
          exact max_le (head.trans (Nat.le_add_right ..)) (rest.trans (Nat.le_add_left ..))
        · exact head.trans (Nat.le_add_right ..)
  termination_by sizeOf as
end

/-- A comparison of actual survivor owners has a bounded Reg-frame
depth, with earlier unequal children omitting the later zip entries. -/
theorem comparator_frames {p : Plan} {entries : List Reg} {a b : Reg} {w : Nat}
    (iterator : entries.Perm (collected p)) (fits : planWords p ≤ w) (first : a ∈ entries) :
    regFrames a b ≤ RouteStorage.keyLimit w := by
  have member := (RustPartialDag.render_mem (visitPlan p).seen a).mp (iterator.mem_iff.mp first)
  have width := (RouteStorage.visitor_plan p).2.2 a member
  apply (reg_frames a b).trans (width.trans ?_)
  unfold RouteStorage.keyLimit
  omega

end RegexRel.SourceMatch.Resource.ResidualBudget
