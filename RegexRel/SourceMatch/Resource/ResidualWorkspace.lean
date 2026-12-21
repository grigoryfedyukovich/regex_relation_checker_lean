module

public import RegexRel.SourceMatch.Resource.ResidualCheck

/-! A workspace bound for the normal stable sort common to derivative
alternation and Antimirov flattening. The model distinguishes the selected
vacant backing slots from the reservation for the normal entry's inline
buffer. A heap request is charged only when the inline capacity is
insufficient. Comparator frames and the sort's inline reservation are
simultaneous. The worker's native parent frames, allocator metadata and
success, iterator implementation, and native library correspondence remain
outside this accounting model. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.ResidualWorkspace

open RustStableEntryWorkspace (requested stackCapacity selected)
open MatchRelD1MirResidualLayouts (regStride)
open RustDriftDriver (scaleBase)
open RustResidualAlgebra (Reg)
open Deep (words payload)
open ResidualBudget (scratchSlots regFrames)
open ResidualCheck (Rates Allowance Moving Iterations)
open ResidentScratch (Budget)
open RustAntimirovSearch (NormalForm)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelD3MirAntimirov (Config)
open MatchRelD1MirInit (antimirovInitial)
open RustParserRecursive (Parsed)
open RegexConfig (Selection)

def request (n : Nat) := requested n regStride

theorem request_mono {n m : Nat} (h : n ≤ m) : request n ≤ request m := by
  have half : n - n / 2 ≤ m - m / 2 := by omega
  exact max_le_max (max_le_max half (min_le_min_right _ h)) le_rfl

def heapBytes (n : Nat) :=
  if 20 < n ∧ stackCapacity regStride < request n then regStride * request n else 0

/-- Keeps room for the main stable entry's inline buffer on either
large branch. Insertion sorting does not enter that function. -/
def inlineBytes (n : Nat) := if 20 < n then 4096 else 0

def descriptorBytes (r : Rates) (n : Nat) :=
  if 20 < n then 66 * r.finish.runDescriptor + 66 * r.finish.depthDescriptor else 0

def sortStack (r : Rates) (n depth : Nat) :=
  inlineBytes n + descriptorBytes r n + r.compareFrame * depth

theorem heap_mono {n m : Nat} (h : n ≤ m) : heapBytes n ≤ heapBytes m := by
  unfold heapBytes
  split
  next active =>
    rw [ite_eq_left ⟨active.1.trans_le h,active.2.trans_le (request_mono h)⟩]
    exact Nat.mul_le_mul_left _ (request_mono h)
  next => exact Nat.zero_le _

theorem stack_mono (r : Rates) {n m k d : Nat} (h : n ≤ m) (depth : k ≤ d) :
    sortStack r n k ≤ sortStack r m d := by
  have inline : inlineBytes n ≤ inlineBytes m := by
    unfold inlineBytes
    split
    next active => rw [ite_eq_left (active.trans_le h)]
    next => exact Nat.zero_le _
  have descriptors : descriptorBytes r n ≤ descriptorBytes r m := by
    unfold descriptorBytes
    split
    next active => rw [ite_eq_left (active.trans_le h)]
    next => exact Nat.zero_le _
  exact Nat.add_le_add (Nat.add_le_add inline descriptors) (Nat.mul_le_mul_left _ depth)

/-- The two charges cover exactly the selected heap slots plus at least
the inline slots. The inline reserve continues to be charged on a heap
branch, where its slots are unused. -/
theorem backing (n : Nat) :
    regStride * scratchSlots n ≤ inlineBytes n + heapBytes n := by
  unfold scratchSlots heapBytes inlineBytes request
  by_cases small : n ≤ 20
  · simp [small,Nat.not_lt_of_ge small]
  · have large := Nat.lt_of_not_ge small
    simp only [small,large,true_and,ite_false,ite_true]
    unfold selected
    by_cases fits : requested n regStride ≤ stackCapacity regStride
    · rw [ite_eq_left fits,ite_eq_right (Nat.not_lt_of_ge fits)]
      decide
    · rw [ite_eq_right fits,ite_eq_left (Nat.lt_of_not_ge fits)]
      exact Nat.le_add_left ..

theorem stack_boundaries :
    (heapBytes 20,inlineBytes 20) = (0,0) ∧
    (heapBytes 21,inlineBytes 21) = (0,4096) ∧
    (heapBytes 512,inlineBytes 512) = (0,4096) ∧
    (heapBytes 513,inlineBytes 513) = (4104,4096) := by decide

private theorem length_payload (entries : List Reg) : entries.length ≤ payload entries := by
  induction entries with
  | nil => exact Nat.zero_le _
  | cons k ks ih =>
    have first := ResidentScratch.positive k
    rw [Deep.payload_cons,List.length_cons]
    omega

open RustResidualFrontier (derive nullable)
open MatchRelD2MirDerivative (callKeys normal_call_smaller recursiveMemoWithConstructs)
open MatchRelD3MirOrder (capturedOrder sortSurvivors)

-- These are the alternation sites of the recursive derivative frame.
-- A hit may skip its site entirely.
def altWindows (c : Scalar) : Reg → List (List Reg)
  | .concat (head :: rest) =>
    if nullable head then
      let tail := Reg.mkConcat rest
      [[Reg.mkConcat [derive c head,tail],derive c tail]]
    else []
  | .alt xs => [xs.map (derive c)]
  | _ => []

theorem alt_windows_sub {c : Scalar} {k : Reg} {xs : List Reg} (member : xs ∈ altWindows c k) :
    xs ∈ ResidentScratch.windows c k := by
  cases k with
  | concat parts =>
    cases parts with
    | nil => simp [altWindows] at member
    | cons head tail =>
      by_cases test : nullable head
      · simp [altWindows,test] at member
        simp [ResidentScratch.windows,test,member]
      · simp [altWindows,test] at member
  | alt xs => exact member
  | null | eps | atom | star => simp [altWindows] at member

/-- A sort site uses the actual child results of the decoded miss frame.
Memo hits at those child calls leave the operand values unchanged. -/
theorem derivative_construct_at_window {Table : Type} (control : MatchRelD2MirDerivative.Control)
    (calls : MatchRelD2MemoWalk.PrivateMemo RustResidualMatch.brzozowski Table)
    (memo : Table) (valid : calls.Valid memo)
    {c : Scalar} {key : Reg} {entries : List Reg} (site : entries ∈ altWindows c key) :
    (MatchRelD2MirDerivative.computeWithConstructs control calls memo key c).1 = Reg.mkAlt entries := by
  cases key with
  | alt parts =>
    have children := (MatchRelD2MirDerivative.collect_exact calls c parts memo valid).1
    simp only [altWindows,List.mem_singleton] at site
    simp only [MatchRelD2MirDerivative.computeWithConstructs,children,
      MatchRelD1MirConstruct.modeled_alt_exact,site]
  | concat parts =>
    cases parts with
    | nil => simp [altWindows] at site
    | cons head tail =>
      by_cases active : nullable head = true
      · have first := calls.exact memo head c valid
        have second := calls.exact (calls.resolve memo head c).2 (Reg.mkConcat tail) c first.2
        simp only [altWindows,active,ite_true,List.mem_singleton] at site
        simp only [MatchRelD2MirDerivative.computeWithConstructs,
          MatchRelD2MirDerivative.suffix_construct_exact,MatchRelD1MirConstruct.captured_concat_exact,
          active,ite_true,MatchRelD1MirConstruct.modeled_alt_exact,site]
        rw [first.1,second.1]
        rfl
      · simp [altWindows,active] at site
  | null | eps | atom | star => simp [altWindows] at site

/-- A potential frame below the selected resolver, following the child
operands from its decoded constructor branches. The same bound covers
every subset of frames reached after private memo hits. -/
inductive FrameBelow (root : Reg) : Reg → Prop
  | first : FrameBelow root root
  | child {parent next : Reg} : FrameBelow root parent → next ∈ callKeys parent → FrameBelow root next

theorem frame_below {root key : Reg} (normal : root.Normal) (frame : FrameBelow root key) :
    key.Normal ∧ words key ≤ words root := by
  induction frame with
  | first => exact ⟨normal,le_rfl⟩
  | child prior child ih =>
    exact ⟨(normal_call_smaller ih.1 child).1,
      ((ResidentScratch.child_width _).2 _ child).le.trans ih.2⟩

def derivativeWidth (b : Budget) := 5 * b.key * b.key

theorem derivative_window {b : Budget} {root key : Reg} {c : Scalar} {parts entries : List Reg}
    (small : words root ≤ b.key) (normal : root.Normal) (frame : FrameBelow root key)
    (site : parts ∈ altWindows c key) (iterator : entries.Perm (Reg.canonicalAlt parts)) :
    entries.length ≤ derivativeWidth b ∧
      ∀ left ∈ entries, words left ≤ derivativeWidth b := by
  obtain ⟨valid,smaller⟩ := frame_below normal frame
  have partsFit := (ResidentScratch.derivation_width c key valid).2 parts (alt_windows_sub site)
  have width := (Nat.mul_le_mul
    (Nat.mul_le_mul_left 5 (smaller.trans small)) (smaller.trans small))
  have total := (Deep.canonical_alt parts).trans (partsFit.trans width)
  exact ⟨iterator.length_eq.le.trans ((length_payload _).trans total),
    fun left member => (Deep.member_words (iterator.mem_iff.mp member)).trans total⟩

theorem canonical_sort {parts entries : List Reg} (iterator : entries.Perm (Reg.canonicalAlt parts)) :
    sortSurvivors capturedOrder entries = Reg.canonicalAlt parts := by
  have order : (fun a b => MatchRelD3MirOrder.execute capturedOrder a b != .gt) = Reg.ordered :=
    funext fun a => funext fun b => MatchRelD3MirOrder.captured_comparator_ordered a b
  unfold sortSurvivors
  rw [order]
  apply RustResidualCache.sorted_unique
  · exact (List.mergeSort_perm _ _).nodup_iff.mpr
      (iterator.nodup_iff.mpr (Reg.canonicalAlt_nodup parts))
  · exact Reg.canonicalAlt_nodup parts
  · exact List.pairwise_mergeSort Reg.ordered_trans Reg.ordered_total _
  · exact Reg.canonicalAlt_sorted parts
  · intro k
    exact (List.mergeSort_perm _ _).mem_iff.trans iterator.mem_iff

private theorem flat_no_null (parts : List Reg) (ok : ∀ x ∈ parts, Reg.Normal x) :
    .null ∉ Reg.flattenAlt parts := by
  induction parts with
  | nil => simp [Reg.flattenAlt]
  | cons part rest ih =>
    have tail := ih (fun k hk => ok k (List.mem_cons_of_mem _ hk))
    have head := ok part List.mem_cons_self
    cases part with
    | alt branches =>
      cases head with
      | alt _ _ _ _ items =>
        simp only [Reg.flattenAlt,List.mem_append,not_or]
        exact ⟨fun h => items .null h,tail⟩
    | null | eps | atom | concat | star => simp [Reg.flattenAlt,tail]

theorem alt_window_normal {c : Scalar} {key : Reg} {parts : List Reg}
    (normal : key.Normal) (site : parts ∈ altWindows c key) :
    ∀ x ∈ parts, Reg.Normal x := by
  have der (k : Reg) (valid : k.Normal) : (derive c k).Normal :=
    RustResidualFrontier.derive_normal (fun xs => Reg.label xs c) k valid
  cases key with
  | concat ks =>
    cases ks with
    | nil => simp [altWindows] at site
    | cons k ks =>
      cases normal with
      | concat count good items =>
        have head := good k List.mem_cons_self
        have tail := Reg.mkConcat_normal ks (fun x h => good x (List.mem_cons_of_mem _ h))
        by_cases nullableHead : nullable k = true
        · simp [altWindows,nullableHead] at site
          subst parts
          intro x h
          simp only [List.mem_cons,List.not_mem_nil,or_false] at h
          rcases h with rfl | rfl
          · apply Reg.mkConcat_normal
            intro x hx
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
            rcases hx with rfl | rfl
            · exact der k head
            · exact tail
          · exact der _ tail
        · simp [altWindows,nullableHead] at site
  | alt ks =>
    cases normal with
    | alt _ _ _ good _ =>
      simp only [altWindows,List.mem_singleton] at site
      subst parts
      intro x member
      obtain ⟨k,h,rfl⟩ := List.mem_map.mp member
      exact der _ (good k h)
  | null | eps | atom | star => simp [altWindows] at site

theorem derivative_sort {parts entries : List Reg}
    (normal : ∀ x ∈ parts, Reg.Normal x) (iterator : entries.Perm (Reg.canonicalAlt parts)) (scale : entries.length < scaleBase) :
    ∃ state, ResidualBudget.sortOwned entries = some state ∧
      ResidualBudget.readResult entries.length state = some (Reg.canonicalAlt parts) ∧
      RustOwnedEagerFallback.VacantScratch (ResidualBudget.window entries.length) state.buffer ∧
      regStride * state.buffer.scratch.length ≤ inlineBytes entries.length + heapBytes entries.length := by
  have unique := iterator.nodup_iff.mpr (Reg.canonicalAlt_nodup parts)
  have noNull : .null ∉ entries := fun h =>
    flat_no_null parts normal ((Reg.canonicalAlt_mem _ _).mp (iterator.mem_iff.mp h))
  obtain ⟨state,ran,out,_,frame,vacant,_⟩ := ResidualBudget.owned_sort entries unique noNull scale
  refine ⟨state,ran,out.trans (congrArg some (canonical_sort iterator)),vacant,?_⟩
  rw [frame.2.1]
  simpa only [ResidualBudget.inputBuffer,RustOwnedStorage.Buffer.ofList,List.length_replicate]
    using backing entries.length

def derivativePlan (r : Rates) (native : NativeConfig) (pattern : String) (cfg : Config)
    (subject : String) (start : Reg) : Allowance :=
  let b := ResidentScratch.derivative start subject cfg.cap
  let n := derivativeWidth b
  let base := ResidualCheck.derivativePlan r native pattern cfg subject start
  ⟨base.worker + heapBytes n,base.parser,sortStack r n n⟩

def partialPlan (r : Rates) (native : NativeConfig) (pattern : String) (cfg : Config)
    (subject : String) (start : NormalForm) : Allowance :=
  let b := ResidentScratch.antimirov start subject cfg.cap
  let w := RouteStorage.plans b
  let base := ResidualCheck.partialPlan r native pattern cfg subject start
  ⟨base.worker,base.parser,sortStack r (2*w) (RouteStorage.keyLimit w)⟩

open MatchOrient (mode orient send)

def selectedPlan (r : Rates) (native : NativeConfig) (sel : Selection)
    (pattern subject : String) (tree : Parsed) : Option Allowance :=
  let direction := mode sel.orientation
  let expr := orient direction tree.expr
  let key := Reg.fromExpr expr
  let s := send direction subject
  let cfg := Anti.config (native.request pattern subject)
  match MatchOrient.worker sel.backend with
  | .nfa => none
  | .derivative => some (derivativePlan r native pattern cfg s key)
  | .antimirov => some (partialPlan r native pattern cfg s (antimirovInitial key (Reg.fromExpr_normal expr)))

def estimate (r : Rates) (native : NativeConfig) (sel : Selection) (pattern subject : String) :
    Except Refusal (Option Allowance) :=
  (prepare native pattern subject).map (selectedPlan r native sel pattern subject)

def precheck (r : Rates) (native : NativeConfig) (sel : Selection)
    (pattern subject : String) (available stack : Nat) : Bool :=
  match estimate r native sel pattern subject with
  | .ok (some budget) => budget.fits available stack
  | _ => false

theorem prechecked {r : Rates} {native : NativeConfig} {sel : Selection}
    {pattern subject : String} {available stack : Nat} :
    precheck r native sel pattern subject available stack = true ↔
      ∃ tree a, prepare native pattern subject = .ok tree ∧
        selectedPlan r native sel pattern subject tree = some a ∧ a.fits available stack = true := by
  unfold precheck estimate
  cases read : prepare native pattern subject with
  | error reason => simp [Except.map]
  | ok tree => cases choose : selectedPlan r native sel pattern subject tree <;> simp [Except.map,choose]


theorem scale_of_heap {n : Nat} (fits : heapBytes n < 2^63) : n < scaleBase := by
  have half := RustStableEntryWorkspace.request_covers_half n regStride
  change n - n/2 ≤ request n at half
  unfold heapBytes at fits
  split at fits
  next large =>
    rw [show regStride = 8 by rfl] at fits
    unfold scaleBase
    omega
  next small =>
    have slots : stackCapacity regStride = 512 := rfl
    rw [slots] at small
    unfold scaleBase
    omega

open Residual (Certificate Journal Tables)
open MatchRelD2Steps (Memo MemoKey)
open MatchRelD3MemoWalk (TermKey FormMemo)
open MatchRelD3MirRawConstruct (inspectedMemo)
open RustAntimirovSearch (Plan)
open ResidentScratch (grouped)

def DerivativeWork (r : Rates) (heap stack : Nat) (hash : MemoKey → UInt64)
    (key : Reg) (c : Scalar) (table : Tables Reg MemoKey Reg) : Prop :=
  ResidualCheck.DerivativeWork r heap hash key c table ∧
  ∀ current, FrameBelow key current → ∀ parts ∈ altWindows c current,
    ∀ owners, owners.Perm (Reg.canonicalAlt parts) →
    (∃ state, ResidualBudget.sortOwned owners = some state ∧
      ResidualBudget.readResult owners.length state = some (Reg.canonicalAlt parts) ∧
      RustOwnedEagerFallback.VacantScratch (ResidualBudget.window owners.length) state.buffer ∧
      regStride * state.buffer.scratch.length ≤ inlineBytes owners.length + heapBytes owners.length) ∧
    ResidualCheck.DerivativeWork r (heap - heapBytes owners.length) hash key c table ∧
    ∀ left ∈ owners, ∀ right ∈ owners,
      sortStack r owners.length (regFrames left right) ≤ stack

def PartialWork (r : Rates) (b : Budget) (heap stack : Nat) (hash : TermKey → UInt64)
    (key : NormalForm) (c : Scalar) (table : Tables NormalForm TermKey Plan) : Prop :=
  ∀ owners, owners.Perm (ResidualBudget.collected (grouped hash c key table.memo)) →
    ∃ finish : ResidualBudget.Completion r.finish b hash key c table owners heap,
      regStride * finish.output.buffer.scratch.length ≤ inlineBytes owners.length + heapBytes owners.length ∧
      ∀ left ∈ owners, ∀ right ∈ owners,
        sortStack r owners.length (regFrames left right) ≤ stack

variable {input : String} {cfg : Config} {samples : MatchSource.Samples} {limit : Nat}

theorem derivative_iterations {hash : MemoKey → UInt64} {start : Reg} {result : Residual.Result Reg Memo}
    (cert : Certificate .brzozowski Residual.reg Residual.edge (Residual.derivativeRule hash)
      start input cfg samples limit result)
    (rows : (derivativeRows start input cfg.cap).Covers (Residual.tables result.live result.memo))
    (r : Rates) (heap stack : Nat)
    (room : ResidualLifetime.payload .brzozowski (ResidentScratch.derivative start input cfg.cap)
        r.finish.word true false + heapBytes (derivativeWidth (ResidentScratch.derivative start input cfg.cap)) ≤ heap)
    (signed : heap < 2^63)
    (localStack : sortStack r (derivativeWidth (ResidentScratch.derivative start input cfg.cap))
      (derivativeWidth (ResidentScratch.derivative start input cfg.cap)) ≤ stack) :
    let b := ResidentScratch.derivative start input cfg.cap
    Moving .brzozowski Residual.reg Residual.edge hash cfg.cap (Residual.tables result.live result.memo)
      words Deep.owned b r.finish.word heap ∧
    Iterations .brzozowski Residual.reg Residual.edge (recursiveMemoWithConstructs hash)
      (Residual.derivativeRule hash) cfg.cap start input result (DerivativeWork r heap stack hash) := by
  let b := ResidentScratch.derivative start input cfg.cap
  let base := ResidualLifetime.payload .brzozowski b r.finish.word true false
  have scale := scale_of_heap ((Nat.le_add_left (heapBytes (derivativeWidth b)) base).trans_lt
    (room.trans_lt signed))
  refine ⟨?_,?_⟩
  · intro before after write tail
    exact (ResidualCheck.moving_bound (ResidualLifetime.derivative_allocations cert rows)
      r.finish.word before after write tail).trans ((Nat.le_add_right ..).trans room)
  · apply ResidualCheck.actual_iterations cert (Residual.derivative_writes hash)
    intro table key c tail present _
    have keep : ResidualCheck.DerivativeWork r base hash key c table :=
      ResidualLifetime.derivative_call cert rows tail present c r.finish.word true false
    refine ⟨?_,?_⟩
    · exact Nat.le_trans keep ((Nat.le_add_right ..).trans room)
    intro current descent parts site entries order
    have normal := cert.last.keys key ((ResidentScratch.writes_keep tail).1.subset present)
    have keySize : words key ≤ b.key :=
      ideal_key_bound _ _ _ _ (ResidentScratch.state_reachable cert tail present)
    obtain ⟨sized,each⟩ := derivative_window keySize normal descent site order
    have together := (Nat.add_le_add_right (heap_mono sized) base).trans
      (show heapBytes (derivativeWidth b) + base ≤ heap by simpa [Nat.add_comm] using room)
    refine ⟨derivative_sort (alt_window_normal (frame_below normal descent).1 site) order
      (sized.trans_lt scale),?_,?_⟩
    · unfold ResidualCheck.DerivativeWork at *
      omega
    · intro left member right _
      exact (stack_mono r sized ((ResidualBudget.reg_frames left right).trans (each left member))).trans localStack

open RustPublicParsedMatch (sourceWord)

theorem partial_iterations {hash : TermKey → UInt64} {start : NormalForm}
    {result : Residual.Result NormalForm FormMemo}
    (cert : Certificate .antimirov Residual.form Residual.edge (Residual.formRule hash)
      start input cfg samples limit result)
    (rows : (partialRows start input cfg.cap).Covers (Residual.tables result.live result.memo))
    (r : Rates) (heap stack : Nat)
    (room : ResidualBudget.accepts r.finish (ResidentScratch.antimirov start input cfg.cap) heap = true)
    (localStack : sortStack r (2 * RouteStorage.plans (ResidentScratch.antimirov start input cfg.cap))
      (RouteStorage.keyLimit (RouteStorage.plans (ResidentScratch.antimirov start input cfg.cap))) ≤ stack) :
    let b := ResidentScratch.antimirov start input cfg.cap
    Moving .antimirov Residual.form Residual.edge hash cfg.cap (Residual.tables result.live result.memo)
      ResidentScratch.size ResidentScratch.copied b r.finish.word heap ∧
    Iterations .antimirov Residual.form Residual.edge (inspectedMemo hash)
      (Residual.formRule hash) cfg.cap start input result (PartialWork r b heap stack hash) := by
  let b := ResidentScratch.antimirov start input cfg.cap
  refine ⟨?_,?_⟩
  · intro before after write tail
    exact (ResidualCheck.moving_bound (ResidualLifetime.partial_allocations cert rows)
      r.finish.word before after write tail).trans
      ((Nat.le_add_right ..).trans (ResidualBudget.accepts_iff.mp room).1)
  · apply ResidualCheck.actual_iterations cert (Residual.form_writes hash)
    intro table key c tail present charged owners order
    obtain ⟨finish⟩ := ResidualBudget.completion r.finish heap owners cert rows tail present charged order room
    refine ⟨finish,?_,?_⟩
    · rw [finish.proven.frame.2.1]
      simpa only [ResidualBudget.inputBuffer,RustOwnedStorage.Buffer.ofList,List.length_replicate]
        using backing owners.length
    · intro left member right _
      have depth := ResidualBudget.comparator_frames (b := right) order
        (RouteStorage.grouped_bound (c := c) cert tail present) member
      exact (stack_mono r finish.proven.width depth).trans localStack

open MatchRelG3Domain (Receipt)
open MatchConfig (Job)
open MatchRelD1MirCallKeyBudget (derivativeRouteCharge partialRouteCharge)

def Certified (r : Rates) (a : Allowance) (j : Job) (clock : Public.Time)
    (native : NativeConfig) (sel : Selection) (receipt : Receipt) : Prop :=
  let direction := mode sel.orientation
  let subject := send direction j.subject
  let expr := orient direction receipt.analysis.tree.expr
  let key := Reg.fromExpr expr
  let req := native.request j.pattern j.subject
  let cfg := Anti.config req
  match MatchOrient.worker sel.backend with
  | .nfa => False
  | .derivative =>
    let b := ResidentScratch.derivative key subject cfg.cap
    let h := Builtin.hashes.derivative
    ∃ result,
      Certificate .brzozowski Residual.reg Residual.edge (Residual.derivativeRule h)
        key subject cfg clock.worker (derivativeRouteCharge key subject) result ∧
      MatchOrient.receive direction (Brzo.answer clock.worker expr subject req) = receipt.analysis.raw ∧
      Moving .brzozowski Residual.reg Residual.edge h cfg.cap (Residual.tables result.live result.memo)
        words Deep.owned b r.finish.word a.worker ∧
      Iterations .brzozowski Residual.reg Residual.edge (recursiveMemoWithConstructs h)
        (Residual.derivativeRule h) cfg.cap key subject result (DerivativeWork r a.worker a.stack h)
  | .antimirov =>
    let start := antimirovInitial key (Reg.fromExpr_normal expr)
    let b := ResidentScratch.antimirov start subject cfg.cap
    let h := Builtin.hashes.partials
    ∃ result,
      Certificate .antimirov Residual.form Residual.edge (Residual.formRule h)
        start subject cfg clock.worker (partialRouteCharge start subject) result ∧
      MatchOrient.receive direction (Anti.raw clock.worker expr subject req) = receipt.analysis.raw ∧
      Moving .antimirov Residual.form Residual.edge h cfg.cap (Residual.tables result.live result.memo)
        ResidentScratch.size ResidentScratch.copied b r.finish.word a.worker ∧
      Iterations .antimirov Residual.form Residual.edge (inspectedMemo h)
        (Residual.formRule h) cfg.cap start subject result (PartialWork r b a.worker a.stack h)

/-- The input price covers modeled relocation and the simultaneous sort
reserve and callback frames at each charged resolver invocation. The
same routed certificate identifies the public answer. -/
theorem checked {files : BuiltinPin.Files} {ext : RegexConfig.Error → String}
    {j : Job} {clock : Public.Time} {native : NativeConfig} {sel : Selection} {receipt : Receipt}
    (detail : Builtin.Detail files ext j clock native sel receipt)
    (domain : Public.Domain j.rs clock native j.pattern j.subject)
    {r : Rates} {available stack : Nat}
    (admittedGuard : precheck r native sel j.pattern j.subject available stack = true) :
    ∃ a, estimate r native sel j.pattern j.subject = .ok (some a) ∧
      a.worker ≤ available ∧ a.worker < 2^63 ∧ a.stack ≤ stack ∧ a.stack < 2^63 ∧
      (ParserLifetime.measure native.policy j.pattern).result = .ok receipt.analysis.tree ∧
      a.parser = ParserLifetime.need r.parser native.policy j.pattern ∧
      Certified r a j clock native sel receipt := by
  obtain ⟨tree,a,prepared,priced,fit⟩ := prechecked.mp admittedGuard
  have read := (prepare_ok.mp prepared).2.1
  have same := Except.ok.inj (detail.ideal.1.symm.trans read)
  subst tree
  have limits := ResidualCheck.fits_iff.mp fit
  refine ⟨a,?_,limits.1,limits.2.1,limits.2.2.1,limits.2.2.2,
    (ParserLifetime.measure_result _ _).trans read,?_,?_⟩
  · simp only [estimate,prepared,Except.map,priced]
  · unfold selectedPlan at priced
    cases use : MatchOrient.worker sel.backend <;> simp [use,Option.some.injEq] at priced
    all_goals rw [← priced]; rfl
  · unfold Certified selectedPlan at *
    dsimp only at priced ⊢
    cases use : MatchOrient.worker sel.backend with
    | nfa => simp [use] at priced
    | derivative =>
      rw [use,Option.some.injEq] at priced
      subst a
      obtain ⟨result,cert,rows,answer⟩ := routed_derivative_rows detail domain use
      obtain ⟨move,steps⟩ := derivative_iterations cert rows r _ _ le_rfl limits.2.1 (le_max_right _ _)
      exact ⟨result,cert,answer,move,steps⟩
    | antimirov =>
      rw [use,Option.some.injEq] at priced
      subst a
      obtain ⟨result,cert,rows,answer⟩ := routed_partial_rows detail domain use
      have room : ResidualBudget.accepts r.finish _ _ = true :=
        ResidualBudget.accepts_iff.mpr ⟨le_rfl,limits.2.1⟩
      obtain ⟨move,steps⟩ := partial_iterations cert rows r _ _ room (le_max_right _ _)
      exact ⟨result,cert,answer,move,steps⟩

end RegexRel.SourceMatch.Resource.ResidualWorkspace
