module

public import RegexRel.SourceRelation.Checked.ReserveTrace
public import RegexRel.SourceRelation.Checked.BudgetedHeaders

/-! Allocation counts for a structured alternative to the byte-partition
tariff. A phase has a fixed inventory of vector owners. Each active owner
can be charged independently, including overlap while relocating. The
original arbitrary-partition theorem is retained for other libraries.

The bounds below model parser, graph, search and rendering allocations.
File parsing services, tracking the checker itself, allocator availability
and target calibration remain outside this tariff. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.PhaseBudget

open SourceMatch RelationEvidence
open RegexAbsenceCertificate (Prepared)
open RegexScalarCodec (QueryInput)
open RelationModel (Request)
open NativeStorage (policy)
open OutputStorage (Fees charged tax)
open RustNfaArena (Arena ArenaWF Resources edgeCount)
open SourceMatch.Resource (ParserPayload MovingBuffer scalarSlots)
open MatchRelC1ReverseSeed (stateBytes transitionBytes intervalBytes usizeBytes)
open MatchRelC1NfaResource (requestCeiling)
open BudgetedHeaders (Limit hold)
open RouteEnvelope (env)
open HeaderRoute (Launch)
open MatchRelG3CliEndpoint (Format wordMax)

set_option maxHeartbeats 2600000
set_option maxRecDepth 12288

def double (stride : Nat) (buf : MovingBuffer) := [stride*buf.old,stride*buf.current]

def columns (stride : Nat) (xs : List MovingBuffer) := xs.flatMap (double stride)

theorem columns_count (stride : Nat) (xs : List MovingBuffer) :
    (columns stride xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (double stride a ++ columns stride xs).length = _
    rw [List.length_append,ih,List.length_cons]
    change 2 + _ = _
    omega

theorem columns_payload (stride : Nat) (xs : List MovingBuffer) :
    (columns stride xs).sum = (xs.map fun b => b.bytes stride).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (double stride a ++ columns stride xs).sum = _
    rw [List.sum_append,ih]
    simp [double,MovingBuffer.bytes]

def parserCells (p : ParserPayload) :=
  double 16 p.index ++ columns 48 p.pending ++ columns 48 p.ast ++
    columns 8 p.labels ++ List.replicate p.boxes 48

def parserCount (n : Nat) := 2 + 2*(4*(n+1)) + 2*(n+2) + 2*(n+2) + (n+2)

theorem parser_payload (p : ParserPayload) : (parserCells p).sum = p.bytes := by
  simp only [parserCells,List.sum_append,columns_payload,ParserPayload.bytes]
  simp [double,MovingBuffer.bytes,List.sum_replicate,Nat.mul_comm]

theorem parser_slots {n : Nat} {p : ParserPayload} (h : p.Fits n) :
    (parserCells p).length ≤ parserCount n := by
  obtain ⟨_,a,b,c,d,_⟩ := h
  simp only [parserCells,List.length_append,columns_count,List.length_replicate,parserCount]
  change 2 + _ + _ + _ + _ ≤ _
  omega

/-- Reserve the full vector capacity for each state and both outgoing
vectors, with one additional allocation per transition label. -/
def rowCells (s : RustNfaArena.State) : List Nat :=
  usizeBytes * requestCeiling 4 s.epsilon.length ::
    transitionBytes * requestCeiling 4 s.transitions.length ::
    s.transitions.map (fun t => intervalBytes * t.label.val.length)

def arenaCells (a : Arena) :=
  stateBytes * requestCeiling 4 a.length :: a.flatMap rowCells

def arenaCount (r : Resources) := 1 + 2*r.stateSlots + r.edgeSlots

theorem graph_payload (a : Arena) : (arenaCells a).sum = Build.payload a := by
  suffices eq : (a.flatMap rowCells).sum = (a.map Build.rowBytes).sum by
    rw [arenaCells,List.sum_cons,eq]; rfl
  induction a with
  | nil => rfl
  | cons s a ih =>
    rw [List.flatMap_cons,List.sum_append,ih,List.map_cons,List.sum_cons]
    simp [Build.rowBytes,Build.labelBytes,rowCells,Nat.add_assoc]

theorem graph_slots {r : Resources} {a : Arena} (wf : ArenaWF r a) :
    (arenaCells a).length ≤ arenaCount r := by
  have bound (u : Arena) : (u.flatMap rowCells).length ≤ 2*u.length + edgeCount u := by
    induction u with
    | nil => simp
    | cons s a ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,MatchSource.count_cons]
      simp only [rowCells,List.length_cons,List.length_map]
      omega
  have states := wf.stateSlots
  have edges := wf.edgeSlots
  rw [arenaCells,List.length_cons,arenaCount]
  have := bound a
  omega

theorem relocation_slots {r : Resources} {a b : Arena} (before : ArenaWF r a) (next : ArenaWF r b)
    (temporary : Nat) :
    (arenaCells a ++ arenaCells b ++ [temporary]).length ≤ 2 * arenaCount r + 1 := by
  have := graph_slots before
  have := graph_slots next
  simp only [List.length_append,List.length_singleton]
  omega

/-- A single allocation group represents one side or a pair of independently
owned backing vectors. A missing vector contributes no block. -/
inductive Parts : List Nat → List Nat → Prop
  | nil : Parts [] []
  | cons {k ks xs ys} (bytes : List.sum xs = k) (count : xs.length ≤ 2)
      (rest : Parts ks ys) : Parts (k :: ks) (xs ++ ys)

theorem split_keys {keys xs : List Nat} (h : Parts keys xs) :
    xs.sum = keys.sum ∧ xs.length ≤ 2*keys.length := by
  induction h with
  | nil => exact ⟨rfl, Nat.zero_le _⟩
  | cons bytes count _ ih =>
    rw [List.sum_append,List.length_append,List.sum_cons,List.length_cons,bytes,ih.1]
    exact ⟨rfl,by omega⟩

def fixed (q : RustSearchMachine.Query) (c : NativeStorage.Cut) :=
  let a := c.rows
  let b := NativeStorage.binary q
  [(NativeTarget.node b).bytes * a.nodes,NativeTarget.tableBytes b a.keys c.padding,
    NativeTarget.word.bytes * a.fifo,(NativeTarget.node b).bytes * a.oldNodes,
    NativeTarget.tableBytes b a.oldKeys c.oldPadding,NativeTarget.word.bytes * a.oldFifo,
    NativeTarget.word.bytes*c.priorReferences,NativeTarget.word.bytes*c.references,
    4*c.priorBounds,4*c.bounds,4*c.priorLetters,4*c.letters]

def scanCount (cap : Nat) := 4*cap+32

/-- Table and iterator pairs take at most twelve blocks. The six subset
vectors and two bitmaps in the workspace may each hold old and new storage.
The remaining owners comprise the live keys and at most two local copies. -/
theorem scan_cells {q : RustSearchMachine.Query} {cap : Nat}
    {c : NativeStorage.Cut} {keys scratch : List Nat}
    (split : Parts c.allocations keys) (count : c.allocations.length ≤ 2*cap+2)
    (bytes : scratch.sum ≤ c.workspace) (slots : scratch.length ≤ 16) :
    (fixed q c ++ keys ++ scratch).sum ≤ c.payload q ∧
    (fixed q c ++ keys ++ scratch).length ≤ scanCount cap := by
  obtain ⟨h,k⟩ := split_keys split
  simp only [List.sum_append,List.length_append,h,NativeStorage.Cut.payload,NativeStorage.allocated,
    fixed,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,scanCount]
  constructor <;> omega

theorem normal_count {q : RustSearchMachine.Query} {cap : Nat} {p : RustSearchMachine.Profile q}
    {s : RustSearchInit.State q} (ready : RustSearchExpand.Ready p cap s)
    (tmp : ReserveTrace.Local q) (few : tmp.length ≤ 2) :
    (ReserveTrace.owners s.store tmp).length ≤ 2*cap+2 := by
  have nodes : s.store.nodes.length ≤ cap := ready.store.nodesFit
  rw [ReserveTrace.count,ready.counts]
  omega

open RustSearchMachine (Query Key Valid Profile stateCount)
open RustSearchStorage (Store allocatedKeys)
open ReserveTrace (Local cells keyBytes column owners project Move copies held)
open RegexRel.SourceRelation.Resource.LiveStorage (stepWorkspace subsetPayload Growth)

theorem Parts.append {a b xs ys : List Nat} (h : Parts a xs) (k : Parts b ys) :
    Parts (a ++ b) (xs ++ ys) := by
  induction h with
  | nil => exact k
  | cons sum count _ ih =>
    rw [List.cons_append,List.append_assoc]
    exact Parts.cons sum count ih

def backing (cloned : Bool) : (g : Query) → Key g → List Nat
  | .single _, s => [NativeTarget.word.bytes * cells cloned s.length]
  | .product .., (a,b) =>
    [NativeTarget.word.bytes * cells cloned a.length, NativeTarget.word.bytes * cells cloned b.length]

theorem backing_cons {ks xs : List Nat} {g : Query} (c : Bool) (k : Key g) (rest : Parts ks xs) :
    Parts (keyBytes c g k :: ks) (backing c g k ++ xs) := by
  apply Parts.cons _ _ rest
  · cases g <;> simp [backing,keyBytes]
  · cases g <;> simp [backing]

def columnCells (c : Bool) (g : Query) : List (Key g) → List Nat
  | [] => []
  | first :: rest => backing c g first ++ rest.flatMap (backing (!c) g)

theorem column_split (c : Bool) (g : Query) (ks : List (Key g)) :
    Parts (column c g ks) (columnCells c g ks) := by
  cases ks with
  | nil => exact .nil
  | cons k tail =>
    apply backing_cons
    induction tail with
    | nil => exact .nil
    | cons k ks ih => exact backing_cons _ k ih

def keyCells {g : Query} (s : Store g) (tmp : Local g) :=
  columnCells true g (allocatedKeys s) ++ columnCells false g s.visited ++
  tmp.flatMap fun k => backing k.1 g k.2

theorem owners_split {g : Query} (s : Store g) (tmp : Local g) :
    Parts (owners s tmp) (keyCells s tmp) := by
  apply Parts.append ((column_split ..).append (column_split ..))
  induction tmp with
  | nil => exact .nil
  | cons k ks ih => exact backing_cons _ _ ih

/-- Six subset buffers and two bitmaps. Each may have two live images. -/
def workspaceCells (g : Query) :=
  List.replicate 12 (policy.vector.frozen policy.layout.usize (stateCount g)) ++
  List.replicate 4 (policy.vector.frozen policy.layout.boolean (stateCount g))

theorem workspace_exact (g : Query) :
    (workspaceCells g).length = 16 ∧ (workspaceCells g).sum = stepWorkspace policy g := by
  constructor
  · rfl
  · let x := policy.vector.frozen policy.layout.usize (stateCount g)
    let y := policy.vector.frozen policy.layout.boolean (stateCount g)
    change (List.replicate 12 x ++ List.replicate 4 y).sum = 6*(2*x)+2*(2*y)
    rw [List.sum_append,List.sum_replicate,List.sum_replicate]
    change 12*x + 4*y = _
    omega

def patterns : Request → Nat
  | .empty s => parserCount (scalarSlots s)
  | .pair _ a b => parserCount (scalarSlots a) + parserCount (scalarSlots b)

/-- During paired construction at most one finished arena, two relocating
arena images and one temporary label coexist. Search and publication reuse
the same reserve after the builder returns. -/
def ceiling (x : Request) (q : QueryInput) (cap : Nat) :=
  patterns x + 3 * arenaCount (FrontendStorage.reserve q) + 1 + scanCount cap

def inherited (f : Fees) (bytes blocks : Nat) := bytes + min bytes blocks * tax f

theorem no_increase (f : Fees) (bytes blocks : Nat) :
    inherited f bytes blocks ≤ OutputStorage.prior f bytes := by
  rw [inherited,OutputStorage.prior,Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.min_le_left ..)) _

theorem strict {f : Fees} {bytes blocks : Nat} (smaller : blocks < bytes) (fee : 0 < tax f) :
    inherited f bytes blocks < OutputStorage.prior f bytes := by
  rw [inherited,OutputStorage.prior,Nat.mul_add,Nat.mul_one,min_eq_right smaller.le]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right smaller fee) _

theorem grouped (f : Fees) (pos : 0 < f.alignment) (xs : List Nat) :
    (xs.map (charged f)).sum ≤ xs.sum + xs.length * tax f := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have paid := (OutputStorage.round_bounds f pos x).2
    rw [List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem partition {f : Fees} {xs : List Nat} {n k : Nat} (aligned : 0 < f.alignment)
    (allocated : ∀ x ∈ xs, 0 < x) (size : xs.sum ≤ n) (limited : xs.length ≤ k) :
    (xs.map (charged f)).sum ≤ inherited f n k := by
  rcases le_total n k with le | le
  · rw [inherited,min_eq_left le]
    simpa only [OutputStorage.prior,Nat.mul_add,Nat.mul_one] using
      OutputStorage.prior_bound f aligned xs allocated size
  · rw [inherited,min_eq_right le]
    exact (grouped f aligned xs).trans (Nat.add_le_add size (Nat.mul_le_mul_right _ limited))

def surcharge (ctx : Canonical.Context) (f : Fees) (b : Prepared) :=
  OutputStorage.owned policy f 13
    (OutputStorage.reportLimit (OutputStorage.settings ctx) (WitnessReplay.allowance ctx.cfg.cap.toNat)) +
  OutputStorage.extra policy f b (BudgetedOutput.frameSize ctx b) + f.libraryHeap

def cost (ctx : Canonical.Context) (f : Fees) (x : Request) (q : QueryInput) (b : Prepared) :=
  inherited f (BudgetedOutput.budget ctx policy x q b) (ceiling x q ctx.cfg.cap.toNat) +
    surcharge ctx f b

theorem cost_le (ctx : Canonical.Context) (f : Fees) (x : Request) (q : QueryInput) (b : Prepared) :
    cost ctx f x q b ≤ OutputStorage.heapNeed ctx policy f x q b := by
  have := no_increase f (BudgetedOutput.budget ctx policy x q b) (ceiling x q ctx.cfg.cap.toNat)
  unfold cost surcharge OutputStorage.heapNeed
  omega

theorem saves {ctx : Canonical.Context} {f : Fees} {x : Request} {q : QueryInput} {b : Prepared}
    (less : ceiling x q ctx.cfg.cap.toNat < BudgetedOutput.budget ctx policy x q b)
    (positive : 0 < tax f) :
    cost ctx f x q b < OutputStorage.heapNeed ctx policy f x q b := by
  have := strict less positive
  unfold cost surcharge OutputStorage.heapNeed
  omega

variable {ctx : Canonical.Context} {program : CommandTrace.Program ctx.pin}
    {context : Context} {q : QueryInput} {b : Prepared}
    {raw : List ClockSites.Reading} {pk : CommandTrace.Packet}
    {f : Fees} {x : Request} {ev : OutputStorage.Event}

open OutputStorage (occurs optsOf settings reportCells Lease)
open MatchJSON (Fits128)
open QualifiedProcess (reportBytes)

/-- Each cut keeps the bounded inventory from the preceding phases. The
rendering allocations have their own measured sizes and growth histories. -/
def Fits (ctx : Canonical.Context) (f : Fees) (x : Request) (q : QueryInput)
    (b : Prepared) (pk : CommandTrace.Packet) : Prop :=
  ∀ ev, occurs ctx x b pk ev → ∀ xs ns : List Nat,
    (∀ n ∈ xs, 0 < n) → xs.sum ≤ BudgetedOutput.budget ctx policy x q b →
    xs.length ≤ ceiling x q ctx.cfg.cap.toNat →
    Lease policy (reportCells (settings ctx) x pk.result.reply ++
      ev.cells b (BudgetedOutput.frameSize ctx b)) ns →
    ((xs ++ ns).map (charged f)).sum + f.libraryHeap ≤ cost ctx f x q b ∧
      OutputStorage.stackCost f ev.frames ≤ OutputStorage.stackNeed f

theorem run_fits (exec : CommandTrace.run ctx program policy context raw = some pk)
    (planned : BudgetedOutput.plan ctx program.pipeline policy context.request = some (q,b))
    (aligned : 0 < f.alignment) : Fits ctx f context.request q b pk := by
  obtain ⟨events,_,made⟩ := Option.bind_eq_some_iff.mp exec
  obtain ⟨a,g,actual,plan,ran,_,_,rfl⟩ := CommandTrace.produce_iff.mp made
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (planned.symm.trans plan))
  let packet := CommandTrace.packet ctx context b actual
  let r := packet.result.reply
  let opts := optsOf ctx packet
  have cert := BudgetedOutput.certify_run plan ran
  obtain ⟨nodes,steps⟩ : r.nodes ≤ wordMax ∧ r.transitions ≤ wordMax :=
    FrameLimit.projection_counts cert
  have word : reportBytes r ≤ WitnessReplay.allowance ctx.cfg.cap.toNat :=
    QualifiedProcess.report_bound
      (ctx := Observed.configure (QualifiedProcess.allocate ctx q) actual.timed.trace) cert
  have time : Fits128 opts.phases opts.rendering :=
    (Clock.valid_clock _ (Observed.inspect_exact program.pipeline.base.worker ran).2.1).2
  have initial : Fits128 opts.phases 0 := by
    unfold Fits128 MatchJSON.sum at time ⊢
    omega
  intro ev active xs ns pos size blocks lease
  obtain ⟨event,depth⟩ := OutputStorage.event_bound policy f nodes steps word initial time active
  obtain ⟨count,bytes⟩ := OutputStorage.report_bound (settings ctx) context.request r word
  have earlier := partition aligned pos size blocks
  have owned := OutputStorage.owned_mono policy f count bytes
  have bill := OutputStorage.lease_cost aligned lease
  rw [OutputStorage.bill_append,OutputStorage.report_bill,OutputStorage.event_bill] at bill
  constructor
  · rw [List.map_append,List.sum_append]
    change (ns.map (charged f)).sum ≤
      OutputStorage.owned policy f _ _ + ev.cost policy f b (BudgetedOutput.frameSize ctx b) at bill
    change ev.cost policy f b (BudgetedOutput.frameSize ctx b) ≤
      OutputStorage.extra policy f b (BudgetedOutput.frameSize ctx b) at event
    unfold cost surcharge
    exact le_trans (Nat.add_le_add_right (Nat.add_le_add earlier
      (bill.trans (Nat.add_le_add owned event))) _) (by omega)
  · exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_right f.frame depth) _) _) _) _

theorem block_width {xs : List Nat} {heap : Nat} (aligned : 0 < f.alignment)
    (fits : (xs.map (charged f)).sum ≤ heap) (width : heap < 2^63) :
    ∀ n ∈ xs, n ≤ charged f n ∧ charged f n < 2^63 := by
  intro n h
  have bound : charged f n ≤ (xs.map (charged f)).sum :=
    List.single_le_sum (fun x _ => Nat.zero_le x) _ (List.mem_map.mpr ⟨n,h,rfl⟩)
  have := (OutputStorage.round_bounds f aligned n).1
  omega

/-- The original preflight at the signed upper bound is a structural
admission check. The caller supplies only the smaller structured heap
limit. An earlier plan failing the signed-width guard stays refused. -/
def structural (a : Limit) : Limit := {a with heap := 2^63-1}

def required (pin : Canonical.Capture) (a : Limit) (l : Launch) (q : QueryInput) (b : Prepared) :=
  hold a l + cost (env pin l.route) a.fees l.route.val.fields.request q b

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
    {a : Limit} {target : String} {svc : Startup.Services} {argv : List String}
    {fs : MatchRelG3ConfigFile.Services I S} {fmt : Format I S}
    {l : Launch} {limits : Schema.Limits} {io : Emit.Service}
    {file : ByteArray} {claim : Delivery.Seen}

def plan (pg : CheckedReceipts.Program pin) (target : String) (a : Limit)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (fmt : Format I S) : Option (Launch × QueryInput × Prepared) := do
  let (l,q,b) ← BudgetedHeaders.plan pg target (structural a) svc argv fs fmt
  if required pin a l q b ≤ a.heap ∧ a.heap < 2^63 then some (l,q,b) else none

theorem plan_iff :
    plan pg target a svc argv fs fmt = some (l,q,b) ↔
      BudgetedHeaders.plan pg target (structural a) svc argv fs fmt = some (l,q,b) ∧
      required pin a l q b ≤ a.heap ∧ a.heap < 2^63 := by
  unfold plan
  constructor
  · intro h
    obtain ⟨⟨e,y,g⟩,made,test⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at test
    split at test
    · rename_i ok
      cases test
      exact ⟨made,ok⟩
    · contradiction
  · rintro ⟨made,test⟩
    simp only [made,Bind.bind,Option.bind_some,test,and_self,↓reduceIte]

theorem resize (ok : plan pg target a svc argv fs fmt = some (l,q,b)) (heap stack : Nat) :
    plan pg target {a with heap,stack} svc argv fs fmt = some (l,q,b) ↔
      required pin a l q b ≤ heap ∧ heap < 2^63 ∧ BudgetedHeaders.stackNeed a l ≤ stack ∧
      stack < 2^63 := by
  obtain ⟨h,_,_⟩ := plan_iff.mp ok
  rw [plan_iff]
  have signed : BudgetedHeaders.heapNeed pin (structural a) l q b ≤ 2^63-1 :=
    (BudgetedHeaders.threshold.mp h).2.2.2.2.2.2.1
  have eq := BudgetedHeaders.resize h (2^63-1) stack
  change (BudgetedHeaders.plan pg target {structural a with heap := 2^63-1,stack}
    svc argv fs fmt = some (l,q,b) ∧ required pin a l q b ≤ heap ∧ heap < 2^63) ↔ _
  rw [eq]
  change (_ ∧ _ ∧ BudgetedHeaders.stackNeed a l ≤ stack ∧ _) ∧ _ ↔ _
  have top : 2^63-1 < (2:Nat)^63 := by decide
  tauto

theorem preserves (ok : BudgetedHeaders.plan pg target a svc argv fs fmt = some (l,q,b)) :
    plan pg target a svc argv fs fmt = some (l,q,b) := by
  obtain ⟨bound,start,made,align,frame,rate,room,width,stack,top⟩ := BudgetedHeaders.threshold.mp ok
  refine plan_iff.mpr ⟨BudgetedHeaders.threshold.mpr
    ⟨bound,start,made,align,frame,rate,?_,by change 2^63 - 1 < (2:Nat)^63; decide,stack,top⟩,?_,width⟩
  · change BudgetedHeaders.heapNeed pin a l q b ≤ 2^63-1
    omega
  · exact (Nat.add_le_add_left (cost_le _ _ _ _ _) _).trans room

/-- Reuse the independently checked file format. No trace producer occurs
in the executable checker. The plan is decided before reading the file. -/
def check (pg : CheckedReceipts.Program pin) (target : String) (a : Limit)
    (limits : Schema.Limits) (svc : Startup.Services) (argv : List String)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) (io : Emit.Service)
    (raw : List ClockSites.Reading) (file : ByteArray) (claim : Delivery.Seen) : Bool :=
  match plan pg target a svc argv fs fmt with
  | none => false
  | some (l,_,_) => (io .header l.header).fault.isNone &&
      HeaderRoute.check pg.guarded policy limits svc argv fs fmt io raw (some file) claim

theorem check_iff :
    check pg target a limits svc argv fs fmt io raw file claim = true ↔
      ∃ l q b pk, plan pg target a svc argv fs fmt = some (l,q,b) ∧
        (io .header l.header).fault = none ∧ BudgetedHeaders.Ran pg limits l raw pk ∧
        file = pk.file ∧ Delivery.seen (BudgetedHeaders.issued pin l pk io).trace = claim := by
  constructor
  · intro ok
    unfold check at ok
    cases h : plan pg target a svc argv fs fmt with
    | none => simp [h] at ok
    | some triple =>
      obtain ⟨l,q,b⟩ := triple
      rw [h] at ok
      have pre := (plan_iff.mp h).1
      have accepted : BudgetedHeaders.check pg target (structural a) limits svc argv fs fmt
          io raw file claim = true := by
        unfold BudgetedHeaders.check
        rw [pre]
        exact ok
      obtain ⟨u,y,g,pk,paid,fault,ran,wire,seen⟩ := BudgetedHeaders.check_iff.mp accepted
      cases pre.symm.trans paid
      exact ⟨l,q,b,pk,rfl,fault,ran,wire,seen⟩
  · rintro ⟨l,q,b,pk,paid,fault,ran,wire,seen⟩
    have pre := (plan_iff.mp paid).1
    have older : BudgetedHeaders.check pg target (structural a) limits svc argv fs fmt
        io raw file claim = true := BudgetedHeaders.check_iff.mpr ⟨l,q,b,pk,pre,fault,ran,wire,seen⟩
    unfold BudgetedHeaders.check at older
    rw [pre] at older
    unfold check
    rw [paid]
    exact older

theorem compatible (ok : BudgetedHeaders.check pg target a limits svc argv fs fmt io raw file claim = true) :
    check pg target a limits svc argv fs fmt io raw file claim = true := by
  obtain ⟨l,q,b,pk,paid,rest⟩ := BudgetedHeaders.check_iff.mp ok
  exact check_iff.mpr ⟨l,q,b,pk,preserves paid,rest⟩

theorem unique {second : ByteArray} {other : Delivery.Seen}
    (ok : check pg target a limits svc argv fs fmt io raw file claim = true)
    (ok' : check pg target a limits svc argv fs fmt io raw second other = true) :
    file = second ∧ claim = other := by
  obtain ⟨_,_,_,_,h,_,exec,w,c⟩ := check_iff.mp ok
  obtain ⟨_,_,_,_,h',_,exec',w',c'⟩ := check_iff.mp ok'
  cases h.symm.trans h'
  cases exec.symm.trans exec'
  exact ⟨w.trans w'.symm,c.symm.trans c'⟩

theorem covered (ok : plan pg target a svc argv fs fmt = some (l,q,b))
    (exec : BudgetedHeaders.Ran pg limits l raw pk) :
    Fits (env pin l.route) a.fees l.route.val.fields.request q b pk ∧
      a.heap + a.stack < 2^64 ∧
      hold a l + FrontendStorage.retained (FrontendStorage.reserve q) q +
        SearchStorage.peak policy b.query l.route.val.cfg.cap.toNat ≤ a.heap := by
  obtain ⟨pre,heap,upper⟩ := plan_iff.mp ok
  obtain ⟨_,_,ready,aligned,_,_,_,_,_,top⟩ := BudgetedHeaders.threshold.mp pre
  change a.stack < 2^63 at top
  refine ⟨run_fits exec ready aligned,by omega,?_⟩
  let ctx := env pin l.route
  let x := l.route.val.fields.request
  let n := BudgetedOutput.budget ctx policy x q b
  have core : FrontendStorage.retained (FrontendStorage.reserve q) q +
      SearchStorage.peak policy b.query l.route.val.cfg.cap.toNat ≤ n :=
    (Nat.le_max_right _ _).trans (Nat.le_max_left _ _)
  change hold a l + (n + _ + _) ≤ a.heap at heap
  omega

theorem charged_cut (ok : plan pg target a svc argv fs fmt = some (l,q,b))
    (exec : BudgetedHeaders.Ran pg limits l raw pk)
    (active : occurs (env pin l.route) l.route.val.fields.request b pk ev)
    {h : Nat} (header : NativeTarget.History l.header.size h)
    {xs ns : List Nat} (alloc : ∀ n ∈ xs, 0 < n)
    (bytes : xs.sum ≤ BudgetedHeaders.allowance pin l q b)
    (count : xs.length ≤ ceiling l.route.val.fields.request q l.route.val.cfg.cap.toNat)
    (slots : Lease policy (reportCells (settings (env pin l.route))
      l.route.val.fields.request pk.result.reply ++
      ev.cells b (BudgetedOutput.frameSize (env pin l.route) b)) ns) :
    ((h :: (xs ++ ns)).map (charged a.fees)).sum + a.fees.libraryHeap ≤ a.heap ∧
    OutputStorage.stackCost a.fees ev.frames ≤ a.stack ∧
    ∀ n ∈ h :: (xs ++ ns), n ≤ charged a.fees n ∧ charged a.fees n < 2^63 := by
  obtain ⟨pre,heap,upper⟩ := plan_iff.mp ok
  have ready := (BudgetedHeaders.plan_iff.mp pre).2.2.2
  have hd : charged a.fees h ≤ hold a l := BudgetedHeaders.header_charge ready header
  obtain ⟨_,_,_,aligned,_,_,_,_,depth,_⟩ := BudgetedHeaders.threshold.mp pre
  have stack : OutputStorage.stackNeed a.fees ≤ a.stack :=
    (le_max_right _ _).trans depth
  obtain ⟨costed,d⟩ := (covered ok exec).1 ev active xs ns alloc bytes count slots
  have total : ((h :: (xs ++ ns)).map (charged a.fees)).sum + a.fees.libraryHeap ≤ a.heap := by
    rw [List.map_cons,List.sum_cons,Nat.add_assoc]
    exact (Nat.add_le_add hd costed).trans heap
  exact ⟨total,d.trans stack,block_width aligned ((Nat.le_add_right _ _).trans total) upper⟩

open RustAstAdapter (Expr)
open MatchRelB2MirSyntaxBudget (treeSize forestSize)
open SourceMatch.Resource (retainedLabelBytes retainedAstBytes retainedForestBytes)

mutual
  def astCells : Expr → List Nat
    | .empty _ | .literal .. | .anchorStart _ | .anchorEnd _ => []
    | .charSet .. => [retainedLabelBytes]
    | .concat parts _ | .alt parts _ => 48 * requestCeiling 4 parts.length :: forestCells parts
    | .repeat child .. => 48 :: astCells child
  termination_by expr => sizeOf expr
  decreasing_by all_goals (simp_wf; omega)

  def forestCells : List Expr → List Nat
    | [] => []
    | first :: rest => astCells first ++ forestCells rest
  termination_by parts => sizeOf parts
  decreasing_by
    all_goals simp_wf
    omega
end

mutual
  theorem syntax_layout : ∀ e : Expr, (astCells e).sum = retainedAstBytes e ∧
      (astCells e).length ≤ (treeSize e).nodes
    | .empty _ | .literal .. | .anchorStart _ | .anchorEnd _ | .charSet .. => by
      simp [astCells,retainedAstBytes,treeSize]
    | .concat parts _ | .alt parts _ => by
      obtain ⟨sum,number⟩ := forest_layout parts
      simp only [astCells,retainedAstBytes,treeSize,List.sum_cons,List.length_cons,sum]
      exact ⟨trivial,Nat.succ_le_succ number⟩
    | .repeat child .. => by
      obtain ⟨sum,number⟩ := syntax_layout child
      simp only [astCells,retainedAstBytes,treeSize,List.sum_cons,List.length_cons,sum]
      exact ⟨trivial,Nat.succ_le_succ number⟩
  termination_by e => sizeOf e
  decreasing_by all_goals (simp_wf; omega)

  theorem forest_layout : ∀ es : List Expr, (forestCells es).sum = retainedForestBytes es ∧
      (forestCells es).length ≤ (forestSize es).nodes
    | [] => by simp [forestCells,retainedForestBytes,forestSize]
    | first :: rest => by
      obtain ⟨one,firstBound⟩ := syntax_layout first
      obtain ⟨more,restBound⟩ := forest_layout rest
      simp only [forestCells,retainedForestBytes,forestSize,List.sum_append,List.length_append,one,more]
      exact ⟨trivial,Nat.add_le_add firstBound restBound⟩
  termination_by es => sizeOf es
  decreasing_by
    all_goals simp_wf
    omega
end

def trees : QueryInput → List Nat
  | .single a => astCells a.ast
  | .paired _ a b => astCells a.ast ++ astCells b.ast

def graphs : RustSearchMachine.Query → List Nat
  | .single g => arenaCells g.states
  | .product _ g h => arenaCells g.states ++ arenaCells h.states

def kept (q : QueryInput) (g : RustSearchMachine.Query) := trees q ++ graphs g

theorem kept_total (q : QueryInput) (b : Prepared) :
    (kept q b.query).sum = FrontendStorage.resident q b := by
  rw [kept,List.sum_append,FrontendStorage.resident]
  apply congrArg₂ Nat.add
  · cases q <;> simp [trees,FrontendStorage.ast,fun e => (syntax_layout e).1]
  · cases b.query <;> simp [graphs,FrontendStorage.allocated,graph_payload]

theorem compiled_layout {rs : Resources} {pattern : String} {t : RustParserRecursive.Parsed}
    {g : RustNfaArena.Nfa} (ev : Build.Evidence rs pattern t g) :
    ArenaWF rs g.states := by
  obtain ⟨f,_,eq,_,safe,_⟩ := ev.traced
  have here {a : Arena} (history : MatchRelC2Compile.Trace.History rs a) :
      a ∈ history.snapshots := by
    cases history <;> simp [MatchRelC2Compile.Trace.History.snapshots]
  have same : f.storage.arena = g.states := congrArg RustNfaArena.Nfa.states eq
  rw [← same]
  exact (safe _ (here f.storage.history)).1

theorem kept_count {r : Resources} {n : Nat} {g : RustSearchMachine.Query}
    (valid : FrontendStorage.Lifetimes r n x q g) :
    (kept q g).length ≤ patterns x + 2*arenaCount r := by
  cases valid with
  | @single text a g read compile =>
    have astSize := (syntax_layout a.expr).2.trans read.size
    have bound := graph_slots (compiled_layout compile.evidence)
    change (astCells a.expr ++ arenaCells g.states).length ≤ _
    rw [List.length_append,patterns,parserCount]
    omega
  | @pair kind l r a b g h first second left right =>
    have fst := (syntax_layout a.expr).2.trans first.size
    have snd := (syntax_layout b.expr).2.trans second.size
    have aFits := graph_slots (compiled_layout left.evidence)
    have bFits := graph_slots (compiled_layout right.evidence)
    change ((astCells a.expr ++ astCells b.expr) ++ (arenaCells g.states ++ arenaCells h.states)).length ≤ _
    simp only [List.length_append,patterns,parserCount]
    omega

/-- Empty buffers use a dangling pointer. They incur no allocation. -/
def live (xs : List Nat) := xs.filter (fun x => decide (0 < x))

theorem live_facts (xs : List Nat) :
    (∀ n ∈ live xs, 0 < n) ∧ (live xs).sum = xs.sum ∧ (live xs).length ≤ xs.length := by
  refine ⟨fun n h => of_decide_eq_true (List.mem_filter.mp h).2,?_,List.length_filter_le _ _⟩
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    cases n with
    | zero => simpa [live] using ih
    | succ n => simp [live] at ih ⊢; exact ih

/-- The retained objects and any actual expansion cut enter the new
tariff with no independent upper bound on the number of their blocks. -/
theorem expansion_charge {c : NativeStorage.Cut} {keys scratch : List Nat} {n : Nat}
    (active : FrontendStorage.Covered (FrontendStorage.reserve q) x q b n)
    (ready : FrontendStorage.retained (FrontendStorage.reserve q) q +
      SearchStorage.peak policy b.query ctx.cfg.cap.toNat ≤ n)
    (payload : c.payload b.query ≤ SearchStorage.peak policy b.query ctx.cfg.cap.toNat)
    (split : Parts c.allocations keys) (copies : c.allocations.length ≤ 2*ctx.cfg.cap.toNat+2)
    (workspace : scratch.sum ≤ c.workspace) (buffers : scratch.length ≤ 16)
    (aligned : 0 < f.alignment) :
    let xs := kept q b.query ++ (fixed b.query c ++ keys ++ scratch)
    ((live xs).map (charged f)).sum ≤ inherited f n (ceiling x q ctx.cfg.cap.toNat) := by
  obtain ⟨a,k⟩ := scan_cells (q := b.query) split copies workspace buffers
  have counts := kept_count active.phases
  intro xs
  obtain ⟨positive,equal,small⟩ := live_facts xs
  apply partition aligned positive
  · rw [equal]
    unfold xs
    rw [List.sum_append,kept_total]
    exact (Nat.add_le_add active.live (a.trans payload)).trans ready
  · apply small.trans
    unfold xs ceiling
    rw [List.length_append]
    omega



open RustSearchStorage (Node nodeAt)
open RustSearchExpand (Ready representatives outgoing)

def expansionCells (q : QueryInput) {g : Query} (s : Store g) (sets : SearchStorage.Sets)
    (tmp : Local g) (scratch : List Nat) (w : Nat) (mode : Move) :=
  let cut := project s sets tmp scratch.sum w mode
  live (kept q g ++ (fixed g cut ++ keyCells s tmp ++ scratch))

def ChargedPrefix (q : QueryInput) (g : Query) (f : Fees) (sets : SearchStorage.Sets)
    (cap budget : Nat) : RustSearchExpand.Result g → Prop
  | .complete st | .timeout st _ =>
    ∀ w, st.store.queue.length ≤ w → w ≤ cap → ∀ mode,
      ((expansionCells q st.store sets [] (workspaceCells g) w mode).map (charged f)).sum ≤ budget ∧
      ∀ k, Valid g k →
      ((expansionCells q st.store sets (copies g k) [] w mode).map (charged f)).sum ≤ budget
  | .limit st _ =>
    st.store.nodes.length = cap ∧ st.store.visited.length = cap+1 ∧
    ∃ k, k ∈ st.store.visited ∧ k ∉ allocatedKeys st.store ∧
    ∀ w, st.store.queue.length ≤ w → w ≤ cap →
      ((expansionCells q st.store sets (held g k) [] w .table).map (charged f)).sum ≤ budget

theorem ChargedPrefix.mono {g : Query} {sets : SearchStorage.Sets}
    {cap n m : Nat} {result : RustSearchExpand.Result g}
    (paid : ChargedPrefix q g f sets cap n result) (le : n ≤ m) :
    ChargedPrefix q g f sets cap m result := by
  cases result with
  | complete st | timeout st rest =>
    intro w fits bound mode
    obtain ⟨step,clone⟩ := paid w fits bound mode
    exact ⟨step.trans le, fun k h => (clone k h).trans le⟩
  | limit st rest =>
    obtain ⟨full,total,k,inside,absent,paid⟩ := paid
    exact ⟨full,total,k,inside,absent,fun w h b => (paid w h b).trans le⟩

/-- Both readers share the input-derived phase charge. Every prefix,
including an early refusal, is covered without an allocation list supplied
by the caller. -/
theorem planned_prefix {pipeline : Pipeline.Program ctx.pin.mir}
    (made : BudgetedOutput.plan ctx pipeline policy x = some (q,b))
    (align : 0 < f.alignment)
    {parent deadline : Nat} {node : Node b.query} {sets : SearchStorage.Sets}
    {clock : RustSearchExpand.ObservationSupply} {letters : List Scalar}
    {result : RustSearchExpand.Result b.query} {before : RustSearchInit.State b.query}
    (ready : Ready b.profile ctx.cfg.cap.toNat before)
    (fetch : nodeAt before.store parent = some node)
    (read : outgoing b.query node.key = some sets) (pref : letters <+: representatives sets)
    (run : RustSearchExpand.run b.profile ctx.cfg.cap.toNat parent deadline clock
      letters before = some result) :
    ChargedPrefix q b.query f sets ctx.cfg.cap.toNat (cost ctx f x q b) result := by
  let n := BudgetedOutput.budget ctx policy x q b
  let cap := ctx.cfg.cap.toNat
  have active : FrontendStorage.Covered (FrontendStorage.reserve q) x q b n :=
    (QualifiedProcess.prepared (BudgetedOutput.ready made)).2.2.2.1
  have space : FrontendStorage.retained (FrontendStorage.reserve q) q +
      SearchStorage.peak policy b.query cap ≤ n :=
    (Nat.le_max_right _ _).trans (Nat.le_max_left _ _)
  have upper : inherited f n (ceiling x q cap) ≤ cost ctx f x q b := Nat.le_add_right _ _
  have charge (s : Store b.query) (tmp : Local b.query) (scratch : List Nat)
      (w : Nat) (mode : Move)
      (count : (owners s tmp).length ≤ 2*cap+2) (few : scratch.length ≤ 16)
      (payload : (project s sets tmp scratch.sum w mode).payload b.query ≤
        SearchStorage.peak policy b.query cap) :
      ((expansionCells q s sets tmp scratch w mode).map (charged f)).sum ≤ cost ctx f x q b :=
    (expansion_charge (ctx := ctx) active space payload (owners_split s tmp) count
      (Nat.le_refl scratch.sum) few align).trans upper
  have paid := ReserveTrace.prefix_paid ready fetch read (Nat.le_refl _) pref run
  obtain ⟨r,exec,account⟩ := RustSearchExpand.expand_prefix_invariant b.profile cap parent deadline
    _ clock letters before node ready fetch (Nat.le_refl _)
  cases Option.some.inj (exec.symm.trans run)
  cases result with
  | complete st | timeout st rest =>
    have final : Ready b.profile cap st := account.1
    intro w valid water mode
    obtain ⟨step,clone⟩ := paid w valid water mode
    constructor
    · apply charge _ _ _ _ _ (normal_count final [] (Nat.zero_le _)) (workspace_exact _).1.le
      rw [(workspace_exact _).2]
      exact step
    · intro k hk
      exact charge _ _ _ _ _ (normal_count final (copies _ k) (by simp [copies])) (by decide)
        (clone k hk)
  | limit st rest =>
    obtain ⟨full,total,k,inside,absent,count,paid⟩ := paid
    exact ⟨full,total,k,inside,absent,fun w valid water =>
      charge _ _ _ _ _ count.le (by decide) (paid w valid water)⟩

/-- The reader's preflight suffices for every evaluated prefix, including
a timeout or the extra key of an exact state refusal. Key arrays, workspace
sizes and block counts are recovered from the state, never supplied by a
certificate. The numerical bounds refer to the concrete reserve model. -/
theorem prefix_charged (ok : plan pg target a svc argv fs fmt = some (l,q,b))
    {parent deadline : Nat} {node : Node b.query} {sets : SearchStorage.Sets}
    {clock : RustSearchExpand.ObservationSupply} {letters : List Scalar}
    {result : RustSearchExpand.Result b.query} {before : RustSearchInit.State b.query}
    (ready : Ready b.profile l.route.val.cfg.cap.toNat before)
    (fetch : nodeAt before.store parent = some node)
    (read : outgoing b.query node.key = some sets) (pref : letters <+: representatives sets)
    (run : RustSearchExpand.run b.profile l.route.val.cfg.cap.toNat parent deadline clock
      letters before = some result) :
    ChargedPrefix q b.query a.fees sets l.route.val.cfg.cap.toNat (a.heap - hold a l) result := by
  obtain ⟨pre,heap,_⟩ := plan_iff.mp ok
  obtain ⟨_,_,made,align,_⟩ := BudgetedHeaders.threshold.mp pre
  have paid := planned_prefix made align ready fetch read pref run
  unfold required at heap
  apply paid.mono
  change cost (env pin l.route) a.fees l.route.val.fields.request q b ≤ a.heap - hold a l
  omega

end RegexRel.SourceRelation.Checked.PhaseBudget
