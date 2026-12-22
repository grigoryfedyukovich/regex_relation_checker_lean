module

public import RegexRel.SourceMatch.Resource.ForwardSortImage

/-! The joined reader charges the sort while its numeric backing and
borrowed label references remain owned. Admission uses the prepared graph's
endpoint ceiling. The receipt recovers each reached pre-deduplication count. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.ForwardSortAdmission

open SourceRelation SourceRelation.Checked
open ForwardSortImage (Plan SliceStack)
open ForwardSortFrames (quickFuel)
open ForwardRepresentativeStorage (Site Sites liveCells)
open ForwardInPlaceCollect (backing refs signed_overlap receipt_collect)
open RustSearchMachine (Query)
open RustSearchResources (fanout)
open RustSearchDriver (DriverTrace Report)
open RustSearchInit (State)
open NativeStorage (endpoints)
open ReserveTrace (slots)
open BudgetedHeaders (Limit Ran)
open HeaderRoute (Launch)
open MeteredRoute (Price carry)
open RouteEnvelope (env)
open OutputStorage (Fees)
open SearchStorage (Sets)
open RelationEvidence

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def words (sets : Sets) : Nat := (RustNfaRepresentatives.raw sets).length

theorem words_eq (sets : Sets) : words sets = endpoints sets := by
  have two (items : List Interval) :
      (items.flatMap fun i => [i.lo, i.hi + 1]).length = 2 * items.length := by
    induction items with
    | nil => rfl
    | cons first tail ih => simp [ih]; omega
  have count : ((sets.map Subtype.val : List (List Interval)).flatten).length =
      RustNfaOutgoing.intervals sets := by
    induction sets with
    | nil => rfl
    | cons first tail ih => simp [RustNfaOutgoing.intervals] at ih ⊢
  unfold words endpoints RustNfaRepresentatives.raw RustIntervals.rawBoundaries
  simp only [List.length_cons, two, count]
  omega

theorem length_ge_two (sets : Sets) : 2 ≤ words sets := by
  rw [words_eq, endpoints]
  omega

theorem native_sort_width {n : Nat} (positive : 0 < n) (bytes : 4 * n < 2^63) :
    n < 2^61 ∧ quickFuel n ≤ 120 ∧ 8 * (n / 8) < 2^64 := by
  have bound : n < 2^61 := by omega
  have log : n.log2 < 61 := (Nat.log2_lt (by omega)).2 bound
  exact ⟨bound, by unfold quickFuel; omega, by omega⟩

def workerPrefix (plan : Plan) : Query → Nat
  | .single _ => plan.unaryPrefix
  | .product .. => plan.productPrefix

def callerCost (f : Fees) : Nat := f.callerStack + f.libraryStack

def siteNeed (plan : Plan) (f : Fees) (q : Query) (n : Nat) : Nat :=
  callerCost f + workerPrefix plan q + plan.sortBytes n

def workerStack (plan : Plan) (f : Fees) (q : Query) : Nat :=
  callerCost f + workerPrefix plan q + plan.ceilingBytes (fanout q)

theorem site_le {plan : Plan} {f : Fees} {q : Query} {n : Nat}
    (fit : n ≤ fanout q) : siteNeed plan f q n ≤ workerStack plan f q :=
  Nat.add_le_add_left (Plan.ceiling fit) _

def stackNeed (plan : Plan) (a : Limit) (l : Launch) (p : Price) : Nat :=
  max (MeteredRoute.stackNeed a l) (workerStack plan a.fees p.graphs.query)

def permits (plan : Plan) (pin : Canonical.Capture) (early : Bool)
    (a : Limit) (l : Launch) (p : Price) : Bool :=
  JoinedBlocks.permits pin early a l p && decide (workerStack plan a.fees p.graphs.query ≤ a.stack)

theorem permits_iff {plan : Plan} {pin : Canonical.Capture} {early : Bool}
    {a : Limit} {l : Launch} {p : Price} :
    permits plan pin early a l p = true ↔
      JoinedBlocks.permits pin early a l p = true ∧ stackNeed plan a l p ≤ a.stack := by
  have existing (h : JoinedBlocks.permits pin early a l p = true) :
      MeteredRoute.stackNeed a l ≤ a.stack := (JoinedBlocks.permits_iff.mp h).2.2.2.2.2.2.2.1
  simp only [permits, Bool.and_eq_true, decide_eq_true_eq, stackNeed, max_le_iff]
  exact ⟨fun ⟨base, worker⟩ => ⟨base, existing base, worker⟩, fun ⟨base, _, worker⟩ => ⟨base, worker⟩⟩

theorem refuses {plan : Plan} {pin : Canonical.Capture} {early : Bool}
    {a : Limit} {l : Launch} {p : Price} (short : a.stack < stackNeed plan a l p) :
    permits plan pin early a l p = false :=
  Bool.eq_false_iff.mpr fun h => (Nat.not_le.mpr short) (permits_iff.mp h).2

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
  {early : Bool} {a : Limit} {l : Launch} {p : Price} {lim : Schema.Limits}
  {raw : List ClockSites.Reading} {pk : CommandTrace.Packet}
  {llvm : String} {plan : Plan}

structure SiteFits (pin : Canonical.Capture) (plan : Plan) (early : Bool)
    (a : Limit) (l : Launch) (p : Price) (st : Site p.graphs.query) : Prop where
  count : words st.labels = endpoints st.labels
  inputBound : words st.labels ≤ fanout p.graphs.query
  backingWidth : 4 * slots 2 (words st.labels) < 2^63
  quickCounter : quickFuel (words st.labels) ≤ 120
  llvmCounter :
    let raw := words st.labels
    ((2 * (63 - ((BitVec.ofNat 64 raw ||| 1).clz.setWidth 32))) : BitVec 32).toNat = quickFuel raw
  stackRoom : siteNeed plan a.fees p.graphs.query (words st.labels) ≤ a.stack
  overlap : ∃ rows, ForwardRepresentativeStorage.groups p.graphs.query st.node.key = some rows ∧
    rows.flatten = st.labels ∧
    ∀ w ≤ (env pin l.route).cfg.cap.toNat,
      carry early a l + WalkBudget.bill (JoinedBlocks.limit pin a l).fees
        (liveCells p.input st.active.store st.labels w
          ((backing st.labels 0).cut (refs (rows.map List.length)))) ≤ a.heap

theorem site_fits {st : Site p.graphs.query}
    (allowed : permits plan pin early a l p = true)
    (paid : st.Paid pg.guarded.image.pipeline.labels (JoinedBlocks.limit pin a l).fees
      p.input (env pin l.route).cfg.cap.toNat) : SiteFits pin plan early a l p st := by
  have joined := (permits_iff.mp allowed).1
  have rooms := JoinedBlocks.rooms joined
  have workerWidth : JoinedBlocks.worker pin a l p < 2^63 := by
    have after := rooms.after
    have width := rooms.heapWidth
    omega
  have upper : words st.labels ≤ fanout p.graphs.query := by
    rw [words_eq]
    exact paid.2.2.2.1
  obtain ⟨_, _, rows, grouped, exactRows, each⟩ := receipt_collect paid
  have paidHere (w : Nat) (within : w ≤ (env pin l.route).cfg.cap.toNat) :=
    each w within 0 (backing st.labels 0) (List.mem_cons_self ..)
  have positive : 0 < 4 * slots 2 (endpoints st.labels) := by
    have low := (ReserveTrace.vector_history 2 (endpoints st.labels)).2
    have atLeastTwo := length_ge_two st.labels
    rw [words_eq] at atLeastTwo
    omega
  have block := signed_overlap (st := st) (b := backing st.labels 0)
    (rows := rows.map List.length) (w := 0) (base := 0) (heap := JoinedBlocks.worker pin a l p)
    (List.mem_cons_self ..) rooms.aligned workerWidth (paidHere 0 (Nat.zero_le _))
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) positive
  have slotWidth : 4 * slots 2 (words st.labels) < 2^63 := by
    rw [words_eq]
    exact block.1.trans_lt block.2
  have rawWidth := (Nat.mul_le_mul_left 4 (ReserveTrace.vector_history 2 (words st.labels)).2).trans_lt slotWidth
  have stackRoom := (site_le (plan := plan) (f := a.fees) upper).trans
    ((le_max_right ..).trans (permits_iff.mp allowed).2)
  have lo := length_ge_two st.labels
  have native := native_sort_width (by omega) rawWidth
  refine ⟨words_eq _, upper, slotWidth, native.2.1, ForwardSortFrames.fuel_llvm lo native.1,
    stackRoom, rows, grouped, exactRows, ?_⟩
  intro w within
  have heapRoom := rooms.after
  have step := paidHere w within
  change _ ≤ JoinedBlocks.worker pin a l p at step
  omega

theorem paid_sort_stack {img : ForwardSortFrames.Image} {st : Site p.graphs.query}
    (selected : ForwardSortImage.image pin.mir llvm = some img)
    (decoded : ForwardSortImage.decode pin.mir llvm = some plan)
    (fit : SiteFits pin plan early a l p st)
    {used : Nat} (cut : SliceStack img (words st.labels) used) :
    callerCost a.fees + workerPrefix plan p.graphs.query + used ≤ a.stack :=
  (Nat.add_le_add_left (ForwardSortImage.decoded_bound selected decoded cut) _).trans fit.stackRoom

theorem joint_sort_width {img : ForwardSortFrames.Image} {st : Site p.graphs.query}
    (selected : ForwardSortImage.image pin.mir llvm = some img)
    (decoded : ForwardSortImage.decode pin.mir llvm = some plan)
    (allowed : permits plan pin early a l p = true)
    (fit : SiteFits pin plan early a l p st)
    {used : Nat} (cut : SliceStack img (words st.labels) used) :
    ∃ rows, ForwardRepresentativeStorage.groups p.graphs.query st.node.key = some rows ∧
      ∀ w ≤ (env pin l.route).cfg.cap.toNat,
        (carry early a l + WalkBudget.bill (JoinedBlocks.limit pin a l).fees
          (liveCells p.input st.active.store st.labels w
            ((backing st.labels 0).cut (refs (rows.map List.length))))) +
          (callerCost a.fees + workerPrefix plan p.graphs.query + used) < 2^64 := by
  obtain ⟨rows, grouped, _, heap⟩ := fit.overlap
  refine ⟨rows, grouped, fun w within => ?_⟩
  have stack := paid_sort_stack selected decoded fit cut
  exact (Nat.add_le_add (heap w within) stack).trans_lt
    (JoinedBlocks.rooms (permits_iff.mp allowed).1).totalWidth

def Walked (pin : Canonical.Capture) (plan : Plan) (early : Bool)
    (a : Limit) (l : Launch) (p : Price) (pk : CommandTrace.Packet) : Prop :=
  let ctx := env pin l.route
  ∃ trace : Clock.Trace, ∃ report : Report p.graphs.query, ∃ start : State p.graphs.query,
    ∃ walk : DriverTrace p.graphs.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat trace.clock start 0 report,
      pk.result.reply = RustNfaBackend.project p.graphs.profile report ∧ pk.clock = trace ∧
      ∃ xs, Sites walk xs ∧ ∀ st ∈ xs, SiteFits pin plan early a l p st

theorem walked (allowed : permits plan pin early a l p = true)
    (h : ForwardRepresentativeStorage.Walked pg a l p pk) : Walked pin plan early a l p pk := by
  obtain ⟨trace, report, start, walk, reply, clock, sites, reached, paid⟩ := h
  exact ⟨trace, report, start, walk, reply, clock, sites, reached,
    fun st present => site_fits allowed (paid st present)⟩

def verify (pg : CheckedReceipts.Program pin) (llvm : String) (early : Bool) (a : Limit)
    (lim : Schema.Limits) (l : Launch) (p : Price) (io : Emit.Service)
    (raw : List ClockSites.Reading) (file : ByteArray) (claim : Delivery.Seen) : Bool :=
  match ForwardSortImage.decode pin.mir llvm with
  | none => false
  | some plan =>
    permits plan pin early a l p && (ForwardCollectorImage.decode pin.mir llvm).isSome &&
      JoinedBlocks.verify pg early a lim l p io raw file claim

theorem verify_sound {io : Emit.Service} {file : ByteArray} {claim : Delivery.Seen}
    (price : FrontendBlocks.quote pg l a.fees = some p)
    (accepted : verify pg llvm early a lim l p io raw file claim = true) :
    ∃ plan path pk, ForwardSortImage.decode pin.mir llvm = some plan ∧
      ForwardCollectorImage.decode pin.mir llvm = some path ∧
      Ran pg lim l raw pk ∧ file = pk.file ∧ IntegratedRoute.delivered pin early l io pk = claim ∧
      ForwardRowRoute.Covered (pg := pg) pin early a l p lim pk ∧
      ForwardCollectorImage.Walked path pg a l p pk ∧ Walked pin plan early a l p pk := by
  cases decoded : ForwardSortImage.decode pin.mir llvm with
  | none => simp [verify, decoded] at accepted
  | some plan =>
    simp only [verify, decoded, Bool.and_eq_true] at accepted
    obtain ⟨⟨allowed, linked⟩, verified⟩ := accepted
    obtain ⟨path, selected⟩ := Option.isSome_iff_exists.mp linked
    obtain ⟨pk, ran, bytes, delivered, rows, sites⟩ :=
      ForwardRepresentativeStorage.verify_sound price verified
    refine ⟨plan, path, pk, ?_, selected, ran, bytes, delivered, rows,
      ForwardCollectorImage.walked path sites (permits_iff.mp allowed).1, walked allowed sites⟩
    rfl

open MatchRelG3CliEndpoint (Format)

def preflight (program : IntegratedRoute.Program pg) (target llvm : String) (early : Bool)
    (a : Limit) (svc : Startup.Services) (argv : List String)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) : Option (Launch × Price) := do
  let plan ← ForwardSortImage.decode pin.mir llvm
  let (l, p) ← JoinedBlocks.preflight program target early a svc argv fs fmt
  if permits plan pin early a l p && (ForwardCollectorImage.decode pin.mir llvm).isSome then
    return (l, p)
  else none

theorem preflight_sound {I S : Type} {svc : Startup.Services} {argv : List String}
    {fs : MatchRelG3ConfigFile.Services I S} {fmt : Format I S} {target : String}
    (program : IntegratedRoute.Program pg)
    (admitted : preflight program target llvm early a svc argv fs fmt = some (l, p)) :
    ∃ plan path, ForwardSortImage.decode pin.mir llvm = some plan ∧
      ForwardCollectorImage.decode pin.mir llvm = some path ∧
      JoinedBlocks.preflight program target early a svc argv fs fmt = some (l, p) ∧
      permits plan pin early a l p = true := by
  cases decoded : ForwardSortImage.decode pin.mir llvm with
  | none => simp [preflight, decoded] at admitted
  | some plan =>
    cases prepared : JoinedBlocks.preflight program target early a svc argv fs fmt with
    | none => simp [preflight, decoded, prepared] at admitted
    | some pair =>
      obtain ⟨launch, price⟩ := pair
      by_cases room : permits plan pin early a launch price = true
      · cases path : ForwardCollectorImage.decode pin.mir llvm with
        | none => simp [preflight, decoded, prepared, path] at admitted
        | some collector =>
          have same : (launch, price) = (l, p) := by
            simpa [preflight, decoded, prepared, room, path] using admitted
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
          refine ⟨plan, collector, ?_, ?_, ?_, room⟩
          · rfl
          · rfl
          · rfl
      · simp [preflight, decoded, prepared, room] at admitted

def check (program : IntegratedRoute.Program pg) (target llvm : String) (early : Bool)
    (a : Limit) (lim : Schema.Limits) (svc : Startup.Services) (argv : List String)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) (io : Emit.Service)
    (raw : List ClockSites.Reading) (file : ByteArray) (claim : Delivery.Seen) : Bool :=
  match preflight program target llvm early a svc argv fs fmt with
  | none => false
  | some (l, _) => decide (IntegratedRoute.read pg early lim l io raw file = some claim)

theorem checked {I S : Type} {svc : Startup.Services} {argv : List String}
    {fs : MatchRelG3ConfigFile.Services I S} {fmt : Format I S} {target : String}
    {io : Emit.Service} {file : ByteArray} {claim : Delivery.Seen}
    (program : IntegratedRoute.Program pg)
    (ok : check program target llvm early a lim svc argv fs fmt io raw file claim = true) :
    ∃ l p plan path pk, preflight program target llvm early a svc argv fs fmt = some (l, p) ∧
      ForwardSortImage.decode pin.mir llvm = some plan ∧
      ForwardCollectorImage.decode pin.mir llvm = some path ∧
      Ran pg lim l raw pk ∧ file = pk.file ∧ IntegratedRoute.delivered pin early l io pk = claim ∧
      ForwardCollectorImage.Walked path pg a l p pk ∧ Walked pin plan early a l p pk := by
  cases prep : preflight program target llvm early a svc argv fs fmt with
  | none => simp [check, prep] at ok
  | some pair =>
    obtain ⟨launch, price⟩ := pair
    obtain ⟨plan, path, image, collector, old, allowed⟩ := preflight_sound program prep
    have verified : JoinedBlocks.verify pg early a lim launch price io raw file claim = true := by
      simpa [JoinedBlocks.verify, (permits_iff.mp allowed).1, check, prep] using ok
    have quote := ((JoinedBlocks.preflight_iff program).mp old).2.2.1
    obtain ⟨pk, ran, bytes, delivery, _, sites⟩ :=
      ForwardRepresentativeStorage.verify_sound quote verified
    exact ⟨launch, price, plan, path, pk, rfl, image, collector, ran, bytes, delivery,
      ForwardCollectorImage.walked path sites (permits_iff.mp allowed).1, walked allowed sites⟩

end RegexRel.SourceMatch.Resource.ForwardSortAdmission
