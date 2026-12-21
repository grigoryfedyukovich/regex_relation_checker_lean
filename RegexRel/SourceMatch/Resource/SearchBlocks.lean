module

public import RegexRel.SourceRelation.Checked.WalkBudget

/-! Count actual backing-vector sides in a unary or product key and omit
the inactive relocation slots from the modeled search tariff. At most one
old arena, table or queue backing appears in a ReserveTrace cut. The
allocation and resize schedule still follows the declared native policy. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.SearchBlocks

open SourceRelation SourceRelation.Checked
open RustSearchMachine RustSearchStorage
open RustSearchExpand (Ready outgoing representatives ObservationSupply)
open RustSearchDriver (DriverTrace Report)
open RustSearchInit (State)
open RegexScalarCodec (QueryInput)
open RegexAbsenceCertificate (Prepared)
open OutputStorage (Fees charged tax)
open NativeStorage (policy)
open PhaseBudget (live kept live_facts keyCells workspaceCells expansionCells ChargedPrefix inherited)
open ReserveTrace (Move Local copies held)
open WalkBudget (bill storeCells building checking)
open SearchStorage (peak active Sets)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def arity : Query → Nat
  | .single _ => 1
  | .product .. => 2

/-- Twelve row and iterator slots include two inactive old row slots.
The remaining additive allowance is ten row/iterator blocks plus at
most sixteen scratch blocks. Each key contributes one block per side. -/
def blockLimit (g : Query) (cap : Nat) := arity g * (2 * cap + 2) + 26

def reserve (f : Fees) (q : QueryInput) (g : Query) (cap : Nat) :=
  WalkBudget.retained f q g + inherited f (peak policy g cap) (blockLimit g cap)

theorem limit_le (g : Query) (cap : Nat) : blockLimit g cap ≤ PhaseBudget.scanCount cap := by
  cases g <;> simp [blockLimit, arity, PhaseBudget.scanCount] <;> omega

theorem reserve_le (f : Fees) (q : QueryInput) (g : Query) (cap : Nat) :
    reserve f q g cap ≤ WalkBudget.reserve f q g cap := by
  unfold reserve WalkBudget.reserve inherited
  have count : min (peak policy g cap) (blockLimit g cap) ≤
      min (peak policy g cap) (PhaseBudget.scanCount cap) :=
    le_min (min_le_left _ _) ((min_le_right _ _).trans (limit_le g cap))
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) _) _

private theorem backing_length (c : Bool) (g : Query) (k : Key g) :
    (PhaseBudget.backing c g k).length = arity g := by cases g <;> rfl

private theorem flat_length (xs : List α) (cells : α → List Nat) (width : Nat)
    (h : ∀ x, (cells x).length = width) :
    (xs.flatMap cells).length = width * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [List.flatMap_cons, h, ih, Nat.mul_succ, Nat.add_comm]

private theorem column_length (c : Bool) (g : Query) (xs : List (Key g)) :
    (PhaseBudget.columnCells c g xs).length = arity g * xs.length := by
  cases xs with
  | nil => simp [PhaseBudget.columnCells]
  | cons x xs =>
    simp [PhaseBudget.columnCells, backing_length, flat_length _ _ _ (backing_length (!c) g),
      Nat.mul_add, Nat.add_comm]

theorem key_count {g : Query} (s : Store g) (tmp : Local g) :
    (keyCells s tmp).length = arity g * (ReserveTrace.owners s tmp).length := by
  rw [ReserveTrace.count]
  simp only [keyCells, List.length_append, column_length,
    flat_length tmp _ (arity g) (fun k => backing_length k.1 g k.2)]
  simp [allocatedKeys, Nat.mul_add]

private def rowsNow (g : Query) (c : NativeStorage.Cut) : List Nat :=
  [(NativeTarget.node (NativeStorage.binary g)).bytes * c.rows.nodes,
    NativeTarget.tableBytes (NativeStorage.binary g) c.rows.keys c.padding,
    NativeTarget.word.bytes * c.rows.fifo]

private def rowsOld (g : Query) (c : NativeStorage.Cut) : List Nat :=
  [(NativeTarget.node (NativeStorage.binary g)).bytes * c.rows.oldNodes,
    NativeTarget.tableBytes (NativeStorage.binary g) c.rows.oldKeys c.oldPadding,
    NativeTarget.word.bytes * c.rows.oldFifo]

private def iterators (c : NativeStorage.Cut) : List Nat :=
  [NativeTarget.word.bytes * c.priorReferences, NativeTarget.word.bytes * c.references,
    4 * c.priorBounds, 4 * c.bounds, 4 * c.priorLetters, 4 * c.letters]

private theorem live_append (a b : List Nat) : live (a ++ b) = live a ++ live b :=
  List.filter_append a b

private theorem live_length (xs : List Nat) : (live xs).length ≤ xs.length :=
  (live_facts xs).2.2

theorem fixed_count {g : Query} (s : Store g) (sets : Sets) (tmp : Local g) (scratch w : Nat)
    (mode : Move) :
    (live (PhaseBudget.fixed g (ReserveTrace.project s sets tmp scratch w mode))).length ≤ 10 := by
  let c := ReserveTrace.project s sets tmp scratch w mode
  change (live (rowsNow g c ++ rowsOld g c ++ iterators c)).length ≤ 10
  have now : (live (rowsNow g c)).length ≤ 3 := live_length _
  have it : (live (iterators c)).length ≤ 6 := live_length _
  have prior : (live (rowsOld g c)).length ≤ 1 := by
    cases mode <;>
      simp only [rowsOld, c, ReserveTrace.project, ReserveTrace.rows, reduceCtorEq,
        Nat.mul_zero, NativeTarget.tableBytes, live,
        Nat.not_lt_zero, decide_false, List.filter_cons, Bool.false_eq_true, ↓reduceIte,
        List.filter_nil, List.length_nil, Nat.zero_le]
    all_goals split <;> simp
  simp only [live_append, List.length_append]
  omega

theorem scan_count {g : Query} {s : Store g} {sets : Sets} {tmp : Local g}
    {scratch : List Nat} {cap w : Nat} {mode : Move}
    (keys : (ReserveTrace.owners s tmp).length ≤ 2 * cap + 2) (work : scratch.length ≤ 16) :
    (live (PhaseBudget.fixed g (ReserveTrace.project s sets tmp scratch.sum w mode) ++
      keyCells s tmp ++ scratch)).length ≤ blockLimit g cap := by
  have rows := fixed_count s sets tmp scratch.sum w mode
  have cells := (live_length (keyCells s tmp)).trans
    ((key_count s tmp).le.trans (Nat.mul_le_mul_left _ keys))
  have work := (live_length scratch).trans work
  simp only [live_append, List.length_append, blockLimit]
  omega

variable {q : QueryInput} {g : Query} {p : Profile g} {f : Fees}
    {cap deadline : Nat} {clock : ObservationSupply} {s : State g} {r : Report g}

theorem paid {xs : List Nat} (align : 0 < f.alignment)
    (size : xs.sum ≤ peak policy g cap) (n : (live xs).length ≤ blockLimit g cap) :
    bill f (kept q g ++ xs) ≤ reserve f q g cap := by
  rw [WalkBudget.bill_append]
  refine Nat.add_le_add_left (PhaseBudget.partition align (live_facts xs).1 ?_ n) _
  rw [(live_facts xs).2.1]
  exact size

theorem expansion {i : Nat} {node : Node g} {sets : Sets} {letters : List Scalar}
    {out : RustSearchExpand.Result g}
    (align : 0 < f.alignment) (ready : Ready p cap s) (fetch : nodeAt s.store i = some node)
    (read : outgoing g node.key = some sets) (pref : letters <+: representatives sets)
    (run : RustSearchExpand.run p cap i deadline clock letters s = some out) :
    ChargedPrefix q g f sets cap (reserve f q g cap) out := by
  have charge (st : Store g) (tmp : Local g) (scratch : List Nat)
      (w : Nat) (mode : Move) (count : (ReserveTrace.owners st tmp).length ≤ 2 * cap + 2)
      (few : scratch.length ≤ 16)
      (size : (ReserveTrace.project st sets tmp scratch.sum w mode).payload g ≤ peak policy g cap) :
      ((expansionCells q st sets tmp scratch w mode).map (charged f)).sum ≤ reserve f q g cap := by
    obtain ⟨payload, _⟩ := PhaseBudget.scan_cells (q := g)
      (c := ReserveTrace.project st sets tmp scratch.sum w mode)
      (PhaseBudget.owners_split st tmp) count (Nat.le_refl scratch.sum) few
    exact paid align (payload.trans size) (scan_count count few)
  have prefPaid := ReserveTrace.prefix_paid ready fetch read (Nat.le_refl _) pref run
  obtain ⟨result, exec, account⟩ := RustSearchExpand.expand_prefix_invariant p cap i deadline
    _ clock letters s node ready fetch (Nat.le_refl _)
  cases Option.some.inj (exec.symm.trans run)
  cases out with
  | complete st | timeout st rest =>
    have stable : Ready p cap st := account.1
    intro w fits water mode
    obtain ⟨step, clones⟩ := prefPaid w fits water mode
    constructor
    · apply charge _ _ _ _ _ (PhaseBudget.normal_count stable [] (Nat.zero_le _))
        (PhaseBudget.workspace_exact _).1.le
      rw [(PhaseBudget.workspace_exact _).2]
      exact step
    · intro k valid
      exact charge _ _ _ _ _ (PhaseBudget.normal_count stable (copies _ k) (by simp [copies]))
        (by decide) (clones k valid)
  | limit st rest =>
    obtain ⟨full, total, k, inside, absent, count, cost⟩ := prefPaid
    exact ⟨full, total, k, inside, absent, fun w fit water =>
      charge _ _ _ _ _ count.le (by decide) (cost w fit water)⟩

private theorem store_count (ready : Ready p cap s) (w : Nat) :
    (storeCells s.store w).length ≤ 3 + arity g * (2 * cap) := by
  have keys : (ReserveTrace.owners s.store []).length ≤ 2 * cap := by
    rw [ReserveTrace.count, ready.counts, List.length_nil, Nat.add_zero, Nat.two_mul]
    exact Nat.add_le_add ready.store.nodesFit ready.store.nodesFit
  have count := Nat.mul_le_mul_left (arity g) keys
  simp only [storeCells, List.cons_append, List.nil_append, List.length_cons, key_count]
  omega

private theorem settled_count (g : Query) (cap : Nat) :
    3 + arity g * (2 * cap) + 16 ≤ blockLimit g cap := by
  cases g <;> simp [blockLimit, arity] <;> omega

theorem head (align : 0 < f.alignment) (ready : Ready p cap s) {w : Nat} (water : w ≤ cap) :
    bill f (kept q g ++ storeCells s.store w) ≤ reserve f q g cap := by
  obtain ⟨size, _⟩ := WalkBudget.store_layout ready water
  apply paid align (size.trans ((Nat.le_add_right _ _).trans (SearchStorage.scan_space policy g cap)))
  have h := (live_length _).trans (store_count ready w)
  exact h.trans ((Nat.le_add_right _ _).trans (settled_count g cap))

theorem seed (align : 0 < f.alignment) (ready : Ready p cap s) :
    bill f (kept q g ++ (storeCells s.store cap ++ workspaceCells g)) ≤ reserve f q g cap := by
  obtain ⟨size, _⟩ := WalkBudget.store_layout ready (Nat.le_refl _)
  obtain ⟨count, work⟩ := PhaseBudget.workspace_exact g
  apply paid align
  · rw [List.sum_append, work]
    exact (Nat.add_le_add size ((le_max_left _ _).trans (Nat.le_add_left _ _))).trans
      (SearchStorage.scan_space policy g cap)
  · apply (live_length _).trans
    rw [List.length_append, count]
    exact (Nat.add_le_add_right (store_count ready cap) _).trans (settled_count g cap)

def WitnessPaid (f : Fees) (q : QueryInput) {g : Query} (cap : Nat) (st : Store g)
    (word : List Scalar) : Prop :=
  (∀ w, w ≤ cap → ∀ acc : List Scalar, acc <:+ word → ∀ bytes, bytes ≤ (RustSearchWitness.encode word).utf8ByteSize →
    bill f (kept q g ++ (storeCells st w ++ building acc.length bytes)) ≤ reserve f q g cap) ∧
  bill f (kept q g ++ checking g (RustSearchWitness.encode word).utf8ByteSize) ≤ reserve f q g cap

theorem witness {word : List Scalar} (align : 0 < f.alignment)
    (ready : Ready p cap s) (len : word.length < cap) : WitnessPaid f q cap s.store word := by
  have bound := SearchStorage.witness_bound policy p len (Nat.le_refl _)
  constructor
  · intro w water acc suffix bytes fit
    obtain ⟨size, _⟩ := WalkBudget.store_layout ready water
    obtain ⟨sum, count⟩ := WalkBudget.building_layout acc.length bytes
    apply paid align
    · rw [List.sum_append, sum]
      exact (Nat.add_le_add size (SearchStorage.reconstruction_mono policy suffix.length_le fit)).trans
        bound.reconstructing
    · apply (live_length _).trans
      rw [List.length_append, count]
      exact (Nat.add_le_add (store_count ready w) (show 6 ≤ 16 by decide)).trans (settled_count g cap)
  · obtain ⟨size, count⟩ := WalkBudget.checking_layout g (RustSearchWitness.encode word).utf8ByteSize
    apply paid align (size.le.trans bound.validating)
    exact ((live_length _).trans count).trans (Nat.le_add_left _ _)

def Finish (f : Fees) (q : QueryInput) {g : Query} (p : Profile g) (cap deadline : Nat)
    (clock : ObservationSupply) (r : Report g) : Prop :=
  let paid := fun (i : Nat) (out : RustSearchExpand.Result g) =>
    ∃ (start : State g), ∃ node labels, Ready p cap start ∧
      nodeAt start.store i = some node ∧ outgoing g node.key = some labels ∧
      RustSearchExpand.run p cap i deadline clock (representatives labels) start = some out ∧
      ChargedPrefix q g f labels cap (reserve f q g cap) out
  match r.reason with
  | .found word => (∃ id, RustSearchWitness.reconstruct r.after.store id = some word) ∧
      WitnessPaid f q cap r.after.store word
  | .timeoutExpansion i rest => paid i (.timeout r.after rest)
  | .stateLimit i rest => paid i (.limit r.after rest)
  | .timeoutHead _ | .exhausted =>
      bill f (kept q g ++ storeCells r.after.store cap) ≤ reserve f q g cap

theorem finish (align : 0 < f.alignment) {i : Nat} (walk : DriverTrace p cap deadline clock s i r) :
    Finish f q p cap deadline clock r := by
  induction walk with
  | exhausted _ _ ready _ _ => exact head align ready (Nat.le_refl _)
  | headTimeout visit _ => exact head align visit.ready (Nat.le_refl _)
  | @found before after index word current visit got path _ =>
    have depth := (RustSearchWitness.reconstruct_length after.store visit.ready.parents index
      (List.getElem?_eq_some_iff.mp got).1 word path).1
    exact ⟨⟨index, path⟩, witness align visit.ready
      (depth.trans_lt (visit.present.trans_le visit.beforeReady.store.nodesFit))⟩
  | stateLimit visit got read scan | expansionTimeout visit got read scan =>
    exact ⟨_, _, _, visit.ready, got, read, WalkBudget.trace_run scan,
      expansion align visit.ready got read (List.prefix_refl _) (WalkBudget.trace_run scan)⟩
  | advance _ _ _ _ _ _ ih => exact ih

structure Covered (f : Fees) (q : QueryInput) (b : Prepared) (cap deadline : Nat)
    (clock : ObservationSupply) (r : Report b.query) : Prop where
  initial : ∃ start, DriverTrace b.profile cap deadline clock start 0 r ∧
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
  obtain ⟨initial, _, _, _, walk⟩ := cert.trace
  exact ⟨⟨initial, walk, seed align (WalkBudget.initial_ready walk)⟩, fun _ ready _ h => head align ready h,
    fun _ _ _ _ ready got read _ pref _ run => expansion align ready got read pref run, finish align walk⟩


/-- Preserve the prepared request's machine guard, then compare the
arity-sensitive search allowance against the signed heap limit. -/
def check (f : Fees) (q : QueryInput) (b : Prepared) (cap heap : Nat) : Bool :=
  SearchStorage.check policy b cap (peak policy b.query cap) &&
  decide (0 < f.alignment ∧ f.alignment ≤ 2^63 ∧ 8 ∣ f.alignment ∧
    reserve f q b.query cap ≤ heap ∧ heap < 2^63)

theorem check_iff {b : Prepared} {heap : Nat} :
    check f q b cap heap = true ↔
      SearchStorage.check policy b cap (peak policy b.query cap) = true ∧
      0 < f.alignment ∧ f.alignment ≤ 2^63 ∧ 8 ∣ f.alignment ∧
      reserve f q b.query cap ≤ heap ∧ heap < 2^63 := by
  simp [check]

theorem check_minimum {b : Prepared} {heap : Nat} (ok : check f q b cap heap = true) :
    check f q b cap (reserve f q b.query cap) = true ∧
      ∀ n, n < reserve f q b.query cap → check f q b cap n = false := by
  obtain ⟨guard, aligned, alignment, multiple, fit, width⟩ := check_iff.mp ok
  refine ⟨check_iff.mpr ⟨guard, aligned, alignment, multiple, Nat.le_refl _, fit.trans_lt width⟩, ?_⟩
  intro n tooSmall
  exact Bool.eq_false_iff.mpr fun accepted =>
    (Nat.not_le.mpr tooSmall) (check_iff.mp accepted).2.2.2.2.1

theorem signed {b : Prepared} {heap : Nat} {xs : List Nat} (ok : check f q b cap heap = true)
    (fit : bill f xs ≤ reserve f q b.query cap) :
    ∀ n ∈ live xs, n ≤ charged f n ∧ charged f n < 2^63 := by
  obtain ⟨_, aligned, _, _, room, width⟩ := check_iff.mp ok
  exact WalkBudget.signed aligned (fit.trans room) width

theorem checked_run {b : Prepared} {heap : Nat} {worker : Worker b.query}
    (refines : worker.Refines) (ok : check f q b cap heap = true) :
    ∃ report, worker b.profile cap deadline clock = some report ∧
      Covered f q b cap deadline clock report ∧ reserve f q b.query cap ≤ heap := by
  obtain ⟨guard, align, _, _, fit, _⟩ := check_iff.mp ok
  obtain ⟨report, run, cert⟩ :=
    SearchStorage.worker_run policy b cap deadline (peak policy b.query cap) clock refines guard
  exact ⟨report, run, covered align cert, fit⟩

end RegexRel.SourceMatch.Resource.SearchBlocks
