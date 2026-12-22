module

public import RegexRel.SourceMatch.Resource.ForwardRepresentativeStorage

/-! Allocation events for the forward producer's active-row lower hint.
The helper combines the item just read with the remaining inner iterator
length. The proof relates those individual reserve events to the row cuts
already paid by accepted forward receipts. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.ForwardHintTrace

open SourceRelation SourceRelation.Checked
open ForwardRepresentativeStorage
open NativeTarget (grow)
open OutputStorage (Fees)
open RegexScalarCodec (QueryInput)
open RustSearchMachine (Query)
open RustSearchDriver (DriverTrace Report)
open RustSearchInit (State)
open WalkBudget (bill)
set_option maxHeartbeats 1800000

structure Reserve where
  old : Nat
  used : Nat
  lower : Nat
  deriving DecidableEq, Repr

def Reserve.request (r : Reserve) : Nat :=
  r.used + (r.lower + 1)

def Reserve.capacity (r : Reserve) : Nat :=
  grow r.old r.request 4

def Reserve.cut (r : Reserve) : Cut :=
  ⟨.references, r.capacity, ForwardRows.prior r.old r.capacity, 0, 0, 0, 0⟩

def rowReserves (before : References) : Nat → List Reserve
  | 0 => []
  | n + 1 =>
    let rest := rowReserves (before.push (n + 1)) n
    if before.used < before.capacity then rest
    else ⟨before.capacity, before.used, n⟩ :: rest

/-- Reading a transition leaves precisely this many items in the active
row, even if there are further unread rows. -/
theorem active_hint {α : Type} (xs : List α) (i : Nat) (live : i < xs.length) :
    (xs.drop (i + 1)).length + (i + 1) = xs.length := by
  rw [List.length_drop]
  omega

/-- The selected LLVM slice hint subtracts the current pointer from the
end pointer and divides by the 32-byte transition stride. -/
theorem slice_lower {α : Type} (xs : List α) (base i : Nat) (inside : i ≤ xs.length) :
    (base + 32 * xs.length - (base + 32 * i)) / 32 = (xs.drop i).length := by
  rw [List.length_drop]
  omega

/-- Forward iteration has one active side of the chain. Its other side
contributes zero to the saturated lower hint. -/
theorem chain_lower {word active left right : Nat} (fits : active ≤ word)
    (cursor : (left = active ∧ right = 0) ∨ (left = 0 ∧ right = active)) :
    min word (left + right) = active := by
  rcases cursor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa using Nat.min_eq_right fits

theorem References.next_fits (before : References) (n : Nat) :
    (before.next n).used ≤ (before.next n).capacity := by
  simp only [References.next, grow]
  split
  · assumption
  · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)

/-- Every row emits no reserve or one reserve. The latter occurs at the
old capacity and requests the final initialized length of this row. -/
theorem row_reserves (before : References) (n : Nat) (within : before.used ≤ before.capacity) :
    rowReserves before n =
      if before.capacity < before.used + n then
        [⟨before.capacity, before.capacity, before.used + n - before.capacity - 1⟩]
      else [] := by
  induction n generalizing before with
  | zero => simp [rowReserves, Nat.not_lt_of_ge within]
  | succ n ih =>
    by_cases spare : before.used < before.capacity
    · have fit : (before.push (n + 1)).used ≤ (before.push (n + 1)).capacity := by
        simpa [References.push, spare] using Nat.succ_le_of_lt spare
      rw [rowReserves, ite_eq_left spare, ih _ fit]
      simp only [References.push, ite_eq_left spare]
      rw [show before.used + 1 + n = before.used + (n + 1) by omega]
    · have full : before.used = before.capacity := by omega
      have capacity : (before.push (n + 1)).capacity = (before.next (n + 1)).capacity := by
        simp [References.push, References.next, spare]
      have total : (before.push (n + 1)).used + n = (before.next (n + 1)).used := by
        simp only [References.push, References.next]
        omega
      have fits := References.next_fits before (n + 1)
      have enough : (before.push (n + 1)).used + n ≤ (before.push (n + 1)).capacity := by
        rw [total, capacity]
        exact fits
      have fit : (before.push (n + 1)).used ≤ (before.push (n + 1)).capacity :=
        Nat.le_trans (Nat.le_add_right ..) enough
      rw [rowReserves, ite_eq_right spare, ih _ fit, ite_eq_right (Nat.not_lt_of_ge enough)]
      rw [ite_eq_left (by omega)]
      simp only [List.cons.injEq, and_true]
      congr 1
      omega

theorem row_reserve_exact {before : References} {n : Nat} {r : Reserve}
    (within : before.used ≤ before.capacity) (seen : r ∈ rowReserves before n) :
    r.old = before.capacity ∧ r.used = r.old ∧ r.request = before.used + n ∧ r.cut = before.cut n := by
  rw [row_reserves before n within] at seen
  split at seen
  · rename_i over
    rcases List.mem_singleton.mp seen with rfl
    have request :
        (Reserve.mk before.capacity before.capacity (before.used + n - before.capacity - 1)).request =
          before.used + n := by
      simp only [Reserve.request]
      omega
    exact ⟨rfl, rfl, request, by simp [Reserve.cut, Reserve.capacity, References.cut, References.next, request]⟩
  · simp at seen

/-- The initial collector uses a direct allocation with the four-slot
minimum. Starting the row recurrence at zero yields the same capacity. -/
theorem first_allocation (n : Nat) :
    rowReserves ⟨0, 0⟩ (n + 1) = [⟨0, 0, n⟩] ∧
      (Reserve.mk 0 0 n).capacity = max 4 (n + 1) := by
  constructor
  · rw [row_reserves _ _ (Nat.le_refl 0)]
    simp
  · simp [Reserve.capacity, Reserve.request, grow]

/-- Where the row's total length satisfies a width guard, the saturated
lower-plus-one used by the compiled extend loop is ordinary addition. -/
theorem reserve_saturation {maxWord n : Nat} {before : References} {r : Reserve}
    (within : before.used ≤ before.capacity) (fits : before.used + n ≤ maxWord)
    (seen : r ∈ rowReserves before n) :
    r.used + min maxWord (r.lower + 1) = r.request ∧ r.request ≤ maxWord := by
  have eq := (row_reserve_exact within seen).2.2.1
  have rfit : r.request ≤ maxWord := eq ▸ fits
  have lower : r.lower + 1 ≤ maxWord := Nat.le_trans (Nat.le_add_left ..) rfit
  exact ⟨by rw [Nat.min_eq_right lower]; rfl, rfit⟩

def reserves (before : References) : List Nat → List Reserve
  | [] => []
  | row :: rest => rowReserves before row ++ reserves (before.next row) rest

theorem reserve_cuts {before : References} (within : before.used ≤ before.capacity)
    (rows : List Nat) {r : Reserve} (seen : r ∈ reserves before rows) :
    r.cut ∈ (collect before rows).2 := by
  induction rows generalizing before with
  | nil => simp [reserves] at seen
  | cons row rest ih =>
    rcases List.mem_append.mp seen with here | later
    · exact List.mem_cons.mpr (.inl (row_reserve_exact within here).2.2.2)
    · exact List.mem_cons_of_mem _ (ih (References.next_fits before row) later)

/-- The old and new live reference blocks both fit their signed byte
layout whenever the operand-derived vector bound fits. -/
theorem reserve_words (rows : List Nat)
    (width : 8 * NativeTarget.capacity rows.sum < 2^63)
    {r : Reserve} (seen : r ∈ reserves ⟨0, 0⟩ rows) :
    8 * r.cut.references < 2^63 ∧ 8 * r.cut.priorReferences < 2^63 := by
  have mem := reserve_cuts (before := ⟨0, 0⟩) (Nat.zero_le _) rows seen
  obtain ⟨fresh, prior, _, _, _, _⟩ :=
    (collect_history (before := ⟨0, 0⟩) (ceiling := rows.sum)
      (.exact 0 (Nat.zero_le _)) rows (by simp)).2 r.cut mem
  exact ⟨(Nat.mul_le_mul_left 8 fresh.fits).trans_lt width,
    (Nat.mul_le_mul_left 8 prior.fits).trans_lt width⟩

theorem receipt_reserves {q : Query} {program : Trust.Outgoing.Program} {f : Fees}
    {input : QueryInput} {cap : Nat} {st : Site q} (paid : st.Paid program f input cap) :
    ∃ rows, groups q st.node.key = some rows ∧ rows.flatten = st.labels ∧
      ∀ w, w ≤ cap → ∀ r ∈ reserves ⟨0, 0⟩ (rows.map List.length),
        bill f (liveCells input st.active.store st.labels w r.cut) ≤ SearchBlocks.reserve f input q cap := by
  obtain ⟨_, _, _, _, _, rows, groupsRead, labels, every⟩ := paid
  refine ⟨rows, groupsRead, labels, fun w h r hr => every w h .reuse r.cut ?_⟩
  have mem := reserve_cuts (before := ⟨0, 0⟩) (Nat.zero_le _) _ hr
  unfold cuts
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ mem)))

theorem signed_cut {q : Query} {f : Fees} {input : QueryInput} {st : Site q}
    {w heap : Nat} {r : Reserve} (aligned : 0 < f.alignment) (width : heap < 2^63)
    (paid : bill f (liveCells input st.active.store st.labels w r.cut) ≤ heap)
    {n : Nat} (block : n ∈ [8 * r.cut.references, 8 * r.cut.priorReferences])
    (positive : 0 < n) : n ≤ OutputStorage.charged f n ∧ OutputStorage.charged f n < 2^63 := by
  have seen : n ∈ liveCells input st.active.store st.labels w r.cut := by
    unfold liveCells
    apply List.mem_append_right
    apply List.mem_append_left
    simp only [PhaseBudget.fixed, Cut.apply, NativeTarget.word, List.mem_cons, List.not_mem_nil,
      or_false] at block ⊢
    tauto
  apply WalkBudget.signed aligned paid width n
  exact List.mem_filter.mpr ⟨seen, decide_eq_true positive⟩

open BudgetedHeaders (Limit Ran)
open HeaderRoute (Launch)
open MeteredRoute (Price)
open RouteEnvelope (env)
open RelationEvidence

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
  {early : Bool} {a : Limit} {l : Launch} {p : Price} {lim : Schema.Limits}
  {raw : List ClockSites.Reading} {pk : CommandTrace.Packet}

def Walked (_pg : CheckedReceipts.Program pin) (a : Limit) (l : Launch) (p : Price)
    (pk : CommandTrace.Packet) : Prop :=
  let ctx := env pin l.route
  let f := (JoinedBlocks.limit pin a l).fees
  ∃ trace : Clock.Trace, ∃ report : Report p.graphs.query, ∃ start : State p.graphs.query,
    ∃ walk : DriverTrace p.graphs.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat trace.clock start 0 report,
      pk.result.reply = RustNfaBackend.project p.graphs.profile report ∧ pk.clock = trace ∧
      ∃ xs, Sites walk xs ∧ ∀ st ∈ xs,
        ∃ rows, groups p.graphs.query st.node.key = some rows ∧ rows.flatten = st.labels ∧
          ∀ w, w ≤ ctx.cfg.cap.toNat → ∀ r ∈ reserves ⟨0, 0⟩ (rows.map List.length),
            bill f (liveCells p.input st.active.store st.labels w r.cut) ≤
              SearchBlocks.reserve f p.input p.graphs.query ctx.cfg.cap.toNat ∧
            ∀ n ∈ [8 * r.cut.references, 8 * r.cut.priorReferences], 0 < n →
              n ≤ OutputStorage.charged f n ∧ OutputStorage.charged f n < 2^63

theorem walked (h : ForwardRepresentativeStorage.Walked pg a l p pk)
    (ok : JoinedBlocks.permits pin early a l p = true) : Walked pg a l p pk := by
  obtain ⟨trace, report, start, walk, reply, clock, xs, sites, paid⟩ := h
  have rooms := JoinedBlocks.rooms ok
  have worker : JoinedBlocks.worker pin a l p < 2^63 := by
    have after := rooms.after
    have width := rooms.heapWidth
    omega
  refine ⟨trace, report, start, walk, reply, clock, xs, sites, ?_⟩
  intro st hs
  obtain ⟨rows, selected, labels, each⟩ := receipt_reserves (paid st hs)
  refine ⟨rows, selected, labels, fun w water r seen => ⟨each w water r seen, ?_⟩⟩
  exact fun _ block positive => signed_cut rooms.aligned worker (each w water r seen) block positive

theorem verify_sound {io : Emit.Service} {file : ByteArray} {claim : Delivery.Seen}
    (price : FrontendBlocks.quote pg l a.fees = some p)
    (ok : JoinedBlocks.verify pg early a lim l p io raw file claim = true) :
    ∃ pk, Ran pg lim l raw pk ∧ file = pk.file ∧ IntegratedRoute.delivered pin early l io pk = claim ∧
      ForwardRowRoute.Covered (pg := pg) pin early a l p lim pk ∧ Walked pg a l p pk := by
  obtain ⟨pk, ran, bytes, delivered, rows, proof⟩ :=
    ForwardRepresentativeStorage.verify_sound price ok
  exact ⟨pk, ran, bytes, delivered, rows, walked proof (JoinedBlocks.verify_iff.mp ok).1⟩

end RegexRel.SourceMatch.Resource.ForwardHintTrace
