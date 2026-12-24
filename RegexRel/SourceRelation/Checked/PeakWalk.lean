module

public import RegexRel.SourceRelation.Checked.PeakWorker
public import RegexRel.RelationEvidence.PrefixIntegrity

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Peak

open Resource.LiveStorage
open RegexAbsenceCertificate (Prepared)
open RustSearchMachine (Query Key Valid)
open RustSearchStorage (nodeAt)
open RustSearchExpand (ObservationSupply)
open RustSearchResources (fanout)
open RelationEvidence (Row KeyData Cursor keyData inputFor)

local notation "storagePolicy" => NativeStorage.policy

def decodeRowKey : (q : Query) → KeyData → Option (Key q)
  | .single _, [k] => some k
  | .product .., [l,r] => some (l,r)
  | _, _ => none

private theorem decode_keyData (q : Query) (k : Key q) :
    decodeRowKey q (keyData q k) = some k := by
  cases q with
  | single => rfl
  | product => cases k; rfl

/-- A row contains the selected node's subsets. Replay its outgoing label reads
to recover the reference and endpoint counts that persist throughout the scan. -/
def rowLabels (q : Query) (row : Row) (id : Nat) : Option SearchStorage.Sets := do
  let cell ← row.nodes[id]?
  let k ← decodeRowKey q cell.1
  RustSearchExpand.outgoing q k

def fullIterator (q : Query) : Nat :=
  SearchStorage.iterator storagePolicy (labelCeiling q) (fanout q)

def offeredIterator (sets : SearchStorage.Sets) : Nat :=
  SearchStorage.iterator storagePolicy sets.length (NativeStorage.endpoints sets)

def rowIterator (q : Query) (row : Row) (id : Nat) : Nat :=
  ((rowLabels q row id).map offeredIterator).getD (fullIterator q)

def rowStore (q : Query) (cap : Nat) (row : Row) (extra : Nat) : Nat :=
  SearchStorage.tables storagePolicy cap +
    (row.nodes.length + row.visited.length + extra) * SearchStorage.key storagePolicy q

/-- The vector capacities use the cap and permit one relocation. Key ownership
uses the current journal row. A representative may need the workspace to
produce its candidate, then the two copies at the visited-table insertion. -/
def rowMoments (q : Query) (cap : Nat) (row : Row) : List Nat :=
  match row.phase with
  | .pop => [rowStore q cap row 0]
  | .scan id letters =>
    let iter := rowIterator q row id
    let idle := rowStore q cap row 0 + iter
    match letters with
    | [] => [idle]
    | _ :: _ => [idle, idle + stepWorkspace storagePolicy q, rowStore q cap row 2 + iter]
  | _ => []

def seedMoment (q : Query) (cap : Nat) : Nat :=
  SearchStorage.tables storagePolicy cap + 2 * SearchStorage.key storagePolicy q + stepWorkspace storagePolicy q

/-- Extraction still owns the store. Validation starts after the store has been
released. A refusal still owns the original key alongside the inserted clone. -/
def stopMoments (q : Query) (cap : Nat) (report : RustSearchDriver.Report q) : List Nat :=
  let store := report.after.store
  let resident := SearchStorage.tables storagePolicy cap +
    (store.nodes.length + store.visited.length) * SearchStorage.key storagePolicy q
  match report.reason with
  | .found word =>
    let bytes := (RustSearchWitness.encode word).utf8ByteSize
    [resident + reconstruction storagePolicy word.length bytes, validation storagePolicy q bytes]
  | .stateLimit .. => [resident + SearchStorage.key storagePolicy q + fullIterator q]
  | .timeoutExpansion .. => [resident + fullIterator q]
  | _ => [resident]

/-- Follow all row transitions, then account for the reported stop. The terminal
row is a duplicate of the reported stop and does not contribute separate cuts. -/
def walkMoments (b : Prepared) (cap : Nat) (seen : Observed.Run b) : List Nat :=
  seedMoment b.query cap ::
    (seen.rows.flatMap (rowMoments b.query cap) ++ stopMoments b.query cap seen.timed.worker)

private theorem seedMoment_le {b : Prepared} {cap deadline available : Nat}
    {clock : ObservationSupply} {report : RustSearchDriver.Report b.query}
    (covered : SearchStorage.Certificate storagePolicy b cap deadline available clock report) :
    seedMoment b.query cap ≤ available := by
  obtain ⟨a,allowed,saturated⟩ := SearchStorage.tables_sharp storagePolicy cap
  simpa only [seedMoment,← saturated] using covered.seed a allowed

private theorem stopMoments_le {b : Prepared} {cap deadline available : Nat}
    {clock : ObservationSupply} {report : RustSearchDriver.Report b.query}
    (covered : SearchStorage.Certificate storagePolicy b cap deadline available clock report)
    {n : Nat} (visit : n ∈ stopMoments b.query cap report) : n ≤ available := by
  obtain ⟨a,allowed,saturated⟩ := SearchStorage.tables_sharp storagePolicy cap
  have bound := covered.stopped a allowed
  obtain ⟨reason,after⟩ := report
  cases reason <;>
    simp only [stopMoments,List.mem_cons,List.mem_nil_iff,or_false] at visit <;>
    simp only [SearchStorage.terminal,SearchStorage.settled,saturated] at bound
  case found word =>
    rcases visit with rfl | rfl
    · exact (le_max_left _ _).trans bound
    · exact (le_max_right _ _).trans bound
  all_goals subst n; exact bound

private theorem recordedLabels {q : Query} {i : RelationEvidence.Input q} {fuel id : Nat}
    {letters : List Scalar} {st : RustSearchInit.State q} {node : RustSearchStorage.Node q}
    {sets : SearchStorage.Sets} (fetch : nodeAt st.store id = some node)
    (labels : RustSearchExpand.outgoing q node.key = some sets) :
    rowLabels q (RelationEvidence.recordStep i (.edges fuel id letters st)) id = some sets := by
  change st.store.nodes[id]? = some node at fetch
  simp [rowLabels, RelationEvidence.recordStep, RelationEvidence.snapshot,
    List.getElem?_map, fetch, decode_keyData, labels]

private theorem transition_charge {q : Query} {cap available : Nat} {row : Row} {iter : Nat}
    (nodes : row.nodes.length ≤ cap) (keys : row.visited.length ≤ cap)
    (iterator : iter ≤ fullIterator q)
    (reserve : SearchStorage.peak storagePolicy q cap ≤ available) :
    rowStore q cap row 0 + iter ≤ available ∧
      rowStore q cap row 0 + iter + stepWorkspace storagePolicy q ≤ available ∧
      rowStore q cap row 2 + iter ≤ available := by
  have owners := Nat.mul_le_mul_right (SearchStorage.key storagePolicy q) (Nat.add_le_add nodes keys)
  have scan := (SearchStorage.scan_space storagePolicy q cap).trans reserve
  have step : stepWorkspace storagePolicy q ≤ SearchStorage.slotWork storagePolicy q := le_max_left _ _
  have clone : 2 * SearchStorage.key storagePolicy q ≤ SearchStorage.slotWork storagePolicy q := le_max_right _ _
  unfold rowStore
  simp only [Nat.add_zero]
  rw [Nat.add_mul (row.nodes.length + row.visited.length) 2]
  unfold SearchStorage.active at scan
  change SearchStorage.tables storagePolicy cap + (cap + cap) * SearchStorage.key storagePolicy q +
    (fullIterator q + SearchStorage.slotWork storagePolicy q) ≤ available at scan
  omega

private theorem nonterminal_row_le {q : Query} {i : RelationEvidence.Input q} {j available : Nat}
    {cur : Cursor q} (live : RelationEvidence.PrefixIntegrity.Live i j cur)
    (reserve : SearchStorage.peak storagePolicy q i.cap ≤ available) {n : Nat}
    (visit : n ∈ rowMoments q i.cap (RelationEvidence.recordStep i cur)) : n ≤ available := by
  cases cur with
  | head fuel st =>
    obtain ⟨_,safe,_,_,_⟩ := live
    have r := safe.ready
    have nodes : st.store.nodes.length ≤ i.cap := r.store.nodesFit
    have charge := transition_charge (q := q) (row := RelationEvidence.recordStep i (.head fuel st))
      (iter := 0) (by simpa [RelationEvidence.recordStep,RelationEvidence.snapshot] using nodes)
      (by simpa [RelationEvidence.recordStep,RelationEvidence.snapshot,r.counts] using nodes)
      (Nat.zero_le _) reserve
    simp only [rowMoments,RelationEvidence.recordStep,RelationEvidence.snapshot,List.mem_singleton] at visit
    subst n
    simpa only [Nat.add_zero,RelationEvidence.recordStep,RelationEvidence.snapshot] using charge.1
  | edges fuel id letters st =>
    obtain ⟨safe,_,_,_,node,sets,_,fetch,_,labels,_,_⟩ := live
    have r := safe.ready
    have valid : Valid q node.key :=
      r.store.admitted node.key ((r.store.synchronized node.key).mpr
        (.inl (List.mem_map_of_mem (List.mem_of_getElem? fetch))))
    have nodes : st.store.nodes.length ≤ i.cap := r.store.nodesFit
    have charge := transition_charge (q := q) (row := RelationEvidence.recordStep i (.edges fuel id letters st))
      (iter := offeredIterator sets)
      (by simpa [RelationEvidence.recordStep,RelationEvidence.snapshot] using nodes)
      (by simpa [RelationEvidence.recordStep,RelationEvidence.snapshot,r.counts] using nodes)
      (SearchStorage.iter_fits storagePolicy node.key sets valid labels) reserve
    have iter : rowIterator q (RelationEvidence.recordStep i (.edges fuel id letters st)) id =
        offeredIterator sets := by
      simp [rowIterator, recordedLabels fetch labels (fuel := fuel) (letters := letters) (i := i)]
    change n ∈ (match letters with
      | [] => [rowStore q i.cap (RelationEvidence.recordStep i (.edges fuel id letters st)) 0 +
          rowIterator q (RelationEvidence.recordStep i (.edges fuel id letters st)) id]
      | _ :: _ => _) at visit
    cases letters with
    | nil =>
      simp only [iter,List.mem_singleton] at visit
      exact visit ▸ charge.1
    | cons a suffix =>
      simp only [iter,List.mem_cons,List.mem_nil_iff,or_false] at visit
      rcases visit with e | e | e
      · exact e ▸ charge.1
      · exact e ▸ charge.2.1
      · exact e ▸ charge.2.2

theorem walkMoments_le {b : Prepared} {cap deadline available : Nat}
    {clock : ObservationSupply} {seen : Observed.Run b}
    (covered : SearchStorage.Certificate storagePolicy b cap deadline available clock seen.timed.worker)
    (checked : RelationEvidence.check (inputFor b cap deadline clock) seen.rows =
      some seen.timed.worker)
    (n : Nat) (visit : n ∈ walkMoments b cap seen) : n ≤ available := by
  rw [walkMoments,List.mem_cons,List.mem_append,List.mem_flatMap] at visit
  rcases visit with rfl | ⟨row,member,atRow⟩ | stop
  · exact seedMoment_le covered
  · obtain ⟨pre,rest,rowsEq⟩ := List.mem_iff_append.mp member
    rw [rowsEq] at checked
    rcases RelationEvidence.PrefixIntegrity.at_cut checked with h | ⟨_,_,live,rfl,_,_⟩
    · rw [h.2.1] at atRow
      cases reason : seen.timed.worker.reason <;>
        simp [rowMoments,RelationEvidence.terminal,RelationEvidence.snapshot,reason] at atRow
    · exact nonterminal_row_le live covered.reserved atRow
  · exact stopMoments_le covered stop

/-- The report and every interior row contribute their cuts to the same walk. -/
theorem rowMoments_in_walk {b : Prepared} {cap n : Nat} {seen : Observed.Run b} {row : Row}
    (member : row ∈ seen.rows) (atRow : n ∈ rowMoments b.query cap row) :
    n ∈ walkMoments b cap seen := by
  exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨row,member,atRow⟩))

theorem stopMoments_in_walk {b : Prepared} {cap n : Nat} {seen : Observed.Run b}
    (stop : n ∈ stopMoments b.query cap seen.timed.worker) : n ∈ walkMoments b cap seen := by
  exact List.mem_cons_of_mem _ (List.mem_append_right _ stop)

theorem walkMoments_length (b : Prepared) (cap : Nat) (seen : Observed.Run b) :
    (walkMoments b cap seen).length =
      1 + (seen.rows.map (fun row => (rowMoments b.query cap row).length)).sum +
        (stopMoments b.query cap seen.timed.worker).length := by
  rw [walkMoments,List.length_cons,List.length_append,List.length_flatMap]
  omega

/-- Each checked row contributes at least one charge, including the row
that records the worker's stop. -/
theorem checked_row_has_charge {b : Prepared} {cap deadline : Nat} {clock : ObservationSupply}
    {seen : Observed.Run b} (checked : RelationEvidence.check (inputFor b cap deadline clock)
      seen.rows = some seen.timed.worker) {row : Row} (member : row ∈ seen.rows) :
    ∃ n ∈ walkMoments b cap seen, n ∈ rowMoments b.query cap row ∨
      row = RelationEvidence.terminal (inputFor b cap deadline clock) seen.timed.worker ∧
        n ∈ stopMoments b.query cap seen.timed.worker := by
  obtain ⟨pre,rest,rowsEq⟩ := List.mem_iff_append.mp member
  rw [rowsEq] at checked
  rcases RelationEvidence.PrefixIntegrity.at_cut checked with ⟨_,terminalRow,_⟩ |
    ⟨cur,_,_,currentRow,_,_⟩
  · have nonempty : stopMoments b.query cap seen.timed.worker ≠ [] := by
      cases reason : seen.timed.worker.reason <;> simp [stopMoments,reason]
    obtain ⟨n,atStop⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact ⟨n,stopMoments_in_walk atStop,Or.inr ⟨terminalRow,atStop⟩⟩
  · have nonempty : rowMoments b.query cap row ≠ [] := by
      rw [currentRow]
      cases cur with
      | head => simp [rowMoments,RelationEvidence.recordStep,RelationEvidence.snapshot]
      | edges fuel id letters st =>
        cases letters <;> simp [rowMoments,RelationEvidence.recordStep,RelationEvidence.snapshot]
    obtain ⟨n,atRow⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact ⟨n,rowMoments_in_walk member atRow,Or.inl atRow⟩

/-- A native scan cut may occur at representative collection, during the
transition's scratch work, or while the candidate has two owned copies. -/
inductive ScanCut (q : Query) (cap : Nat) (st : RustSearchInit.State q)
    (sets : SearchStorage.Sets) (letters : List Scalar) (cut : NativeStorage.Cut) : Prop where
  | collect (fits : NativeStorage.Realizes cap st.store sets 0 0 cut)
  | produce (active : letters ≠ []) (fits : NativeStorage.Realizes cap st.store sets 0
      (stepWorkspace storagePolicy q) cut)
  | copy (active : letters ≠ []) (fits : NativeStorage.Realizes cap st.store sets 2 0 cut)

private theorem recorded_demand {q : Query} {i : RelationEvidence.Input q} {fuel id : Nat}
    {letters : List Scalar} {st : RustSearchInit.State q} {sets : SearchStorage.Sets}
    {extra scratch : Nat} {cut : NativeStorage.Cut}
    (fits : NativeStorage.Realizes i.cap st.store sets extra scratch cut) :
    cut.payload q ≤ rowStore q i.cap (RelationEvidence.recordStep i (.edges fuel id letters st))
      extra + offeredIterator sets + scratch := by
  refine fits.demand.trans ?_
  simp only [SearchStorage.demand,rowStore,RelationEvidence.recordStep,RelationEvidence.snapshot,
    List.length_map,offeredIterator,NativeStorage.endpoints]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (SearchStorage.buffers_fit _ _ _ fits.buffers.allowed) _) _) _

private theorem recorded_scan_covers {q : Query} {i : RelationEvidence.Input q} {fuel id : Nat}
    {letters : List Scalar} {st : RustSearchInit.State q} {sets : SearchStorage.Sets}
    {cut : NativeStorage.Cut} {row : Row}
    (snapshot : row = RelationEvidence.recordStep i (.edges fuel id letters st))
    (labels : rowLabels q row id = some sets) (cutAt : ScanCut q i.cap st sets letters cut) :
    ∃ n ∈ rowMoments q i.cap row, cut.payload q ≤ n := by
  have iter : rowIterator q row id = offeredIterator sets := by simp [rowIterator,labels]
  have scan : row.phase = .scan id letters := by rw [snapshot]; rfl
  cases cutAt with
  | collect fits =>
    refine ⟨rowStore q i.cap row 0 + offeredIterator sets, ?_, ?_⟩
    · cases letters <;> simp [rowMoments,scan,iter]
    · rw [snapshot]
      simpa only [Nat.add_zero] using recorded_demand (i := i) (fuel := fuel) (id := id)
        (letters := letters) fits
  | produce nonempty fits =>
    refine ⟨rowStore q i.cap row 0 + offeredIterator sets + stepWorkspace storagePolicy q, ?_, ?_⟩
    · cases letters <;> simp_all [rowMoments]
    · rw [snapshot]
      exact recorded_demand fits
  | copy nonempty fits =>
    refine ⟨rowStore q i.cap row 2 + offeredIterator sets, ?_, ?_⟩
    · cases letters <;> simp_all [rowMoments]
    · rw [snapshot]
      simpa only [Nat.add_zero] using recorded_demand (i := i) (fuel := fuel) (id := id)
        (letters := letters) fits

/-- The checker identifies the FIFO cursor and the precise outgoing labels
for each scan row. Every native cut at that cursor has a charge in the row. -/
theorem checked_scan_covers {q : Query} {i : RelationEvidence.Input q}
    {report : RustSearchDriver.Report q} {pre rest : List Row} {row : Row}
    {id : Nat} {letters : List Scalar}
    (checked : RelationEvidence.check i (pre ++ row :: rest) = some report)
    (scans : row.phase = .scan id letters) :
    ∃ fuel st sets, RelationEvidence.PrefixIntegrity.cut i pre =
      some (.inr (.edges fuel id letters st)) ∧ rowLabels q row id = some sets ∧
      ∀ c, ScanCut q i.cap st sets letters c → ∃ n ∈ rowMoments q i.cap row, c.payload q ≤ n := by
  rcases RelationEvidence.PrefixIntegrity.at_cut checked with ⟨_,eq,_⟩ |
    ⟨cur,there,live,eq,_,_⟩
  · rw [eq] at scans
    cases report with
    | mk reason after => cases reason <;> cases scans
  · subst row
    cases cur with
    | head => cases scans
    | edges fuel parent todo st =>
      cases scans
      obtain ⟨_,_,_,_,node,sets,_,fetch,_,labels,_,_⟩ := live
      have image := recordedLabels (i := i) (fuel := fuel) (letters := letters) fetch labels
      exact ⟨fuel,st,sets,there,image,fun c h => recorded_scan_covers rfl image h⟩

/-- Refusal's pending key is already in the visited table. One further owner
is still held locally until cleanup, with the representative iterator live. -/
theorem refusal_cut_covered {q : Query} {cap id : Nat} {suffix : List Scalar}
    {report : RustSearchDriver.Report q} {sets : SearchStorage.Sets} {cut : NativeStorage.Cut}
    (refusal : report.reason = .stateLimit id suffix)
    (fits : NativeStorage.Realizes cap report.after.store sets 1 0 cut)
    (iterator : offeredIterator sets ≤ fullIterator q) :
    ∃ n ∈ stopMoments q cap report, cut.payload q ≤ n := by
  refine ⟨SearchStorage.tables storagePolicy cap +
    (report.after.store.nodes.length + report.after.store.visited.length) * SearchStorage.key storagePolicy q +
    SearchStorage.key storagePolicy q + fullIterator q, ?_, fits.demand.trans ?_⟩
  · simp only [stopMoments,refusal,List.mem_singleton]
  · simp only [SearchStorage.demand,Nat.add_zero,
      Nat.add_mul (report.after.store.nodes.length + report.after.store.visited.length) 1,Nat.one_mul,← Nat.add_assoc]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right
      (SearchStorage.buffers_fit _ _ _ fits.buffers.allowed) _) _) iterator

end RegexRel.SourceRelation.Checked.Peak
