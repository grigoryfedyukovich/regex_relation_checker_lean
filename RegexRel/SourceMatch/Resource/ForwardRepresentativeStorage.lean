module

public import RegexRel.SourceMatch.Resource.ForwardRowRoute
public import RegexRel.SourceMatch.Trust.Outgoing

/-! The forward expansion's outgoing references, numeric boundaries and
scalar output have distinct lifetimes. The producer retains the original
graph, releases relocation buffers before the next push, and transfers
the consumed numeric backing when the collector reuses it. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.ForwardRepresentativeStorage

open SourceRelation SourceRelation.Checked
open RustSearchMachine RustSearchStorage
open RustSearchExpand (Ready outgoing representatives PrefixTrace)
open RustSearchDriver (DriverTrace Report)
open RustSearchInit (State)
open NativeStorage (endpoints)
open ReserveTrace (slots old)
open SearchStorage (Sets)
open RustNfaRepresentatives (raw sortedBoundaries)
open OutputStorage (Fees charged)
open WalkBudget (bill)

set_option maxHeartbeats 1800000

/-- The filter can collect into a new Vec or consume the original backing
allocation. Reuse is selected only under the same-layout library contract. -/
inductive Collection where
  | separate | reuse
  deriving DecidableEq, Repr

inductive Stage where
  | references | boundaryPush | sort | dedup | filter | returned | released
  deriving DecidableEq, Repr

structure Cut where
  stage : Stage
  references : Nat
  priorReferences : Nat
  boundaries : Nat
  priorBoundaries : Nat
  letters : Nat
  priorLetters : Nat
  deriving DecidableEq, Repr

def keep (sets : Sets) (n : Nat) : Bool :=
  decide (IsScalar n) && sets.any (fun s => RustIntervals.containsRaw s.val n)

/-- The selected unsigned comparison is ordinary numeric order on
admitted endpoint operands, including the one-past-Unicode sentinel. -/
theorem numeric_compare {a b : Nat} (ha : a < 2^32) (hb : b < 2^32) :
    (BitVec.ofNat 32 a).ult (BitVec.ofNat 32 b) ↔ a < b := by
  rw [BitVec.ult_iff_toNat_lt]
  change a % 2^32 < b % 2^32 ↔ a < b
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem raw_words (sets : Sets)
    (admitted : ∀ label ∈ sets, RustNfaArena.labelAdmitted label = true) :
    ∀ n ∈ raw sets, n < 2^32 := by
  intro n seen
  simp only [raw, RustIntervals.rawBoundaries, List.mem_cons, List.mem_flatMap] at seen
  rcases seen with rfl | rfl | ⟨i, inside, element⟩
  · decide
  · decide
  · obtain ⟨intervals, mapMem, intervalMem⟩ := List.mem_flatten.mp inside
    obtain ⟨label, labelMem, rfl⟩ := List.mem_map.mp mapMem
    obtain ⟨lo, _, hi⟩ := RustNfaRepresentatives.endpoint_fits label (admitted label labelMem) i intervalMem
    simp only [List.not_mem_nil, or_false] at element
    rcases element with rfl | rfl
    · exact lo
    · exact hi

/-- The number of initialized scalar slots can never exceed the number
of already consumed numeric slots, including on a rejected value. -/
def written (sets : Sets) (consumed : Nat) : Nat :=
  (((sortedBoundaries sets).take consumed).filter (keep sets)).length

theorem written_le (sets : Sets) (consumed : Nat) :
    written sets consumed ≤ min consumed (sortedBoundaries sets).length := by
  unfold written
  exact (List.length_filter_le ..).trans_eq List.length_take

theorem read_before_write (sets : Sets) (consumed : Nat)
    (next : consumed < (sortedBoundaries sets).length) :
    written sets consumed ≤ consumed ∧ written sets (consumed + 1) < consumed + 2 ∧
      consumed < slots 2 (endpoints sets) := by
  have before := (written_le sets consumed).trans (min_le_left _ _)
  have after := (written_le sets (consumed + 1)).trans (min_le_left _ _)
  have count : (sortedBoundaries sets).length ≤ endpoints sets := by
    unfold sortedBoundaries endpoints
    have sub := RustDebugFullNormalize.dedupAdjacent_sublist (· == ·)
      (RustNfaRepresentatives.sortBoundaries (raw sets))
    exact sub.length_le.trans (by
      have length (ns : List Nat) : (RustNfaRepresentatives.sortBoundaries ns).length = ns.length := by
        have push (n : Nat) (xs : List Nat) :
            (RustNfaRepresentatives.insertBoundary n xs).length = xs.length + 1 := by
          induction xs with
          | nil => rfl
          | cons a rest ih => simp only [RustNfaRepresentatives.insertBoundary]; split <;> simp [ih, Nat.add_assoc]
        induction ns with
        | nil => rfl
        | cons a rest ih => simp [RustNfaRepresentatives.sortBoundaries, push, ih]
      rw [length]
      exact (Trust.Outgoing.raw_size sets).le)
  exact ⟨before, by omega, next.trans_le (count.trans (ReserveTrace.vector_history 2 _).2)⟩

open NativeTarget (History grow)

structure References where
  used : Nat
  capacity : Nat
  deriving DecidableEq, Repr

def References.next (before : References) (row : Nat) : References :=
  ⟨before.used + row, grow before.capacity (before.used + row) 4⟩

def References.cut (before : References) (row : Nat) : Cut :=
  let next := before.next row
  ⟨.references, next.capacity, ForwardRows.prior before.capacity next.capacity, 0, 0, 0, 0⟩

/-- The active transition iterator reports the remainder of its row.
A first unplaced item and that lower hint request the rest of this row. -/
theorem request_from_hint {before : References} {row : Nat}
    (over : before.capacity < before.used + row) :
    before.capacity + 1 + (before.used + row - before.capacity - 1) = before.used + row := by omega

def References.push (before : References) (remaining : Nat) : References :=
  ⟨before.used + 1, if before.used < before.capacity then before.capacity
    else grow before.capacity (before.used + remaining) 4⟩

def References.pushRow (before : References) : Nat → References
  | 0 => before
  | n + 1 => (before.push (n + 1)).pushRow n

/-- The library may wait until the current vector fills before consulting
the active iterator. The row-level allocation recurrence gives the same
capacity as those individual next/size_hint/reserve operations. -/
theorem References.row_exact (before : References) (n : Nat) (within : before.used ≤ before.capacity) :
    before.pushRow n = before.next n := by
  induction n generalizing before with
  | zero =>
    cases before
    simp only [References.pushRow, References.next, Nat.add_zero, grow, ite_eq_left within]
  | succ n ih =>
    let total := before.used + (n + 1)
    have room : total ≤ grow before.capacity total 4 := by
      unfold grow
      split
      · assumption
      · exact (le_max_right _ _).trans (le_max_right _ _)
    by_cases spare : before.used < before.capacity
    · have inside : (before.push (n + 1)).used ≤ (before.push (n + 1)).capacity := by
        simpa only [References.push, ite_eq_left spare] using Nat.succ_le_of_lt spare
      rw [References.pushRow, ih _ inside]
      simp only [References.next, References.push, ite_eq_left spare]
      rw [show before.used + 1 + n = total by omega]
    · have inside : (before.push (n + 1)).used ≤ (before.push (n + 1)).capacity := by
        simp only [References.push, ite_eq_right spare]
        exact (show before.used + 1 ≤ total by omega).trans room
      rw [References.pushRow, ih _ inside]
      simp only [References.next, References.push, ite_eq_right spare]
      rw [show before.used + 1 + n = total by omega]
      change References.mk total (grow (grow before.capacity total 4) total 4) =
        References.mk total (grow before.capacity total 4)
      exact congrArg (References.mk total) (ite_eq_left room)

def collect (before : References) : List Nat → References × List Cut
  | [] => (before, [])
  | row :: rest =>
    let (final, tail) := collect (before.next row) rest
    (final, before.cut row :: tail)

theorem collect_history {ceiling : Nat} {before : References}
    (history : History ceiling before.capacity) (rows : List Nat)
    (enough : before.used + rows.sum ≤ ceiling) :
    History ceiling (collect before rows).1.capacity ∧
    ∀ cut ∈ (collect before rows).2,
      History ceiling cut.references ∧ History ceiling cut.priorReferences ∧
      cut.boundaries = 0 ∧ cut.priorBoundaries = 0 ∧ cut.letters = 0 ∧ cut.priorLetters = 0 := by
  induction rows generalizing before with
  | nil => simpa [collect] using history
  | cons row tail ih =>
    have total : before.used + row + tail.sum ≤ ceiling := by simpa [Nat.add_assoc] using enough
    have next : History ceiling (before.next row).capacity :=
      .reserve history (before.used + row) 4 (by omega) (by decide)
    obtain ⟨final, every⟩ := ih next (show (before.next row).used + tail.sum ≤ ceiling from total)
    refine ⟨final, ?_⟩
    intro cut seen
    rcases List.mem_cons.mp seen with rfl | later
    · refine ⟨next, ?_, rfl, rfl, rfl, rfl⟩
      change History ceiling (ForwardRows.prior before.capacity (before.next row).capacity)
      unfold ForwardRows.prior
      split
      · exact .exact _ (Nat.zero_le _)
      · exact history
    · exact every cut later

theorem collect_initialized (before : References) (rows : List Nat) :
    (collect before rows).1.used = before.used + rows.sum := by
  induction rows generalizing before with
  | nil => simp [collect]
  | cons row rest ih => simp [collect, ih, References.next, Nat.add_assoc]

def boundaryCut (refs used : Nat) : Cut :=
  ⟨.boundaryPush, refs, 0, slots 2 used, if used = 2 then 0 else old (slots 2) used, 0, 0⟩

def filterCut (mode : Collection) (refs numeric before out : Nat) : Cut :=
  match mode with
  | .separate =>
    ⟨.filter, refs, 0, numeric, 0, slots 0 out, ForwardRows.prior (slots 0 before) (slots 0 out)⟩
  | .reuse => ⟨.filter, refs, 0, numeric, 0, 0, 0⟩

def resultSlots (mode : Collection) (sets : Sets) : Nat :=
  match mode with
  | .separate => slots 0 (representatives sets).length
  | .reuse => slots 2 (endpoints sets)

def cuts (mode : Collection) (sets : Sets) (rows : List Nat) : List Cut :=
  let (final, referenceCuts) := collect ⟨0, 0⟩ rows
  let refs := final.capacity
  let n := endpoints sets
  let numeric := slots 2 n
  referenceCuts ++
  ((List.range' 2 (n - 1)).map (boundaryCut refs)) ++
  [⟨.sort, refs, 0, numeric, 0, 0, 0⟩, ⟨.dedup, refs, 0, numeric, 0, 0, 0⟩] ++
  ((List.range ((sortedBoundaries sets).length + 1)).map
    (fun read => filterCut mode refs numeric (written sets (read - 1)) (written sets read))) ++
  [⟨.returned, refs, 0, 0, 0, resultSlots mode sets, 0⟩, ⟨.released, 0, 0, 0, 0, 0, 0⟩]

structure Fits (sets : Sets) (c : Cut) : Prop where
  refs : History sets.length c.references
  priorRefs : History sets.length c.priorReferences
  boundaries : History (endpoints sets) c.boundaries
  priorBoundaries : History (endpoints sets) c.priorBoundaries
  letters : History (endpoints sets) c.letters
  priorLetters : History (endpoints sets) c.priorLetters

theorem Cut.covered (mode : Collection) (sets : Sets) (rows : List Nat)
    (total : rows.sum = sets.length) (c : Cut) (seen : c ∈ cuts mode sets rows) :
    Fits sets c := by
  have writeFits (n : Nat) : written sets n ≤ endpoints sets := by
    have pref := List.take_sublist n (sortedBoundaries sets)
    have full : written sets (sortedBoundaries sets).length = (representatives sets).length := by
      simp only [written, representatives, List.take_length, List.length_map, List.length_attach]
      rfl
    have noMore : written sets n ≤ written sets (sortedBoundaries sets).length := by
      unfold written
      rw [List.take_length]
      exact (pref.filter (keep sets)).length_le
    exact noMore.trans (full.le.trans (RustSearchExpand.length_bound sets))
  have refs := collect_history (before := ⟨0, 0⟩) (.exact 0 (Nat.zero_le sets.length)) rows
    (by simpa using total.le)
  have zeroRef : History sets.length 0 := .exact 0 (Nat.zero_le _)
  have zeroEnd : History (endpoints sets) 0 := .exact 0 (Nat.zero_le _)
  have num : History (endpoints sets) (slots 2 (endpoints sets)) := (ReserveTrace.vector_history ..).1
  unfold cuts at seen
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_range', List.mem_cons,
    List.not_mem_nil, or_false] at seen
  rcases seen with ((((first | ⟨i, hi, rfl⟩) | (rfl | rfl)) | ⟨i, _, rfl⟩) | (rfl | rfl))
  · obtain ⟨cur, prior, a, b, d, e⟩ := refs.2 c first
    exact ⟨cur, prior, a ▸ zeroEnd, b ▸ zeroEnd, d ▸ zeroEnd, e ▸ zeroEnd⟩
  · have n : 2 ≤ endpoints sets := by unfold endpoints; omega
    have bound : i ≤ endpoints sets := by omega
    exact ⟨refs.1, zeroRef, (ReserveTrace.vector_history ..).1.lift bound,
      by simp only [boundaryCut]; split <;> first
        | exact zeroEnd
        | exact ReserveTrace.previous 2 bound,
      zeroEnd, zeroEnd⟩
  · exact ⟨refs.1, zeroRef, num, zeroEnd, zeroEnd, zeroEnd⟩
  · exact ⟨refs.1, zeroRef, num, zeroEnd, zeroEnd, zeroEnd⟩
  · cases mode
    · exact ⟨refs.1, zeroRef, num, zeroEnd, (ReserveTrace.vector_history ..).1.lift (writeFits i),
        by
          simp only [filterCut]
          unfold ForwardRows.prior
          split
          · exact zeroEnd
          · exact (ReserveTrace.vector_history ..).1.lift (writeFits (i - 1))⟩
    · exact ⟨refs.1, zeroRef, num, zeroEnd, zeroEnd, zeroEnd⟩
  · have h : History (endpoints sets) (resultSlots mode sets) := by
      cases mode
      · exact (ReserveTrace.vector_history ..).1.lift (RustSearchExpand.length_bound sets)
      · exact num
    exact ⟨refs.1, zeroRef, zeroEnd, zeroEnd, h, zeroEnd⟩
  · exact ⟨zeroRef, zeroRef, zeroEnd, zeroEnd, zeroEnd, zeroEnd⟩

/-- Reusing a buffer transfers ownership. Its numeric backing is charged
 once throughout filtering and as a scalar result after the transfer. -/
theorem reuse_one_owner (sets : Sets) (refs before out : Nat) :
    let cut := filterCut .reuse refs (slots 2 (endpoints sets)) before out
    cut.boundaries = resultSlots .reuse sets ∧ cut.letters = 0 := ⟨rfl, rfl⟩

def Cut.apply (c : Cut) (base : NativeStorage.Cut) : NativeStorage.Cut :=
  {base with
    references := c.references
    priorReferences := c.priorReferences
    bounds := c.boundaries
    priorBounds := c.priorBoundaries
    letters := c.letters
    priorLetters := c.priorLetters}

open RegexScalarCodec (QueryInput)

def liveCells (input : QueryInput) {q : Query} (st : Store q) (sets : Sets) (water : Nat)
    (cut : Cut) : List Nat :=
  let base := ReserveTrace.project st sets [] 0 water .idle
  PhaseBudget.kept input q ++ (PhaseBudget.fixed q (cut.apply base) ++ PhaseBudget.keyCells st [])

theorem charged_cut {q : Query} {profile : Profile q} {cap : Nat} {s : State q}
    {key : Key q} {sets : Sets} (input : QueryInput) (f : Fees) (aligned : 0 < f.alignment)
    (ready : Ready profile cap s) (valid : Valid q key)
    (read : outgoing q key = some sets) (mode : Collection) {water : Nat}
    (waterFit : water ≤ cap) (rows : List Nat) (total : rows.sum = sets.length)
    (c : Cut) (seen : c ∈ cuts mode sets rows) :
    bill f (liveCells input s.store sets water c) ≤ SearchBlocks.reserve f input q cap := by
  let base := ReserveTrace.project s.store sets [] 0 water .idle
  let actual := c.apply base
  have fit := c.covered mode sets rows total seen
  have modeled : NativeStorage.Realizes cap s.store sets 0 0 base :=
    ReserveTrace.realizes ready.store waterFit sets [] (by simp) 0 .idle
  have realized : NativeStorage.Realizes cap s.store sets 0 (SourceRelation.Resource.LiveStorage.stepWorkspace NativeStorage.policy q) actual :=
    ⟨modeled.buffers, modeled.pad, modeled.priorPad, modeled.copies, modeled.owned,
      fit.refs, fit.priorRefs, fit.boundaries, fit.priorBoundaries, fit.letters, fit.priorLetters,
      Nat.zero_le _⟩
  have keys : actual.allocations.length ≤ 2 * cap + 2 := by
    rw [realized.copies, ready.counts]
    have bound := ready.store.nodesFit
    change s.store.nodes.length ≤ cap at bound
    omega
  have scan := PhaseBudget.scan_cells (q := q) (c := actual) (scratch := [])
    (PhaseBudget.owners_split s.store []) keys (by simp) (by decide)
  have step : actual.payload q ≤ SearchStorage.peak NativeStorage.policy q cap := by
    have h := (SearchStorage.ready_bound NativeStorage.policy ready valid read le_rfl).steps
      actual.rows realized.buffers.allowed
    exact realized.demand.trans h
  apply SearchBlocks.paid aligned
  · change (PhaseBudget.fixed q actual ++ PhaseBudget.keyCells s.store []).sum ≤ _
    simpa only [List.append_nil] using scan.1.trans step
  · have count := (PhaseBudget.live_facts
        (PhaseBudget.fixed q actual ++ PhaseBudget.keyCells s.store [])).2.2
    have backing := SearchBlocks.key_count s.store ([] : ReserveTrace.Local q)
    change (ReserveTrace.owners s.store []).length ≤ _ at keys
    have totalBackings := Nat.mul_le_mul_left (SearchBlocks.arity q) keys
    have fixedLength : (PhaseBudget.fixed q actual).length = 12 := rfl
    simp only [List.length_append, backing, fixedLength] at count
    change (PhaseBudget.live (PhaseBudget.fixed q actual ++ PhaseBudget.keyCells s.store [])).length ≤ _
    unfold SearchBlocks.blockLimit
    omega

def groups : (q : Query) → Key q → Option (List (List RustAstAdapter.CheckedSet))
  | .single graph, key =>
      (RustNfaOutgoing.selectedRows graph.states key).map
        (List.map fun row => row.transitions.map RustNfaArena.Transition.label)
  | .product _ a b, key => do
      let left ← RustNfaOutgoing.selectedRows a.states key.1
      let right ← RustNfaOutgoing.selectedRows b.states key.2
      return (left ++ right).map (fun row => row.transitions.map RustNfaArena.Transition.label)

theorem groups_exact (q : Query) (k : Key q) (sets : Sets)
    (read : outgoing q k = some sets) :
    ∃ rows, groups q k = some rows ∧ rows.flatten = sets := by
  cases q with
  | single graph =>
    change (RustNfaOutgoing.selectedRows graph.states k).map RustNfaOutgoing.labels = some sets at read
    obtain ⟨rows, selected, rfl⟩ := Option.map_eq_some_iff.mp read
    exact ⟨_, by simp [groups, selected], rfl⟩
  | product kind a b =>
    obtain ⟨ls, readL, rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨rs, readR, content⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨lrows, selectedL, rfl⟩ := Option.map_eq_some_iff.mp readL
    obtain ⟨rrows, selectedR, rfl⟩ := Option.map_eq_some_iff.mp readR
    cases content
    refine ⟨(lrows ++ rrows).map (fun row => row.transitions.map RustNfaArena.Transition.label),
      by simp [groups, selectedL, selectedR], ?_⟩
    change RustNfaOutgoing.labels (lrows ++ rrows) = _
    simp [RustNfaOutgoing.labels, List.flatMap_append]

/-- Each site retains its actual active state. The ordered selected
representatives can lead to a timeout or a limit before all are scanned. -/
structure Site (q : Query) where
  active : State q
  parent : Nat
  node : Node q
  labels : Sets

inductive Sites {q : Query} {profile : Profile q} {cap deadline : Nat}
    {clock : RustSearchExpand.ObservationSupply} :
    {s : State q} → {i : Nat} → {r : Report q} →
    DriverTrace profile cap deadline clock s i r → List (Site q) → Prop
  | exhausted (ready) (queue) (empty) : Sites (.exhausted _ _ ready queue empty) []
  | headTimeout (visit) (expired) : Sites (.headTimeout visit expired) []
  | found (visit) (fetched) (reconstructed) (bad) : Sites (.found visit fetched reconstructed bad) []
  | expansionTimeout {s active after : State q} {i : Nat} {suffix : List Scalar}
      {node : Node q} {labels : Sets}
      (visit : RustSearchDriver.HeadVisit profile cap i s active)
      (fetched : nodeAt active.store i = some node) (read : outgoing q node.key = some labels)
      (scan : PrefixTrace profile cap i deadline clock active (representatives labels) (.timeout after suffix)) :
      Sites (.expansionTimeout visit fetched read scan) [⟨active, i, node, labels⟩]
  | stateLimit {s active after : State q} {i : Nat} {suffix : List Scalar}
      {node : Node q} {labels : Sets}
      (visit : RustSearchDriver.HeadVisit profile cap i s active)
      (fetched : nodeAt active.store i = some node) (read : outgoing q node.key = some labels)
      (scan : PrefixTrace profile cap i deadline clock active (representatives labels) (.limit after suffix)) :
      Sites (.stateLimit visit fetched read scan) [⟨active, i, node, labels⟩]
  | advance {s active after : State q} {i : Nat} {r : Report q} {node : Node q} {labels : Sets}
      (visit : RustSearchDriver.HeadVisit profile cap i s active)
      (fetched : nodeAt active.store i = some node)
      (rejected : semanticBad q profile (meaning q node.key) = false)
      (read : outgoing q node.key = some labels)
      (scan : PrefixTrace profile cap i deadline clock active (representatives labels) (.complete after))
      (rest : DriverTrace profile cap deadline clock after (i + 1) r)
      {xs} (tail : Sites rest xs) :
      Sites (.advance visit fetched rejected read scan rest) (⟨active, i, node, labels⟩ :: xs)

open Trust.Outgoing (observed)

def Site.Paid {q : Query} (program : Trust.Outgoing.Program) (f : Fees) (input : QueryInput)
    (cap : Nat) (st : Site q) : Prop :=
  observed program q st.node.key =
      some ⟨st.labels.length, endpoints st.labels, (representatives st.labels).length⟩ ∧
    Trust.Outgoing.letters program q st.node.key = some (representatives st.labels) ∧
    st.labels.length ≤ SourceRelation.Resource.LiveStorage.labelCeiling q ∧
    endpoints st.labels ≤ RustSearchResources.fanout q ∧
    (∀ n ∈ raw st.labels, n < 2^32) ∧
    ∃ rows, groups q st.node.key = some rows ∧ rows.flatten = st.labels ∧
      ∀ w, w ≤ cap → ∀ mode c, c ∈ cuts mode st.labels (rows.map List.length) →
        bill f (liveCells input st.active.store st.labels w c) ≤ SearchBlocks.reserve f input q cap

theorem Site.paid {q : Query} {profile : Profile q} {cap : Nat} {st : Site q}
    {mir : String} {program : Trust.Outgoing.Program} (decoded : Trust.Outgoing.decode mir = some program)
    (f : Fees) (input : QueryInput) (aligned : 0 < f.alignment)
    (safe : Ready profile cap st.active) (fetched : nodeAt st.active.store st.parent = some st.node)
    (read : outgoing q st.node.key = some st.labels) :
    st.Paid program f input cap := by
  have resident : st.node.key ∈ allocatedKeys st.active.store :=
    List.mem_map_of_mem (List.mem_of_getElem? fetched)
  have valid := safe.store.admitted _ ((safe.store.synchronized _).mpr (.inl resident))
  refine ⟨Trust.Outgoing.observed_exact decoded profile read, ?_,
    SourceRelation.Resource.LiveStorage.label_count_bound _ _ _ valid read,
    RustSearchResources.outgoing_bound _ _ _ valid read,
    raw_words _ (Trust.Outgoing.admission profile read), ?_⟩
  · rw [Trust.Outgoing.letters_exact decoded profile, read]
    rfl
  · obtain ⟨rows, selected, grouped⟩ := groups_exact _ _ _ read
    refine ⟨rows, selected, grouped, fun w waterFit mode c seen => ?_⟩
    have total : (rows.map List.length).sum = st.labels.length := by rw [← grouped, List.length_flatten]
    exact charged_cut input f aligned safe valid read mode waterFit _ total c seen

theorem all_sites {q : Query} {profile : Profile q} {cap deadline i : Nat}
    {clock : RustSearchExpand.ObservationSupply} {s : State q} {r : Report q}
    (walk : DriverTrace profile cap deadline clock s i r)
    {mir : String} {program : Trust.Outgoing.Program} (decoded : Trust.Outgoing.decode mir = some program)
    (f : Fees) (input : QueryInput) (aligned : 0 < f.alignment) :
    ∃ xs, Sites walk xs ∧ ∀ x ∈ xs, x.Paid program f input cap := by
  induction walk with
  | exhausted _ _ ready queue empty => exact ⟨[], .exhausted ready queue empty, by simp⟩
  | headTimeout visit expired => exact ⟨[], .headTimeout visit expired, by simp⟩
  | found visit fetched word bad => exact ⟨[], .found visit fetched word bad, by simp⟩
  | expansionTimeout visit fetched read scan =>
    exact ⟨_, .expansionTimeout visit fetched read scan, by
      intro x member
      have eq := List.mem_singleton.mp member
      subst x
      exact Site.paid decoded f input aligned visit.ready fetched read⟩
  | stateLimit visit fetched read scan =>
    exact ⟨_, .stateLimit visit fetched read scan, by
      intro x member
      have eq := List.mem_singleton.mp member
      subst x
      exact Site.paid decoded f input aligned visit.ready fetched read⟩
  | advance visit fetched rejected read scan rest ih =>
    obtain ⟨xs, sites, paid⟩ := ih
    exact ⟨_, .advance visit fetched rejected read scan rest sites, by
      intro x member
      rcases List.mem_cons.mp member with rfl | later
      · exact Site.paid decoded f input aligned visit.ready fetched read
      · exact paid x later⟩

open BudgetedHeaders (Limit Ran)
open HeaderRoute (Launch)
open MeteredRoute (Price)
open RouteEnvelope (env)
open RelationEvidence

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
  {early : Bool} {a : Limit} {l : Launch} {p : Price} {lim : Schema.Limits}
  {raw : List ClockSites.Reading} {pk : CommandTrace.Packet}

def Walked (pg : CheckedReceipts.Program pin) (a : Limit) (l : Launch) (p : Price)
    (pk : CommandTrace.Packet) : Prop :=
  let ctx := env pin l.route
  let pipeline := pg.guarded.image.pipeline
  let f := (JoinedBlocks.limit pin a l).fees
  ∃ trace : Clock.Trace, ∃ report : Report p.graphs.query, ∃ start : State p.graphs.query,
    ∃ walk : DriverTrace p.graphs.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat trace.clock start 0 report,
      pk.result.reply = RustNfaBackend.project p.graphs.profile report ∧ pk.clock = trace ∧
      ∃ xs, Sites walk xs ∧ ∀ x ∈ xs, x.Paid pipeline.labels f p.input ctx.cfg.cap.toNat

theorem walked (covered : JoinedBlocks.Covered (pg := pg) pin early a l p lim pk)
    (ok : JoinedBlocks.permits pin early a l p = true) :
    Walked pg a l p pk := by
  obtain ⟨trace, report, reply, clock, paid⟩ := covered.walk
  obtain ⟨start, walk, _⟩ := paid.initial
  exact ⟨trace, report, start, walk, reply, clock,
    all_sites walk pg.guarded.image.pipeline.outgoing _ _ (JoinedBlocks.rooms ok).aligned⟩

theorem verify_sound {io : Emit.Service} {file : ByteArray} {claim : Delivery.Seen}
    (price : FrontendBlocks.quote pg l a.fees = some p)
    (ok : JoinedBlocks.verify pg early a lim l p io raw file claim = true) :
    ∃ pk, Ran pg lim l raw pk ∧ file = pk.file ∧ IntegratedRoute.delivered pin early l io pk = claim ∧
      ForwardRowRoute.Covered (pg := pg) pin early a l p lim pk ∧ Walked pg a l p pk := by
  obtain ⟨pk, ran, bytes, delivered, rows⟩ := ForwardRowRoute.verify_sound price ok
  exact ⟨pk, ran, bytes, delivered, rows, walked rows.joined (JoinedBlocks.verify_iff.mp ok).1⟩

end RegexRel.SourceMatch.Resource.ForwardRepresentativeStorage
