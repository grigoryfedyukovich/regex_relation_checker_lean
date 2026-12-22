module

public import RegexRel.SourceMatch.Trust.LabelPublicMatch

/-! A label is copied in order into a logical owned array at preparation.
Transition lookup reads that array. It never reconstructs it from the
source interval list. Row, transition and interval indices identify the
original compiler output. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MaterializedLabel

open PackedArena (Graph)
open RustNfaArena (Transition Resources)
open MatchRelA1MirDecode (Lookup)
open PackedStepState (Frame Scan)
open PackedCursor (walk)

def append (out : Array Interval) : List Interval → Array Interval
  | [] => out
  | interval :: rest => append (out.push interval) rest

theorem append_exact (out : Array Interval) (items : List Interval) :
    (append out items).toList = out.toList ++ items := by
  induction items generalizing out with
  | nil => simp [append]
  | cons i rest ih => simp [append, ih, List.append_assoc]

structure Edge where
  source : Transition
  intervals : Array Interval

def Edge.pack (edge : Transition) : Edge :=
  ⟨edge, append #[] edge.label.val⟩

theorem Edge.intervals_exact (edge : Transition) :
    (Edge.pack edge).intervals = edge.label.val.toArray := by
  apply Array.toList_inj.mp
  simp [Edge.pack, append_exact]

def Edge.lookup (p : Lookup) (edge : Edge) (scalar : Scalar) : Option Bool :=
  (PackedLabel.run p edge.intervals scalar).bind (·.caller.2.toOption)

theorem Edge.lookup_exact (p : Lookup) (edge : Transition) (scalar : Scalar) :
    (Edge.pack edge).lookup p scalar = PackedLabel.contains p edge.label scalar := by
  simp only [Edge.lookup, Edge.intervals_exact, PackedLabel.contains]

structure Receiver where
  graph : Graph
  transitions : Array (Array Edge)

def prepare (g : Graph) : Receiver :=
  ⟨g, g.rows.map (fun row => row.transitions.map Edge.pack)⟩

theorem row_exact (g : Graph) (i : Nat) :
    (prepare g).transitions[i]? = g.rows[i]?.map (fun row => row.transitions.map Edge.pack) := by
  simp [prepare]

def Receiver.edge (r : Receiver) (row transition : Nat) : Option Edge :=
  r.transitions[row]?.bind (fun items => items[transition]?)

theorem edge_exact (g : Graph) (row transition : Nat) :
    (prepare g).edge row transition =
      (g.rows[row]?.bind (fun r => r.transitions[transition]?)).map Edge.pack := by
  rw [Receiver.edge, row_exact]
  cases g.rows[row]? <;> simp

theorem interval_origin (g : Graph) (row transition interval : Nat) :
    ((prepare g).edge row transition).bind (fun edge => edge.intervals[interval]?) =
      g.rows[row]?.bind (fun r => r.transitions[transition]?.bind
        (fun edge => edge.label.val[interval]?)) := by
  rw [edge_exact]
  cases g.rows[row]? with
  | none => rfl
  | some r =>
    cases eq : r.transitions[transition]? <;> simp [eq, Edge.intervals_exact]

theorem interval_bounds {rs : Resources} {g : Graph} (wf : RustNfaArena.NfaWF rs g.unpack)
    {i j : Nat} {edge : Edge} (found : (prepare g).edge i j = some edge) :
    edge.intervals.size ≤ 0x110000 ∧
      (∀ (k : Nat) (interval : Interval), edge.intervals[k]? = some interval →
        interval.lo ≤ interval.hi ∧ interval.hi < 2^32) := by
  rw [edge_exact] at found
  obtain ⟨transition, original, rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨row, read, stored⟩ := Option.bind_eq_some_iff.mp original
  have admitted := LabelPublicMatch.stored_label wf read (Array.mem_of_getElem? stored)
  obtain ⟨count, ends⟩ := MatchRelD2MirFromExpr.admitted_label_width _ admitted
  rw [Edge.intervals_exact, List.size_toArray]
  refine ⟨count, ?_⟩
  intro k interval indexed
  rw [List.getElem?_toArray] at indexed
  have valid := ends interval (List.mem_of_getElem? indexed)
  exact ⟨valid.1, valid.2.trans_lt (by decide)⟩

/-- Midpoint and final predicate calls have their original compiled
row, transition and interval coordinates. The guarded predecessor reads
that same array at the exact index selected by the captured lookup. -/
theorem lookup_provenance {mir : String} (c : PackedLabel.Certificate mir) (g : Graph)
    {i j : Nat} {edge : Edge} (found : (prepare g).edge i j = some edge) (scalar : Scalar) :
    ∃ result, PackedLabel.run c.program edge.intervals scalar = some result ∧
      result.caller.2 = .ok (RustIntervals.test edge.source.label.val scalar) ∧
      result.probes.length = RustBinarySearch.comparisonCount edge.intervals.size ∧
      (∀ probe ∈ result.probes, ∃ interval,
        edge.intervals[probe.index]? = some interval ∧
        (g.rows[i]?.bind fun row => row.transitions[j]?.bind
          (fun tr => tr.label.val[probe.index]?)) = some interval ∧
        Execution.invoke c.program ⟨Execution.bindPredicate scalar.val⟩ ⟨interval⟩ = probe.bit) ∧
      (let cut := c.program.cut edge.source.label.val scalar
       0 < cut → ∃ interval, edge.intervals[cut - 1]? = some interval ∧
         (g.rows[i]?.bind fun row => row.transitions[j]?.bind (fun tr => tr.label.val[cut - 1]?)) =
           some interval ∧
         Execution.Event.index (cut - 1) true ∈ result.caller.1 ∧
         Execution.Event.endpoint interval.hi (decide (interval.hi ≥ scalar.val)) ∈ result.caller.1) := by
  have indexed := fun k => interval_origin g i j k
  simp only [found, Option.bind_some] at indexed
  rw [edge_exact] at found
  obtain ⟨original, _, rfl⟩ := Option.map_eq_some_iff.mp found
  have arrayExact := Edge.intervals_exact original
  obtain ⟨result, ran, caller, reads, count⟩ := PackedLabel.run_exact original.label scalar
  rw [← arrayExact] at ran reads
  rw [c.exactProgram]
  refine ⟨result, ran, ?_, ?_, ?_, ?_⟩
  · rw [caller]
    exact Representatives.contains_exact original.label scalar
  · simpa only [arrayExact, List.size_toArray] using count
  · intro probe member
    obtain ⟨inside, agrees⟩ := reads probe member
    have valid : probe.index < (Edge.pack original).intervals.size := by
      simpa only [arrayExact, List.size_toArray] using inside
    have hit := getElem?_pos (Edge.pack original).intervals probe.index valid
    refine ⟨_, hit, (indexed _).symm.trans hit, ?_⟩
    rw [PackedLabel.probe, hit, Option.map_some, Option.some.injEq] at agrees
    exact agrees
  · dsimp only
    intro positive
    obtain ⟨interval, read, _, trace⟩ := Execution.captured_positive original.label.val scalar positive
    have hit : (Edge.pack original).intervals[MatchRelA1MirCaptured.captured.cut original.label.val scalar - 1]? =
        some interval := by
      simpa only [arrayExact, List.getElem?_toArray] using read
    refine ⟨interval, hit, (indexed _).symm.trans hit, ?_⟩
    rw [caller]
    change _ ∈ Execution.runTrace _ _ _ ∧ _ ∈ Execution.runTrace _ _ _
    rw [trace]
    simp [Edge.pack]

theorem lookup_budget {mir : String} (c : PackedLabel.Certificate mir) {rs : Resources} {g : Graph}
    (wf : RustNfaArena.NfaWF rs g.unpack) {i j : Nat} {edge : Edge}
    (found : (prepare g).edge i j = some edge) (scalar : Scalar)
    {result : PackedLabel.Run} (ran : PackedLabel.run c.program edge.intervals scalar = some result) :
    result.probes.length ≤ 22 := by
  obtain ⟨checked, observed, _, count, _, _⟩ := lookup_provenance c g found scalar
  rw [ran, Option.some.injEq] at observed
  rw [observed, count]
  exact (Partition.comparison_budget _ 21).mpr ((interval_bounds wf found).1.trans (by decide))

def visit (p : EdgeRoute.Program) (label : Lookup) (slots : Nat) (scalar : Scalar)
    (edge : Edge) : Frame → Scan :=
  PackedStepState.visit p (fun _ s => edge.lookup label s) slots scalar edge.source

theorem visit_exact (p : EdgeRoute.Program) (label : Lookup) (slots : Nat) (scalar : Scalar)
    (edge : Transition) (f : Frame) :
    visit p label slots scalar (Edge.pack edge) f =
      PackedStepState.visit p (PackedLabel.contains label) slots scalar edge f := by
  simp only [visit, PackedStepState.visit, show (Edge.pack edge).source = edge from rfl,
    Edge.lookup_exact]

private theorem walk_map {α β γ : Type} (xs : Array α) (pack : α → β)
    (stop : Nat → γ) (step : Nat → β → (Unit → γ) → γ) (fuel index : Nat) :
    walk (xs.map pack) stop step fuel index =
      walk xs stop (fun i item next => step i (pack item) next) fuel index := by
  induction fuel generalizing index with
  | zero => rfl
  | succ fuel ih =>
    rw [walk, walk, Array.getElem?_map]
    cases xs[index]? <;> simp only [Option.map_none, Option.map_some, ih]

def scan (p : EdgeRoute.Program) (label : Lookup) (slots : Nat) (scalar : Scalar)
    (edges : Array Edge) : Frame → Scan :=
  walk edges (fun _ (f : Frame) => (⟨[12,13], .ok f⟩ : Scan))
    (fun _ edge next f => ((visit p label slots scalar edge f).follow
      (fun frame => next () frame)).prepend [12,13]) edges.size 0

theorem scan_exact (p : EdgeRoute.Program) (label : Lookup) (slots : Nat) (scalar : Scalar)
    (edges : Array Transition) :
    scan p label slots scalar (edges.map Edge.pack) =
      PackedStepState.scan p (PackedLabel.contains label) slots scalar edges := by
  unfold scan PackedStepState.scan
  simp only [Array.size_map, walk_map, visit_exact]

def collect (p : EdgeRoute.Program) (label : Lookup) (r : Receiver) (slots : Nat)
    (scalar : Scalar) (origins : Array Nat) : Frame → Scan :=
  walk origins (fun _ (f : Frame) => (⟨[5,6], .ok f⟩ : Scan))
    (fun _ origin next f =>
      match r.transitions[origin]? with
      | none => ⟨[5,6,8], .error (.origin origin,f)⟩
      | some edges => ((scan p label slots scalar edges f).follow
          (fun frame => next () frame)).prepend [5,6,8,10,11]) origins.size 0

theorem collect_exact (p : EdgeRoute.Program) (label : Lookup) (g : Graph) (slots : Nat)
    (scalar : Scalar) (origins : Array Nat) :
    collect p label (prepare g) slots scalar origins =
      PackedStepState.collect p (PackedLabel.contains label) g slots scalar origins := by
  unfold collect PackedStepState.collect
  congr 1
  funext index origin next f
  rw [row_exact]
  cases g.rows[origin]? <;> simp only [Option.map_none, Option.map_some, scan_exact]

def execute (p : EdgeRoute.Program) (graph : GraphRoute.Program) (label : Lookup)
    (r : Receiver) (slots : Nat) (ids : Array Nat) (scalar : Scalar) : PackedStepState.Execution :=
  let n := r.graph.rows.size
  let scanned := collect p label r slots scalar ids ⟨Array.replicate n p.fill, #[]⟩
  let entered := [0,1,2,3,4] ++ scanned.blocks
  match scanned.value with
  | .error (fault,frame) => ⟨entered, .scanStopped fault frame⟩
  | .ok frame =>
    let closed := PackedCursor.closeTrace graph r.graph slots (.owned frame.targets)
    match closed with
    | .done blocks result => ⟨entered ++ [9,20,21], .returned blocks result⟩
    | stopped => ⟨entered ++ [9], .closureStopped frame.seen stopped⟩

theorem execute_exact (p : EdgeRoute.Program) (graph : GraphRoute.Program) (label : Lookup)
    (g : Graph) (slots : Nat) (ids : Array Nat) (scalar : Scalar) :
    execute p graph label (prepare g) slots ids scalar =
      PackedStepState.execute p graph (PackedLabel.contains label) g slots ids scalar := by
  unfold execute PackedStepState.execute
  simp only [show (prepare g).graph = g from rfl, collect_exact]
  rfl

end RegexRel.SourceMatch.Trust.MaterializedLabel
