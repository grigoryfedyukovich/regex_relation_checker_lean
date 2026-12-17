module

public import RegexRel.RustControllerClock
public import RegexRel.RustSearchSideEnvelope

@[expose] public section

namespace RegexRel.RustCostedResources

open RustAstAdapter RustSearchMachine RustSearchRegion
open RustSearchResources (fanout)
open RustSearchSideEnvelope (keyCells)

/-- All quantities here count logical visits or cells. An operation counts one
charged cell, edge, endpoint comparison, queue action, or observation. The
model uses a comparison-table bound for representative ordering and charges
sequential visited lookup. No physical object layout or allocator is assumed. -/
structure QuerySize where
  states : Nat
  edges : Nat
  intervals : Nat

def querySize : Query → QuerySize
  | .single nfa =>
    ⟨nfa.states.length, RustNfaArena.edgeCount nfa.states,
      RustNfaOutgoing.intervals (RustNfaOutgoing.labels nfa.states)⟩
  | .product _ left right =>
    ⟨left.states.length + right.states.length,
      RustNfaArena.edgeCount left.states + RustNfaArena.edgeCount right.states,
      RustNfaOutgoing.intervals (RustNfaOutgoing.labels left.states) +
        RustNfaOutgoing.intervals (RustNfaOutgoing.labels right.states)⟩

def closeAndMove (size : QuerySize) : Nat :=
  1 + 2 * size.states + 2 * size.edges + size.intervals

def representatives (size : QuerySize) : Nat :=
  let endpoints := 2 + 2 * size.intervals
  size.states + size.edges + endpoints * (endpoints + size.intervals + 1)

def lookup (keys keyWidth : Nat) : Nat := keys * (1 + keyWidth)

def searchOperations {query : Query} (cap : Nat) (report : RustSearchDriver.Report query) : Nat :=
  let size := querySize query
  report.after.store.nodes.length * (1 + representatives size) +
    report.after.generated * (1 + closeAndMove size + lookup (cap + 1) size.states) +
    report.after.observations

def searchLimit (query : Query) (cap : Nat) : Nat :=
  let size := querySize query
  cap * (1 + representatives size) +
    (cap * fanout query) * (1 + closeAndMove size + lookup (cap + 1) size.states) +
    cap * (fanout query + 1)

def compileOperations (word : Nat) (source : Expr) : Nat :=
  (RustSourceCandidates.subexprs source).length + RustNfaCompile.stateCost word source +
    RustNfaCompile.edgeCost word source

/-- One frame per source node and a conservative comparison table with
full-key comparisons at each possible alternative-sort position. -/
def normalizeOperations (sourceNodes sortWidth : Nat) : Nat :=
  sourceNodes * (1 + sortWidth * sortWidth * (1 + sourceNodes))

def keyPayload {query : Query} (keys : List (Key query)) : Nat :=
  (keys.map (keyCells query)).sum

def keyHeader : Query → Nat
  | .single _ => 1
  | .product .. => 2

/-- A declared fixed-word encoding has one list count, one length per
component of every key, and one cell per numeric state index. -/
def certificateBytes {query : Query} (wordBytes : Nat) (keys : List (Key query)) : Nat :=
  wordBytes * (1 + keys.length * keyHeader query + keyPayload keys)

def checkerOperations {query : Query} (keys : List (Key query)) : Nat :=
  let size := querySize query
  let width := size.states + keyPayload keys
  let membership := lookup keys.length width
  keyPayload keys + (keys.length + 2) * membership +
    keys.length * (1 + representatives size +
      fanout query * (closeAndMove size + membership))

def checkerScratch (query : Query) : Nat :=
  (querySize query).states + (querySize query).edges + fanout query

structure CheckerBudget where
  inputBytes : Nat
  operations : Nat
  scratch : Nat

/-- Fail closed before producing any acceptance receipt if work, input bytes
or scratch are unavailable. The successful branch runs the entire checker. -/
def checkWithin {query : Query} (profile : Profile query) (wordBytes : Nat)
    (keys : List (Key query)) (budget : CheckerBudget) : Bool :=
  decide (0 < wordBytes ∧ certificateBytes wordBytes keys ≤ budget.inputBytes ∧
    checkerOperations keys ≤ budget.operations ∧ checkerScratch query ≤ budget.scratch) &&
    checkCover profile keys

theorem checker_acceptance {query : Query} (profile : Profile query) (wordBytes : Nat)
    (keys : List (Key query)) (budget : CheckerBudget) :
    checkWithin profile wordBytes keys budget = true ↔
      0 < wordBytes ∧ certificateBytes wordBytes keys ≤ budget.inputBytes ∧
      checkerOperations keys ≤ budget.operations ∧ checkerScratch query ≤ budget.scratch ∧
      CoverSpec profile keys := by
  simp only [checkWithin, Bool.and_eq_true, decide_eq_true_eq, checkCover_iff]
  exact ⟨fun ⟨⟨a, b, c, d⟩, e⟩ => ⟨a, b, c, d, e⟩,
    fun ⟨a, b, c, d, e⟩ => ⟨⟨a, b, c, d⟩, e⟩⟩

theorem key_payload_bound {query : Query} (keys : List (Key query))
    (valid : ∀ key ∈ keys, Valid query key) :
    keyPayload keys ≤ keys.length * stateCount query := by
  induction keys with
  | nil => simp [keyPayload]
  | cons key rest ih =>
    have head := RustSearchSideEnvelope.valid_key_cells query key (valid key (by simp))
    have tail := ih (fun k member => valid k (List.mem_cons_of_mem _ member))
    simp only [keyPayload, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    exact (Nat.add_le_add head tail).trans_eq (Nat.add_comm _ _)

theorem certificate_byte_bound {query : Query} (profile : Profile query) (wordBytes : Nat)
    (keys : List (Key query)) (passed : checkCover profile keys = true) :
    certificateBytes wordBytes keys ≤
      wordBytes * (1 + keys.length * (keyHeader query + stateCount query)) := by
  unfold certificateBytes
  rw [Nat.mul_add keys.length, ← Nat.add_assoc]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (key_payload_bound keys ((checkCover_iff profile keys).mp passed).valid) _)

theorem witness_byte_bound (word : List Scalar) :
    (RustSearchWitness.encode word).utf8ByteSize ≤ 4 * word.length := by
  induction word with
  | nil => decide
  | cons head rest ih =>
    have split : RustSearchWitness.encode (head :: rest) =
        String.singleton (RustDebugChar.toChar head) ++ RustSearchWitness.encode rest := by
      change String.ofList ([RustDebugChar.toChar head] ++ rest.map RustDebugChar.toChar) = _
      rw [String.ofList_append]
      rfl
    rw [split, String.utf8ByteSize_append, String.utf8ByteSize_singleton]
    have first := (RustDebugChar.toChar head).utf8Size_le_four
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
    exact (Nat.add_le_add first ih).trans_eq (Nat.add_comm _ _)

/-- Shared source storage stays live. Setup layouts include both old/new
normalizer buffers and both construction arenas. The retained compiled NFA
pair is counted once in each later phase. A certificate can be dropped
before search; the boundary and closure buffers are reusable in each phase. -/
def peakCells (query : Query) (cap sourceStore normalizedStore sortScratch certificateCells : Nat) : Nat :=
  let size := querySize query
  let arena := size.states + size.edges + size.intervals
  let setup := normalizedStore + sortScratch + arena
  let check := normalizedStore + arena + certificateCells + checkerScratch query
  let search := normalizedStore + arena + checkerScratch query + 3 * cap + 1 + (cap + 1) * size.states
  let encoding := search + cap + 4 * cap
  sourceStore + max setup (max check (max search encoding))

theorem observed_storage {query : Query} {profile : Profile query} {cap : Nat}
    (report : RustSearchDriver.Report query) (safe : RustSearchDriver.StoreSafe profile cap report) :
    report.after.store.queue.length ≤ cap ∧ report.after.store.visited.length ≤ cap + 1 ∧
    keyPayload report.after.store.visited ≤ (cap + 1) * stateCount query := by
  obtain ⟨pending, wf⟩ : ∃ pending,
      RustSearchStorage.StoreWF (RustSearchStorage.forCap cap) report.after.store pending := by
    cases report with
    | mk reason after =>
      cases reason
      case stateLimit => obtain ⟨key, checked⟩ := safe.1; exact ⟨some key, checked⟩
      all_goals exact ⟨none, safe.store⟩
  exact ⟨wf.queueFits, wf.keysFit,
    (key_payload_bound _ wf.admitted).trans (Nat.mul_le_mul_right _ wf.keysFit)⟩

theorem execution_and_checker_cost_bounds {query : Query} (profile : Profile query)
    (cap deadline wordLimit : Nat) (clock : RustSearchExpand.ObservationSupply)
    (report : RustSearchDriver.Report query) (positive : 0 < cap)
    (room : cap * fanout query ≤ wordLimit) (ran : RustSearchDriver.run profile cap deadline clock = some report)
    (keys : List (Key query)) (wordBytes : Nat) (budget : CheckerBudget)
    (certified : checkWithin profile wordBytes keys budget = true) :
    searchOperations cap report ≤ searchLimit query cap ∧
    certificateBytes wordBytes keys ≤ budget.inputBytes ∧ checkerOperations keys ≤ budget.operations ∧
    checkerScratch query ≤ budget.scratch ∧
    certificateBytes wordBytes keys ≤ wordBytes * (1 + keys.length * (keyHeader query + stateCount query)) ∧
    report.after.store.queue.length ≤ cap ∧ report.after.store.visited.length ≤ cap + 1 ∧
    keyPayload report.after.store.visited ≤ (cap + 1) * stateCount query := by
  obtain ⟨nodes, generated, observed, _, safe⟩ :=
    RustSearchResources.run_resource_bounds profile cap deadline wordLimit clock positive room report ran
  obtain ⟨_, input, work, scratch, cover⟩ := (checker_acceptance profile wordBytes keys budget).mp certified
  refine ⟨?_, input, work, scratch,
    certificate_byte_bound profile wordBytes keys ((checkCover_iff profile keys).mpr cover),
    observed_storage report safe⟩
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ nodes) (Nat.mul_le_mul_right _ generated)) observed

theorem poll_gap_bound (schedule : RustControllerClock.Schedule) (template call : RustSearchCallbacks.SearchBudget)
    (index previous next maximumGap : Nat)
    (order : RustControllerClock.Ordered schedule index)
    (admission : RustControllerClock.budget schedule template index = some call)
    (timely : call.clock previous < call.deadline)
    (gap : (schedule.dispatch index).observations next ≤
      (schedule.dispatch index).observations previous + maximumGap) :
    (schedule.dispatch index).observations next <
      RustControllerClock.globalDeadline schedule + RustControllerClock.slack schedule index + maximumGap :=
  gap.trans_lt (Nat.add_lt_add_right
    ((RustControllerClock.local_poll_correspondence schedule template call index order admission previous).mp timely)
    maximumGap)

end RegexRel.RustCostedResources
