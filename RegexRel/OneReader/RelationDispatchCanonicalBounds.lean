import RegexRel.OneReader.RelationDispatchProductCanonicalPrefix
import RegexRel.RustCostedBuilderPreflightBudget

/-! Canonical sizing alone implies every relation worker's machine-word
counter bound. No measured search result or independently assumed
graph-specific fanout appears in the admission. -/
namespace RegexRel.OneReader.RelationDispatch
open RustNfaArena (Nfa Arena Transition edgeCount NfaWF labelAdmitted)
open RustNfaOutgoing (labels intervals)
open RustSearchMachine (ProductQuery)
open RustSearchResources (fanout globalIntervals)
open TimedWorker (graphReserve canonicalGraph)
open MatchRelG3RawNfa (NativeConfig)
open RustParserRecursive (Parsed)
open SourceMatch.Trust
open SourceMatch.Size (required)
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

theorem canonical_row_intervals (edges : List Transition)
    (admitted : ∀ edge ∈ edges, labelAdmitted edge.label = true) :
    intervals (edges.map Transition.label) ≤ 0x110000 * edges.length := by
  induction edges with
  | nil => simp [intervals]
  | cons first tail ih =>
    have one := RustCostedBuilderPreflightBudget.unicode_label_length_bound
      first.label (admitted first List.mem_cons_self)
    have rest := ih (fun edge member => admitted edge (List.mem_cons_of_mem _ member))
    simp only [intervals, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at rest ⊢
    omega

theorem canonical_arena_intervals (rows : Arena)
    (admitted : ∀ row ∈ rows, ∀ edge ∈ row.transitions, labelAdmitted edge.label = true) :
    intervals (labels rows) ≤ 0x110000 * edgeCount rows := by
  induction rows with
  | nil => simp [labels, intervals, edgeCount]
  | cons first tail ih =>
    have one := canonical_row_intervals first.transitions (admitted first List.mem_cons_self)
    have rest := ih (fun row member => admitted row (List.mem_cons_of_mem _ member))
    simp only [labels, List.flatMap_cons, intervals, List.map_append, List.sum_append,
      edgeCount, List.map_cons, List.sum_cons, Nat.mul_add] at one rest ⊢
    omega

theorem canonical_graph_intervals {cfg : NativeConfig} {pattern : String} {tree : Parsed} {g : Nfa} {n : Nat}
    (parsed : SourceMatch.Guarded.parse cfg pattern = .ok tree)
    (sized : required tree.expr cfg.cap.toNat = .ok n)
    (small : cfg.cap.toNat ≤ 2^20)
    (built : SourceMatch.Build.run (ArenaPlan.reserve tree) tree = some g) :
    intervals (labels g.states) ≤ 0x110000 * (2*cfg.cap.toNat) := by
  obtain ⟨actual,ran,wf,exactReserve,_⟩ := canonicalGraph parsed sized small
  rw [built] at ran
  cases ran
  have valid : NfaWF (graphReserve g) g := exactReserve.symm ▸ wf
  obtain ⟨count,cap⟩ := SourceMatch.Size.required_sound sized
  have edges : edgeCount g.states = RustNfaCompile.edgeCost MatchRelG3CliEndpoint.wordMax tree.expr :=
    congrArg RustNfaArena.Resources.edgeSlots exactReserve
  have edgeBound := RustNfaCompile.uniform_edge_bound MatchRelG3CliEndpoint.wordMax tree.expr
  rw [← edges,← count] at edgeBound
  exact (canonical_arena_intervals _ valid.labels).trans (Nat.mul_le_mul_left _ (edgeBound.trans (Nat.mul_le_mul_left _ cap)))

theorem canonical_product_counter {cfg worker : NativeConfig} {left right : String} {lt rt : Parsed}
    {lg rg : Nfa} {ln rn build : Nat} (q : ProductQuery)
    (small : cfg.cap.toNat ≤ 2^20)
    (lp : SourceMatch.Guarded.parse cfg left = .ok lt) (rp : SourceMatch.Guarded.parse cfg right = .ok rt)
    (ls : required lt.expr cfg.cap.toNat = .ok ln) (rs : required rt.expr cfg.cap.toNat = .ok rn)
    (lb : SourceMatch.Build.run (ArenaPlan.reserve lt) lt = some lg)
    (rb : SourceMatch.Build.run (ArenaPlan.reserve rt) rt = some rg)
    (funded : SourceMatch.Guarded.remaining cfg build = some worker) :
    worker.cap.toNat * fanout (.product q lg rg) < 2^64 := by
  have li := canonical_graph_intervals lp ls small lb
  have ri := canonical_graph_intervals rp rs small rb
  have wb := (SourceMatch.Guarded.remaining_some funded).2.2.1
  rw [wb]
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul small (show fanout (.product q lg rg) ≤ 2+2*(0x110000*(2*2^20)+0x110000*(2*2^20)) from ?_))
    (by decide)
  have lim : 0x110000 * (2*cfg.cap.toNat) ≤ 0x110000 * (2*2^20) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ small)
  simp only [fanout,globalIntervals]
  omega

theorem canonical_single_counter {cfg worker : NativeConfig} {pattern : String} {tree : Parsed}
    {g : Nfa} {n build : Nat}
    (small : cfg.cap.toNat ≤ 2^20)
    (parsed : SourceMatch.Guarded.parse cfg pattern = .ok tree)
    (sized : required tree.expr cfg.cap.toNat = .ok n)
    (built : SourceMatch.Build.run (ArenaPlan.reserve tree) tree = some g)
    (funded : SourceMatch.Guarded.remaining cfg build = some worker) :
    worker.cap.toNat * fanout (.single g) < 2^64 := by
  have i := canonical_graph_intervals parsed sized small built
  have wb := (SourceMatch.Guarded.remaining_some funded).2.2.1
  rw [wb]
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul small (show fanout (.single g) ≤ 2+2*(0x110000*(2*2^20)) from ?_))
    (by decide)
  have lim : 0x110000 * (2*cfg.cap.toNat) ≤ 0x110000 * (2*2^20) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ small)
  simp only [fanout,globalIntervals]
  omega

end RegexRel.OneReader.RelationDispatch
