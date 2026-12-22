module

public import RegexRel.SourceMatch.Trust.MaterializedLabel
public import RegexRel.SourceMatch.Resource.FrontendLifetime

/-! Exact-capacity interval reservations for the prepared receiver. The
source graph stays live while the interval arrays are filled. Table strides
are explicit prices for the logical receiver representation. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ReservedLabel

open PackedArena (Graph)
open RustNfaArena (Transition)
open MaterializedLabel (Edge Receiver)
open MatchRelC1ReverseSeed (intervalBytes stateBytes transitionBytes usizeBytes)
open Resource.FrontendLifetime

structure Layout where
  rowBytes : Nat
  edgeBytes : Nat

def intervals (source : Transition) : Array Interval :=
  MaterializedLabel.append (Array.emptyWithCapacity source.label.val.length) source.label.val

theorem intervals_exact (source : Transition) : intervals source = source.label.val.toArray := by
  apply Array.toList_inj.mp
  simp [intervals, MaterializedLabel.append_exact]

def edge (source : Transition) : Edge := ⟨source,intervals source⟩

theorem edge_exact (source : Transition) : edge source = Edge.pack source := by
  rw [edge, intervals_exact, ← Edge.intervals_exact]
  rfl

def total (items : Array α) (charge : α → Nat) : Nat :=
  items.foldl (fun n item => n + charge item) 0

private theorem total_eq (items : Array α) (charge : α → Nat) :
    total items charge = (items.toList.map charge).sum := by
  rw [total,← Array.foldl_toList,List.sum_eq_foldl_nat,List.foldl_map]

def labelBytes (row : Build.Row) : Nat :=
  total row.transitions (fun e => intervalBytes * e.label.val.length)

private theorem label_bytes_exact (row : Build.Row) :
    labelBytes row = Build.labelBytes row.transitions.toList :=
  total_eq _ _

/-- One row header per compiler row and one edge record per compiler
transition, with the copied interval data counted independently. -/
def extra (layout : Layout) (graph : Graph) : Nat :=
  layout.rowBytes * graph.rows.size +
    total graph.rows (fun row => layout.edgeBytes * row.transitions.size + labelBytes row)

theorem extra_exact (layout : Layout) (graph : Graph) :
    extra layout graph = layout.rowBytes * graph.rows.size +
      (graph.rows.toList.map fun row => layout.edgeBytes * row.transitions.size +
        Build.labelBytes row.transitions.toList).sum := by
  simp only [extra,total_eq,label_bytes_exact]

/-- Measure the original arena directly from its published arrays. -/
def sourceBytes (graph : Graph) : Nat :=
  stateBytes * ArenaPlan.capacity graph.rows.size +
    total graph.rows (fun row => usizeBytes * ArenaPlan.capacity row.epsilon.size +
      transitionBytes * ArenaPlan.capacity row.transitions.size + labelBytes row)

theorem source_bytes_exact (graph : Graph) :
    sourceBytes graph = Compiler.resident graph.unpack.states := by
  simp [sourceBytes,Compiler.resident,Graph.unpack,total_eq,Compiler.row,Build.unpackRow,
    Function.comp_def,label_bytes_exact]

def live (layout : Layout) (retained : Nat) (graph : Graph) : Nat :=
  retained + sourceBytes graph + extra layout graph

def packed (graph : Graph) : Receiver :=
  ⟨graph,graph.rows.map (fun row => row.transitions.map edge)⟩

theorem packed_exact (graph : Graph) : packed graph = MaterializedLabel.prepare graph := by
  rw [packed, MaterializedLabel.prepare, show edge = Edge.pack from funext edge_exact]

/-- Retained storage is charged at the same instant as both receivers.
The subtraction tests the reserve before opening any interval buffer. -/
def check (layout : Layout) (retained budget : Nat) (graph : Graph) : Bool :=
  let base := retained + sourceBytes graph
  decide (budget < 2^63 ∧ base ≤ budget ∧ extra layout graph ≤ budget - base)

theorem check_iff (layout : Layout) (retained budget : Nat) (graph : Graph) :
    check layout retained budget graph = true ↔ budget < 2^63 ∧ live layout retained graph ≤ budget := by
  simp only [check, live, decide_eq_true_eq]
  omega

def prepare (layout : Layout) (retained budget : Nat) (graph : Graph) : Option Receiver :=
  if check layout retained budget graph then some (packed graph) else none

theorem prepare_exact (layout : Layout) (retained budget : Nat) (graph : Graph) (r : Receiver) :
    prepare layout retained budget graph = some r ↔
      budget < 2^63 ∧ live layout retained graph ≤ budget ∧ r = MaterializedLabel.prepare graph := by
  by_cases passed : check layout retained budget graph = true
  · obtain ⟨width, fit⟩ := (check_iff ..).mp passed
    rw [prepare,ite_eq_left passed,packed_exact,Option.some.injEq]
    exact ⟨fun eq => ⟨width,fit,eq.symm⟩,fun h => h.2.2.symm⟩
  · have refused := Iff.not (check_iff layout retained budget graph) |>.mp passed
    simp only [prepare, passed, ↓reduceIte, reduceCtorEq, false_iff]
    exact fun h => refused ⟨h.1,h.2.1⟩

private theorem member_le_sum {n : Nat} {xs : List Nat} (h : n ∈ xs) : n ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons first rest ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | tail
    · exact Nat.le_add_right _ _
    · exact (ih tail).trans (Nat.le_add_left _ _)

theorem compile_row_bytes_le (layout : Layout) (graph : Graph) {i : Nat} {row : Build.Row}
    (read : graph.rows[i]? = some row) :
    layout.edgeBytes * row.transitions.size + Build.labelBytes row.transitions.toList ≤ extra layout graph := by
  have mem := Array.mem_of_getElem? read
  have together : layout.edgeBytes * row.transitions.size + Build.labelBytes row.transitions.toList ∈
      (graph.rows.toList.map fun x => layout.edgeBytes * x.transitions.size +
        Build.labelBytes x.transitions.toList) :=
    List.mem_map.mpr ⟨row,by simpa using mem,rfl⟩
  rw [extra_exact]
  exact (member_le_sum together).trans (Nat.le_add_left _ _)

theorem compile_interval_bytes_le (layout : Layout) (graph : Graph) {row col : Nat} {value : Edge}
    (found : (packed graph).edge row col = some value) :
    intervalBytes * value.intervals.size ≤ extra layout graph := by
  rw [packed_exact, MaterializedLabel.edge_exact] at found
  obtain ⟨source, read, rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨record, atRow, atEdge⟩ := Option.bind_eq_some_iff.mp read
  have member : source ∈ record.transitions.toList := by
    simpa using Array.mem_of_getElem? atEdge
  have listed : intervalBytes * source.label.val.length ∈
      (record.transitions.toList.map fun e => intervalBytes * e.label.val.length) :=
    List.mem_map.mpr ⟨source,member,rfl⟩
  rw [Edge.intervals_exact,List.size_toArray]
  exact ((member_le_sum listed).trans (Nat.le_add_left _ _)).trans
    (compile_row_bytes_le layout graph atRow)

theorem prepared_tables {layout : Layout} {retained budget : Nat} {graph : Graph} {r : Receiver}
    (ran : prepare layout retained budget graph = some r) :
    MatchRelC1NfaResource.FitsLayout layout.rowBytes graph.rows.size ∧
      ∀ (i : Nat) (row : Build.Row), graph.rows[i]? = some row →
        MatchRelC1NfaResource.FitsLayout layout.edgeBytes row.transitions.size := by
  obtain ⟨width,fit,_⟩ := (prepare_exact ..).mp ran
  have room : extra layout graph < 2^63 := ((Nat.le_add_left _ _).trans fit).trans_lt width
  refine ⟨?_,?_⟩
  · rw [extra_exact] at room
    exact (Nat.le_add_right _ _).trans_lt room
  · intro i row read
    exact ((Nat.le_add_right _ _).trans (compile_row_bytes_le layout graph read)).trans_lt room

theorem prepared_slice {layout : Layout} {retained budget : Nat} {graph : Graph} {r : Receiver}
    (ran : prepare layout retained budget graph = some r) {i j : Nat}
    {value : Edge} (found : r.edge i j = some value) :
    MatchRelC1NfaResource.FitsLayout intervalBytes value.intervals.size ∧
      ∀ (n : Nat), value.intervals[n]? =
        graph.rows[i]?.bind (fun row => row.transitions[j]?.bind (fun tr => tr.label.val[n]?)) := by
  have ⟨width,fit,exactR⟩ := (prepare_exact ..).mp ran
  subst r
  rw [← packed_exact] at found
  have charge := compile_interval_bytes_le layout graph found
  refine ⟨(charge.trans ((Nat.le_add_left _ _).trans fit)).trans_lt width,?_⟩
  intro n
  rw [packed_exact] at found
  rw [← MaterializedLabel.interval_origin graph i j n, found]
  rfl

end RegexRel.SourceMatch.Trust.ReservedLabel
