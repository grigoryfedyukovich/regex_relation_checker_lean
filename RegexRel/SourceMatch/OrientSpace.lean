module

public import RegexRel.SourceMatch.OrientDispatch
public import RegexRel.SourceMatch.BuildCapacity
public import RegexRel.SourceMatch.Graph

/-!
The reverse branch builds a second graph while the original graph remains
live. Even the two expression workers pay this cost. The bound below counts
the graph buffers, including one relocation and one temporary owned label.
The write list describes traversal order. It is never allocated by Rust.
-/

@[expose] public section

namespace RegexRel.SourceMatch.Orient

open RustNfaArena (Nfa Resources State ArenaWF NfaWF edgeCount)
open RustParserRecursive (Parsed)
open MatchRelC1NfaResource (PlanLayouts ArenaLayouts reverse_prefix_counts
  reverse_prefix_row all_reverse_prefix_layouts)
open MatchRelC1ReverseSeed (routedWF routed_size_cost stateBytes intervalBytes)
open MatchSource (flattenRows blankArray executeWrites)
open MatchArena (routedGraph)
open MatchOrient (send Mode)
open Build (payload plannedBytes peakBytes Evidence)

theorem reverse_bytes (cs : List Char) :
    cs.reverse.utf8Encode.size = cs.utf8Encode.size := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.reverse_cons, List.utf8Encode_append, List.utf8Encode_cons (l := cs),
      ByteArray.size_append, ByteArray.size_append, ih, Nat.add_comm]

theorem send_bytes (m : Mode) (s : String) :
    (send m s).utf8ByteSize = s.utf8ByteSize := by
  cases m with
  | forward | auto => rfl
  | reversed =>
    change (String.ofList s.toList.reverse).toByteArray.size = _
    rw [String.toByteArray_ofList, reverse_bytes, ← String.toByteArray_ofList, String.ofList_toList]
    rfl

theorem routed_plan {rs : Resources} {g : Nfa} (wf : NfaWF rs g)
    (plan : PlanLayouts g.states.length (edgeCount g.states)) (m : Mode) :
    PlanLayouts (routedGraph g m).states.length (edgeCount (routedGraph g m).states) := by
  rw [(routed_size_cost wf m).1, (routed_size_cost wf m).2]
  exact plan

theorem routed_storage {rs : Resources} {g : Nfa} (wf : NfaWF rs g)
    (plan : PlanLayouts g.states.length (edgeCount g.states)) (m : Mode)
    {s : String} (bytes : s.utf8ByteSize < 2^63) :
    Graph.Represented (routedGraph g m) (send m s) :=
  Graph.represent (routedWF wf m) (routed_plan wf plan m) (by rwa [send_bytes])

def transposePrefix (g : Nfa) (n : Nat) : Option (Array State) :=
  executeWrites (blankArray g.states.length) ((flattenRows 0 g.states).take n)

theorem prefix_defined {rs : Resources} {g : Nfa} (wf : NfaWF rs g) (n : Nat) :
    ∃ rows, transposePrefix g n = some rows := by
  apply (MatchSource.executes_iff _ _).mpr
  rw [show (blankArray g.states.length).size = g.states.length by simp [blankArray]]
  exact fun w h => MatchSource.tape_safe wf w (List.mem_of_mem_take h)

/-- Each intermediate vector is a sublist of the destination's complete
vector. This transfers both in-range targets and admitted labels. -/
theorem prefix_wf {rs : Resources} {g : Nfa} (wf : NfaWF rs g) {n : Nat} {rows : Array State}
    (ok : transposePrefix g n = some rows) : ArenaWF rs rows.toList := by
  obtain ⟨h, finished, size, _⟩ := MatchSource.array_success wf
  have valid := MatchSource.reverse_valid wf finished
  obtain ⟨count, cost⟩ := reverse_prefix_counts g n ok
  have each : ∀ r ∈ rows.toList, ∃ d ∈ h.states,
      r.epsilon.Sublist d.epsilon ∧ r.transitions.Sublist d.transitions := by
    intro r present
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp present
    exact reverse_prefix_row n ok finished i hi
  refine ⟨count.le.trans wf.stateSlots, count.le.trans wf.wordBound,
    cost.trans wf.edgeSlots, ?_, ?_, ?_⟩
  · intro r hr i hi
    obtain ⟨d,hd,eps,_⟩ := each r hr
    rw [count, ← size]
    exact valid.epsilonTargets d hd i (eps.subset hi)
  · intro r hr e he
    obtain ⟨d,hd,_,ts⟩ := each r hr
    rw [count, ← size]
    exact valid.labeledTargets d hd e (ts.subset he)
  · intro r hr e he
    obtain ⟨d,hd,_,ts⟩ := each r hr
    exact valid.labels d hd e (ts.subset he)

structure Snapshot (rs : Resources) (tree : Parsed) (rows : Array State) : Prop where
  valid : ArenaWF rs rows.toList
  layout : ArenaLayouts rows.toList
  grows : Build.Growth rows.toList
  bytes : payload rows.toList ≤ plannedBytes rs tree

theorem snapshot {rs : Resources} {g : Nfa} {tree : Parsed} {pat : String} (wf : NfaWF rs g)
    (ev : Evidence rs pat tree g) (plan : PlanLayouts g.states.length (edgeCount g.states))
    {n : Nat} {rows : Array State} (ok : transposePrefix g n = some rows) :
    Snapshot rs tree rows := by
  have valid := prefix_wf wf ok
  have layout := all_reverse_prefix_layouts wf plan n ok
  obtain ⟨len,cost⟩ := reverse_prefix_counts g n ok
  exact ⟨valid,layout,Build.growth_of_layout layout,
    Build.payload_bound valid (len.le.trans ev.states.le) (cost.trans ev.edges.le)⟩

def graphPeak (rs : Resources) (tree : Parsed) : Nat :=
  plannedBytes rs tree + peakBytes rs tree

/-- Charge the unchanged source and both sides of a possible relocation
in the destination, including a cloned label not yet pushed. -/
theorem graph_peak {rs : Resources} {g : Nfa} {tree : Parsed} {pat : String}
    (wf : NfaWF rs g) (ev : Evidence rs pat tree g)
    {old new : Array State} (before : Snapshot rs tree old) (after : Snapshot rs tree new)
    {row : State} (present : row ∈ g.states) {e} (edge : e ∈ row.transitions) :
    payload g.states +
      (payload old.toList + payload new.toList + intervalBytes * e.label.val.length) ≤
      graphPeak rs tree :=
  Nat.add_le_add (Build.payload_bound wf.toArenaWF ev.states.le ev.edges.le)
    (Build.relocation before.bytes after.bytes (wf.labels row present e edge))

structure Storage (rs : Resources) (tree : Parsed) (g : Nfa) (s : String) (m : Mode) : Prop where
  source : Graph.Represented g s
  directed : Graph.Represented (routedGraph g m) (send m s)
  counts : (routedGraph g m).states.length = g.states.length ∧
    edgeCount (routedGraph g m).states = edgeCount g.states
  blank : (BitVec.ofNat 64 g.states.length * BitVec.ofNat 64 stateBytes).toNat =
    g.states.length * stateBytes
  allPrefixes : ∀ n, ∃ rows, transposePrefix g n = some rows ∧ Snapshot rs tree rows
  destination : ∀ w ∈ flattenRows 0 g.states, Graph.Cell stateBytes g.states.length (MatchSource.destination w)
  retained : payload g.states + payload (routedGraph g m).states ≤ 2 * plannedBytes rs tree

theorem storage {rs : Resources} {g : Nfa} {tree : Parsed} {pat : String} {s : String}
    (wf : NfaWF rs g) (ev : Evidence rs pat tree g)
    (plan : PlanLayouts g.states.length (edgeCount g.states))
    (bytes : s.utf8ByteSize < 2^63) (m : Mode) : Storage rs tree g s m := by
  have src := Graph.represent wf plan bytes
  have counts := routed_size_cost wf m
  refine ⟨src, routed_storage wf plan m bytes, counts, ?_, ?_, ?_, ?_⟩
  · apply MatchRelC1ReverseSeed.state_vector_word_exact
    rw [Nat.mul_comm]
    exact src.layout.states
  · intro n
    obtain ⟨rows, ok⟩ := prefix_defined wf n
    exact ⟨rows,ok,snapshot wf ev plan ok⟩
  · intro w h
    exact Graph.cell (by decide) src.layout.states (MatchSource.tape_safe wf w h)
  · rw [two_mul]
    exact Nat.add_le_add (Build.payload_bound wf.toArenaWF ev.states.le ev.edges.le)
      (Build.payload_bound (routedWF wf m).toArenaWF (counts.1.le.trans ev.states.le)
        (counts.2.le.trans ev.edges.le))

end RegexRel.SourceMatch.Orient
