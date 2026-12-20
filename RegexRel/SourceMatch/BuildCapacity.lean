module

public import RegexRel.SourceMatch.Build

/-!
# Numeric vector and aggregate payload bounds

These are sufficient limits for requests. The allocator must supply
fresh regions and permit relocation, and the execution stack must
accommodate the indicated frame counts. No estimate here relies on
the size of a compiled stack frame or on a particular heap overhead.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Build

open RustNfaArena (State Transition labelAdmitted Arena ArenaWF edgeCount Nfa Resources)
open RustParserRecursive (Parsed)
open RustNfaCompile (stateCost edgeCost)
open MatchRelC1ReverseSeed (stateBytes intervalBytes usizeBytes transitionBytes)
open MatchRelC1NfaResource
open RustCostedBuilderPreflightBudget (unicode_label_length_bound)

/-- Arithmetic of a growth request at a full vector. Covers all pushes
up to the indicated peak, even when the previous capacity was zero. -/
def CanGrow (stride peak : Nat) : Prop :=
  ∀ old proposed, old + 1 ≤ peak →
    proposed ≤ max 4 (max (old + 1) (2 * old)) →
    FitsWord (2 * old) ∧
    (BitVec.ofNat 64 old + 1).toNat = old + 1 ∧
    FitsLayout stride proposed ∧
    (BitVec.ofNat 64 stride * BitVec.ofNat 64 proposed).toNat = stride * proposed

theorem grow_arithmetic {stride peak : Nat} (positive : 0 < stride)
    (safe : FitsLayout stride (requestCeiling 4 peak)) : CanGrow stride peak := by
  intro old proposed next growth
  have peakFits := layout_mono (exact_request_le_ceiling _ _) safe
  have oldFits := layout_mono (Nat.le_of_succ_le next) peakFits
  have proposedFits := layout_mono (push_request_le_ceiling next growth) safe
  exact ⟨(push_arithmetic positive oldFits (Nat.le_refl old)).1,
    word_increment next (layout_capacity_word positive peakFits),
    proposedFits, word_product (layout_word proposedFits)⟩

def Growth (arena : Arena) : Prop :=
  CanGrow stateBytes arena.length ∧ ∀ row ∈ arena,
    CanGrow usizeBytes row.epsilon.length ∧ CanGrow transitionBytes row.transitions.length

theorem growth_of_layout {arena : Arena} (layout : ArenaLayouts arena) : Growth arena :=
  ⟨grow_arithmetic (by decide) layout.stateGrowth, fun row present =>
    ⟨grow_arithmetic (by decide) (layout.epsilon row present),
      grow_arithmetic (by decide) (layout.transitions row present)⟩⟩

/-- One exact allocation per cloned or singleton label. -/
def labelBytes (edges : List Transition) : Nat :=
  (edges.map fun e => intervalBytes * e.label.val.length).sum

theorem label_bytes_le (edges : List Transition)
    (valid : ∀ e ∈ edges, labelAdmitted e.label = true) :
    labelBytes edges ≤ intervalBytes * 0x110000 * edges.length := by
  induction edges with
  | nil => simp [labelBytes]
  | cons e edges ih =>
    have head := unicode_label_length_bound e.label (valid e (by simp))
    have tail := ih (fun f hf => valid f (List.mem_cons_of_mem _ hf))
    change intervalBytes * e.label.val.length + labelBytes edges ≤
      intervalBytes * 0x110000 * (edges.length + 1)
    unfold intervalBytes at *
    omega

/-- Conservative sums charge a four-element first reservation even
to empty vectors. Inline Vec headers are covered by the parent stride. -/
def rowBytes (row : State) : Nat :=
  usizeBytes * requestCeiling 4 row.epsilon.length +
    transitionBytes * requestCeiling 4 row.transitions.length + labelBytes row.transitions

def payload (arena : Arena) : Nat :=
  stateBytes * requestCeiling 4 arena.length + (arena.map rowBytes).sum

def perEdge : Nat := 2 * transitionBytes + intervalBytes * 0x110000
def perRow : Nat := 4 * (usizeBytes + transitionBytes)

def byteBound (states edges : Nat) : Nat :=
  stateBytes * requestCeiling 4 states + perRow * states + perEdge * edges

theorem row_bytes_le (row : State)
    (valid : ∀ e ∈ row.transitions, labelAdmitted e.label = true) :
    rowBytes row ≤ perRow + perEdge * (row.epsilon.length + row.transitions.length) := by
  have labels := label_bytes_le row.transitions valid
  unfold rowBytes perRow perEdge usizeBytes transitionBytes requestCeiling
  unfold intervalBytes at *
  omega

theorem rows_bytes_le (arena : Arena)
    (valid : ∀ row ∈ arena, ∀ e ∈ row.transitions, labelAdmitted e.label = true) :
    (arena.map rowBytes).sum ≤ perRow * arena.length + perEdge * edgeCount arena := by
  induction arena with
  | nil => simp [edgeCount]
  | cons row arena ih =>
    have head := row_bytes_le row (valid row (by simp))
    have tail := ih (fun r hr => valid r (List.mem_cons_of_mem _ hr))
    rw [List.map_cons, List.sum_cons, MatchSource.count_cons, List.length_cons]
    unfold perRow perEdge usizeBytes transitionBytes intervalBytes at *
    omega

theorem payload_bound {rs : Resources} {arena : Arena} {states edges : Nat}
    (wf : ArenaWF rs arena) (counts : arena.length ≤ states) (links : edgeCount arena ≤ edges) :
    payload arena ≤ byteBound states edges := by
  have requests := Nat.mul_le_mul_left stateBytes (request_ceiling_mono (minimum := 4) counts)
  have rows := (rows_bytes_le arena wf.labels).trans
    (Nat.add_le_add (Nat.mul_le_mul_left perRow counts) (Nat.mul_le_mul_left perEdge links))
  unfold payload byteBound
  omega

def plannedBytes (rs : Resources) (tree : Parsed) : Nat :=
  byteBound (stateCost rs.wordMax tree.expr) (edgeCost rs.wordMax tree.expr)

/-- Include both sides of one relocation and a temporary owned label.
This bounds requested vector payloads only, excluding the existing AST,
allocator metadata, padding outside the Rust layout, and call frames. -/
def peakBytes (rs : Resources) (tree : Parsed) : Nat :=
  2 * plannedBytes rs tree + intervalBytes * 0x110000

theorem relocation {rs : Resources} {tree : Parsed} {old new : Arena} {temp : RustAstAdapter.CheckedSet}
    (before : payload old ≤ plannedBytes rs tree) (after : payload new ≤ plannedBytes rs tree)
    (valid : labelAdmitted temp = true) :
    payload old + payload new + intervalBytes * temp.val.length ≤ peakBytes rs tree := by
  have width := unicode_label_length_bound temp valid
  unfold peakBytes intervalBytes
  omega

theorem Evidence.capacity {rs : Resources} {tree : Parsed} {pattern : String} {g : Nfa}
    (ev : Evidence rs pattern tree g) :
    ∃ finished : MatchRelC2Compile.Trace.Fragment rs,
      invoke witness (RustNfaCompile.plan rs.wordMax tree.expr).depth rs (.initial rs) tree.expr =
        some finished ∧ finished.graph = g ∧
      ∀ arena ∈ finished.storage.history.snapshots, Growth arena ∧ payload arena ≤ plannedBytes rs tree := by
  obtain ⟨finished, traced, eq, _, layouts, _⟩ := ev.traced
  refine ⟨finished, traced witness, eq, ?_⟩
  intro arena present
  have ⟨wf, layout⟩ := layouts _ present
  obtain ⟨states, edges⟩ := finished.storage.history.snapshot_counts _ present
  have stateCount := ev.states
  have edgeCostEq := ev.edges
  rw [← eq] at stateCount edgeCostEq
  exact ⟨growth_of_layout layout, payload_bound wf (states.trans stateCount.le)
    (edges.trans edgeCostEq.le)⟩

end RegexRel.SourceMatch.Build
