module

public import RegexRel.RustDriftOuter
public import Mathlib.Data.Nat.Bitwise
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
# Exact driftsort source-driver refinement

Stage53 connects the Stage51 descriptor scheduler to the Stage52 semantic merge
forest at the source-driver level.  It also closes the arithmetic side condition
left abstract in Stage51: for source-sized inputs, the two products used by
`merge_tree_depth` fit in `u64`, are distinct at every non-final split, and
therefore have a nonzero xor word and a genuine `Fin 64` desired depth.

The lifted stack contains Stage52 merge trees instead of bare descriptors.
Its collapse operation creates exactly the adjacent tree node corresponding to
each Stage51 logical merge.  Projection back to descriptors is definitionally
the Stage51 scheduler, while a separate source theorem proves that collapse and
normal steps preserve left-to-right source order.

This stage remains above the physical fixed arrays and unchecked pointer layer.
-/

namespace RegexRel.RustDriftDriver

universe u v

open RegexRel

/-- Source constant `MIN_SQRT_RUN_LEN`. -/
def minSqrtRunLen : Nat := 64

/-- Exact natural-number form of Rust 1.99.1 `sqrt_approx`:
`shift = ilog2(n | 1).div_ceil(2)` and Newton's one-step average. -/
def sqrtApprox (n : Nat) : Nat :=
  let ilog := Nat.log2 (n ||| 1)
  let shift := (ilog + 1) / 2
  (2 ^ shift + n / 2 ^ shift) / 2

/-- Exact source policy selecting the minimum useful run length. -/
def minGoodRunLen (n : Nat) : Nat :=
  if n ≤ minSqrtRunLen * minSqrtRunLen then
    min (n - n / 2) minSqrtRunLen
  else
    sqrtApprox n

@[simp] theorem minGoodRunLen_small (n : Nat)
    (h : n ≤ minSqrtRunLen * minSqrtRunLen) :
    minGoodRunLen n = min (n - n / 2) minSqrtRunLen := by
  simp [minGoodRunLen, h]

@[simp] theorem minGoodRunLen_large (n : Nat)
    (h : ¬ n ≤ minSqrtRunLen * minSqrtRunLen) :
    minGoodRunLen n = sqrtApprox n := by
  simp [minGoodRunLen, h]

/-- `2^62`, the numerator used by `merge_tree_scale_factor`. -/
def scaleBase : Nat := 2 ^ 62

/-- The first natural number not representable by a Rust `u64`. -/
def u64Limit : Nat := 2 ^ 64

@[simp] theorem scaleBase_pos : 0 < scaleBase := by
  exact Nat.two_pow_pos 62

/-- Convenient arithmetic normalization of the `u64` modulus. -/
theorem u64Limit_eq_four_scaleBase : u64Limit = 4 * scaleBase := by
  change 2 ^ 64 = 4 * 2 ^ 62
  calc
    2 ^ 64 = 2 ^ (2 + 62) := rfl
    _ = 2 ^ 2 * 2 ^ 62 := Nat.pow_add 2 2 62
    _ = 4 * 2 ^ 62 := rfl

/-- For every positive source length, the source scale factor is positive. -/
theorem scaleFactor_pos (n : Nat) (hn : 0 < n) :
    0 < RustDriftScheduler.mergeTreeScaleFactor n := by
  rw [RustDriftScheduler.mergeTreeScaleFactor_eq n (Nat.ne_of_gt hn)]
  apply Nat.div_pos
  · have hp : 0 < (2 ^ 62 : Nat) := Nat.two_pow_pos 62
    omega
  · exact hn

/-- Multiplying the source scale factor by the whole input stays below `2^63`
whenever the input itself is below the source's documented `2^62` limit. -/
theorem scaleFactor_mul_input_lt (n : Nat) (hn : 0 < n)
    (hfit : n < scaleBase) :
    RustDriftScheduler.mergeTreeScaleFactor n * n < 2 * scaleBase := by
  rw [RustDriftScheduler.mergeTreeScaleFactor_eq n (Nat.ne_of_gt hn)]
  have hdiv := Nat.div_mul_le_self (2 ^ 62 + n - 1) n
  have hbase : scaleBase = 2 ^ 62 := rfl
  rw [hbase] at hfit ⊢
  omega

/-- Any source merge-tree coordinate sum bounded by `2*n` therefore scales
without `u64` overflow. -/
theorem scaled_coordinate_lt_u64 (n coordinate : Nat) (hn : 0 < n)
    (hfit : n < scaleBase) (hcoord : coordinate ≤ 2 * n) :
    RustDriftScheduler.mergeTreeScaleFactor n * coordinate < u64Limit := by
  have hscale := scaleFactor_mul_input_lt n hn hfit
  have hmul := Nat.mul_le_mul_left (RustDriftScheduler.mergeTreeScaleFactor n) hcoord
  have hu64 : u64Limit = 4 * scaleBase := u64Limit_eq_four_scaleBase
  rw [hu64]
  calc
    RustDriftScheduler.mergeTreeScaleFactor n * coordinate ≤
        RustDriftScheduler.mergeTreeScaleFactor n * (2 * n) := hmul
    _ = 2 * (RustDriftScheduler.mergeTreeScaleFactor n * n) := by
      simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ < 4 * scaleBase := by omega

/-- Geometric premises of every non-final `merge_tree_depth` call. -/
structure SplitBounds (n left mid right : Nat) : Prop where
  positive : 0 < n
  fitsSourceWord : n < scaleBase
  left_le_mid : left ≤ mid
  mid_lt_right : mid < right
  right_le_input : right ≤ n

/-- The left scaled midpoint expression fits exactly in `u64`. -/
theorem SplitBounds.left_scaled_lt_u64 {n left mid right : Nat}
    (h : SplitBounds n left mid right) :
    RustDriftScheduler.mergeTreeScaleFactor n * (left + mid) < u64Limit := by
  have := h.left_le_mid
  have := h.mid_lt_right
  have := h.right_le_input
  apply scaled_coordinate_lt_u64 n (left + mid) h.positive h.fitsSourceWord
  omega

/-- The right scaled midpoint expression fits exactly in `u64`. -/
theorem SplitBounds.right_scaled_lt_u64 {n left mid right : Nat}
    (h : SplitBounds n left mid right) :
    RustDriftScheduler.mergeTreeScaleFactor n * (mid + right) < u64Limit := by
  have := h.left_le_mid
  have := h.mid_lt_right
  have := h.right_le_input
  apply scaled_coordinate_lt_u64 n (mid + right) h.positive h.fitsSourceWord
  omega

/-- Distinct natural numbers have a nonzero xor.  This is proved from the core
bit extensionality interface rather than postulating a machine-word fact. -/
theorem xor_ne_zero_of_ne {a b : Nat} (hne : a ≠ b) : Nat.xor a b ≠ 0 := by
  rcases Nat.exists_testBit_ne_of_ne hne with ⟨i, hbit⟩
  intro hzero
  have hz := congrArg (fun value : Nat => value.testBit i) hzero
  simp only [Nat.zero_testBit] at hz
  cases ha : a.testBit i <;> cases hb : b.testBit i <;>
    simp [ha, hb] at hbit hz

/-- Positive scale and strict source split make the two scaled midpoint
expressions distinct. -/
theorem SplitBounds.scaled_ne {n left mid right : Nat}
    (h : SplitBounds n left mid right) :
    RustDriftScheduler.mergeTreeScaleFactor n * (left + mid) ≠
      RustDriftScheduler.mergeTreeScaleFactor n * (mid + right) := by
  have := h.left_le_mid
  have := h.mid_lt_right
  have hsum : left + mid < mid + right := by omega
  have hscale : 0 < RustDriftScheduler.mergeTreeScaleFactor n :=
    scaleFactor_pos n h.positive
  exact Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left hsum hscale)

/-- Hence every non-final source depth call has a nonzero xor word. -/
theorem SplitBounds.word_ne_zero {n left mid right : Nat}
    (h : SplitBounds n left mid right) :
    RustDriftScheduler.mergeTreeWord left mid right (RustDriftScheduler.mergeTreeScaleFactor n) ≠ 0 := by
  unfold RustDriftScheduler.mergeTreeWord
  exact xor_ne_zero_of_ne h.scaled_ne

/-- Exact source desired depth for a legal non-final split. -/
def sourceDepth (n left mid right : Nat)
    (h : SplitBounds n left mid right) : RustDriftScheduler.Depth :=
  RustDriftScheduler.mergeTreeDepth left mid right (RustDriftScheduler.mergeTreeScaleFactor n) h.word_ne_zero

@[simp] theorem sourceDepth_val (n left mid right : Nat)
    (h : SplitBounds n left mid right) :
    (sourceDepth n left mid right h).val =
      RustDriftScheduler.mergeTreeDepthNat left mid right (RustDriftScheduler.mergeTreeScaleFactor n) := by
  rfl

/-- The two exact source products used by a legal depth call both fit in `u64`,
and the resulting desired depth is below 64. -/
theorem sourceDepth_machine_safe (n left mid right : Nat)
    (h : SplitBounds n left mid right) :
    RustDriftScheduler.mergeTreeScaleFactor n * (left + mid) < u64Limit ∧
    RustDriftScheduler.mergeTreeScaleFactor n * (mid + right) < u64Limit ∧
    RustDriftScheduler.mergeTreeDepthNat left mid right (RustDriftScheduler.mergeTreeScaleFactor n) < 64 := by
  exact ⟨h.left_scaled_lt_u64, h.right_scaled_lt_u64,
    RustDriftScheduler.mergeTreeDepthNat_lt _ _ _ _ h.word_ne_zero⟩

/-- A semantic scheduler cell carries the actual Stage52 adjacent merge tree. -/
structure TreeCell (T : Type u) where
  tree : RustDriftOuter.MergeTree T
  desiredDepth : RustDriftScheduler.Depth

/-- Projection of a semantic cell to Stage51. -/
def TreeCell.descriptor (scratchLength : Nat) (cell : TreeCell T) : RustDriftScheduler.Cell :=
  ⟨RustDriftOuter.MergeTree.descriptor scratchLength cell.tree, cell.desiredDepth⟩

/-- Original source represented by a reversed semantic stack, in left-to-right
order.  The list head is the source stack top, hence the recursive tail comes
first in source order. -/
def stackSource : List (TreeCell T) → List T
  | [] => []
  | cell :: rest => stackSource rest ++ RustDriftOuter.MergeTree.source cell.tree

@[simp] theorem stackSource_nil : stackSource ([] : List (TreeCell T)) = [] := rfl

@[simp] theorem stackSource_cons (cell : TreeCell T) (rest : List (TreeCell T)) :
    stackSource (cell :: rest) =
      stackSource rest ++ RustDriftOuter.MergeTree.source cell.tree := rfl

/-- Stage52 descriptors retain the exact source length of every adjacent tree. -/
@[simp] theorem treeDescriptor_length (scratchLength : Nat) (tree : RustDriftOuter.MergeTree T) :
    (RustDriftOuter.MergeTree.descriptor scratchLength tree).length =
      (RustDriftOuter.MergeTree.source tree).length := by
  induction tree with
  | leaf segment => rfl
  | node left right ihl ihr =>
      simp [RustDriftOuter.MergeTree.descriptor, RustDriftOuter.MergeTree.source,
        RustDriftScheduler.logicalMergeRun_length, ihl, ihr]

/-- Tree-valued version of the exact Stage51 pop-and-merge loop. -/
def collapseTrees (scratchLength : Nat) (incomingDepth : RustDriftScheduler.Depth) :
    List (TreeCell T) → RustDriftOuter.MergeTree T → List (TreeCell T) × RustDriftOuter.MergeTree T
  | [], prev => ([], prev)
  | [only], prev => ([only], prev)
  | top :: next :: rest, prev =>
      if incomingDepth ≤ top.desiredDepth then
        collapseTrees scratchLength incomingDepth (next :: rest)
          (.node top.tree prev)
      else
        (top :: next :: rest, prev)

/-- Every tree collapse projects exactly to the accepted Stage51 descriptor
collapse. -/
theorem collapseTrees_descriptor (scratchLength : Nat)
    (incomingDepth : RustDriftScheduler.Depth) (stack : List (TreeCell T))
    (prev : RustDriftOuter.MergeTree T) :
    ((collapseTrees scratchLength incomingDepth stack prev).1.map
        (TreeCell.descriptor scratchLength),
      RustDriftOuter.MergeTree.descriptor scratchLength
        (collapseTrees scratchLength incomingDepth stack prev).2) =
      RustDriftScheduler.collapse scratchLength incomingDepth
        (stack.map (TreeCell.descriptor scratchLength))
        (RustDriftOuter.MergeTree.descriptor scratchLength prev) := by
  induction stack generalizing prev with
  | nil => rfl
  | cons top rest ih =>
      cases rest with
      | nil => rfl
      | cons next tail =>
          by_cases h : incomingDepth ≤ top.desiredDepth
          · simpa [collapseTrees, RustDriftScheduler.collapse, TreeCell.descriptor,
              RustDriftOuter.MergeTree.descriptor, h] using
              ih (prev := RustDriftOuter.MergeTree.node top.tree prev)
          · simp [collapseTrees, RustDriftScheduler.collapse, TreeCell.descriptor, h]

/-- Stack half of descriptor collapse correspondence. -/
theorem collapseTrees_stack_descriptor (scratchLength : Nat)
    (incomingDepth : RustDriftScheduler.Depth) (stack : List (TreeCell T))
    (prev : RustDriftOuter.MergeTree T) :
    (collapseTrees scratchLength incomingDepth stack prev).1.map
        (TreeCell.descriptor scratchLength) =
      (RustDriftScheduler.collapse scratchLength incomingDepth
        (stack.map (TreeCell.descriptor scratchLength))
        (RustDriftOuter.MergeTree.descriptor scratchLength prev)).1 := by
  exact congrArg Prod.fst
    (collapseTrees_descriptor scratchLength incomingDepth stack prev)

/-- Previous-run half of descriptor collapse correspondence. -/
theorem collapseTrees_prev_descriptor (scratchLength : Nat)
    (incomingDepth : RustDriftScheduler.Depth) (stack : List (TreeCell T))
    (prev : RustDriftOuter.MergeTree T) :
    RustDriftOuter.MergeTree.descriptor scratchLength
        (collapseTrees scratchLength incomingDepth stack prev).2 =
      (RustDriftScheduler.collapse scratchLength incomingDepth
        (stack.map (TreeCell.descriptor scratchLength))
        (RustDriftOuter.MergeTree.descriptor scratchLength prev)).2 := by
  exact congrArg Prod.snd
    (collapseTrees_descriptor scratchLength incomingDepth stack prev)

/-- Semantic collapse preserves the complete represented source interval. -/
theorem collapseTrees_source (scratchLength : Nat)
    (incomingDepth : RustDriftScheduler.Depth) (stack : List (TreeCell T))
    (prev : RustDriftOuter.MergeTree T) :
    stackSource (collapseTrees scratchLength incomingDepth stack prev).1 ++
        RustDriftOuter.MergeTree.source (collapseTrees scratchLength incomingDepth stack prev).2 =
      stackSource stack ++ RustDriftOuter.MergeTree.source prev := by
  induction stack generalizing prev with
  | nil => rfl
  | cons top rest ih =>
      cases rest with
      | nil => rfl
      | cons next tail =>
          simp only [collapseTrees]
          split
          · rw [ih (prev := RustDriftOuter.MergeTree.node top.tree prev)]
            simp [stackSource, RustDriftOuter.MergeTree.source, List.append_assoc]
          · rfl

/-- Source-driver state carrying actual adjacent merge trees. -/
structure TreeState (T : Type u) where
  stack : List (TreeCell T)
  prev : RustDriftOuter.MergeTree T
  scan : Nat

/-- Exact descriptor projection of a semantic driver state. -/
def TreeState.descriptor (scratchLength : Nat) (state : TreeState T) : RustDriftScheduler.State :=
  ⟨state.stack.map (TreeCell.descriptor scratchLength),
    RustDriftOuter.MergeTree.descriptor scratchLength state.prev,
    state.scan⟩

/-- Stage51 validity transported to the semantic tree state. -/
def TreeState.Valid (scratchLength : Nat) (state : TreeState T) : Prop :=
  (state.descriptor scratchLength).Valid

/-- Full left-to-right source represented at a semantic loop head. -/
def TreeState.source (state : TreeState T) : List T :=
  stackSource state.stack ++ RustDriftOuter.MergeTree.source state.prev

/-- Empty sorted sentinel used by the source before the first discovered run. -/
def dummySegment : RustDriftOuter.Segment T := ⟨[], [], true⟩

/-- Semantic form of the source's zero-length sentinel run. -/
def dummyTree : RustDriftOuter.MergeTree T := .leaf dummySegment

/-- Source loop initialization, lifted from Stage51. -/
def initialTreeState : TreeState T := ⟨[], dummyTree, 0⟩

@[simp] theorem dummyTree_descriptor (scratchLength : Nat) :
    RustDriftOuter.MergeTree.descriptor scratchLength (dummyTree (T := T)) = ⟨0, true⟩ := by
  rfl

@[simp] theorem initialTreeState_descriptor (scratchLength : Nat) :
    (initialTreeState (T := T)).descriptor scratchLength = RustDriftScheduler.initialState := by
  rfl

@[simp] theorem initialTreeState_valid (scratchLength : Nat) :
    (initialTreeState (T := T)).Valid scratchLength := by
  unfold TreeState.Valid
  rw [initialTreeState_descriptor]
  exact RustDriftScheduler.initialState_valid

@[simp] theorem initialTreeState_source :
    (initialTreeState (T := T)).source = [] := by
  rfl

/-- Tree-valued normal source iteration: collapse, push the preceding tree,
install the new adjacent run, and advance the scan index. -/
def normalTreeStep (scratchLength : Nat) (incomingDepth : RustDriftScheduler.Depth)
    (nextTree : RustDriftOuter.MergeTree T) (state : TreeState T) : TreeState T :=
  let collapsed := collapseTrees scratchLength incomingDepth state.stack state.prev
  ⟨⟨collapsed.2, incomingDepth⟩ :: collapsed.1,
    nextTree,
    state.scan + (RustDriftOuter.MergeTree.descriptor scratchLength nextTree).length⟩

/-- A semantic normal step is exactly the Stage51 normal step under projection. -/
theorem normalTreeStep_descriptor (scratchLength : Nat)
    (incomingDepth : RustDriftScheduler.Depth) (nextTree : RustDriftOuter.MergeTree T)
    (state : TreeState T) :
    (normalTreeStep scratchLength incomingDepth nextTree state).descriptor scratchLength =
      RustDriftScheduler.normalStep scratchLength incomingDepth
        (RustDriftOuter.MergeTree.descriptor scratchLength nextTree)
        (state.descriptor scratchLength) := by
  have hstack := collapseTrees_stack_descriptor scratchLength incomingDepth state.stack state.prev
  have hprev := collapseTrees_prev_descriptor scratchLength incomingDepth state.stack state.prev
  simp [normalTreeStep, TreeState.descriptor, TreeCell.descriptor, RustDriftScheduler.normalStep,
    hstack, hprev]

/-- Therefore every semantic normal step preserves all accepted scheduler
invariants and the 66-cell stack bound. -/
theorem normalTreeStep_valid (scratchLength : Nat)
    (incomingDepth : RustDriftScheduler.Depth) (nextTree : RustDriftOuter.MergeTree T)
    (state : TreeState T) (hvalid : state.Valid scratchLength) :
    (normalTreeStep scratchLength incomingDepth nextTree state).Valid scratchLength := by
  unfold TreeState.Valid at hvalid ⊢
  rw [normalTreeStep_descriptor]
  exact RustDriftScheduler.normalStep_valid scratchLength incomingDepth
    (RustDriftOuter.MergeTree.descriptor scratchLength nextTree) (state.descriptor scratchLength) hvalid

/-- Tree-level source order is preserved exactly: the new discovered run is
appended to the right of the entire preceding represented prefix. -/
theorem normalTreeStep_source (scratchLength : Nat)
    (incomingDepth : RustDriftScheduler.Depth) (nextTree : RustDriftOuter.MergeTree T)
    (state : TreeState T) :
    (normalTreeStep scratchLength incomingDepth nextTree state).source =
      state.source ++ RustDriftOuter.MergeTree.source nextTree := by
  simp only [normalTreeStep, TreeState.source, stackSource_cons]
  rw [collapseTrees_source scratchLength incomingDepth state.stack state.prev]

/-- Exact non-final split coordinates used by the Rust source at a loop head. -/
def splitLeft (scratchLength : Nat) (state : TreeState T) : Nat :=
  state.scan - (RustDriftOuter.MergeTree.descriptor scratchLength state.prev).length

/-- A legal source-driver step carries the machine-arithmetic certificate needed
by its exact `merge_tree_depth` call. -/
def StepBounds (n scratchLength : Nat) (state : TreeState T)
    (nextTree : RustDriftOuter.MergeTree T) : Prop :=
  SplitBounds n (splitLeft scratchLength state) state.scan
    (state.scan + (RustDriftOuter.MergeTree.descriptor scratchLength nextTree).length)

/-- Positive next-run progress plus whole-input containment automatically
supplies every geometric premise of the source depth formula. -/
theorem stepBounds_of_progress (n scratchLength : Nat) (state : TreeState T)
    (nextTree : RustDriftOuter.MergeTree T) (hfit : n < scaleBase)
    (hnext : 0 < (RustDriftOuter.MergeTree.descriptor scratchLength nextTree).length)
    (hwithin : state.scan +
      (RustDriftOuter.MergeTree.descriptor scratchLength nextTree).length ≤ n) :
    StepBounds n scratchLength state nextTree := by
  exact {
    positive := by omega
    fitsSourceWord := hfit
    left_le_mid := Nat.sub_le _ _
    mid_lt_right := by omega
    right_le_input := hwithin
  }

/-- Stage41 run creation with the exact source `min_good_run_len` policy, using
the Stage48 general stable-small-sort implementation. -/
def createRunTree {K : Type v} [LinearOrder K] (key : T → K) (smallElement : Bool)
    (wholeLength : Nat) (eager : Bool) (entries : List T) : RustDriftOuter.MergeTree T :=
  .leaf (RustDriftOuter.createSegment key
    (RustStableSmallSort.generalModel (RustInsertionSort.keyLess key) smallElement)
    (minGoodRunLen wholeLength) RustStableSmallSort.generalThreshold eager entries)

/-- Every exact source-policy run leaf already carries the Stage52 semantic
invariant. -/
theorem createRunTree_valid {K : Type v} [LinearOrder K] (key : T → K)
    (smallElement : Bool) (wholeLength : Nat) (eager : Bool) (entries : List T) :
    RustDriftOuter.MergeTree.LeavesValid key
      (createRunTree key smallElement wholeLength eager entries) := by
  exact RustDriftOuter.createSegment_general_valid key smallElement
    (minGoodRunLen wholeLength) eager entries

/-- The exact run leaf projects to Stage41's accepted `create_run` descriptor. -/
theorem createRunTree_descriptor {K : Type v} [LinearOrder K] (key : T → K)
    (smallElement : Bool) (wholeLength scratchLength : Nat) (eager : Bool)
    (entries : List T) :
    RustDriftOuter.MergeTree.descriptor scratchLength
        (createRunTree key smallElement wholeLength eager entries) =
      RustDriftScheduler.runOfCreate
        (RustDriftCreateRun.create (RustInsertionSort.keyLess key)
          (RustStableSmallSort.generalModel (RustInsertionSort.keyLess key) smallElement)
          (minGoodRunLen wholeLength) RustStableSmallSort.generalThreshold eager entries) := by
  exact RustDriftOuter.createSegment_descriptor key
    (RustStableSmallSort.generalModel (RustInsertionSort.keyLess key) smallElement)
    (minGoodRunLen wholeLength) RustStableSmallSort.generalThreshold eager entries

/-- A nonempty remaining suffix creates a positive source-policy run. -/
theorem createRunTree_length_pos {K : Type v} [LinearOrder K] (key : T → K)
    (smallElement : Bool) (wholeLength scratchLength : Nat) (eager : Bool)
    (entries : List T) (hentries : 0 < entries.length) :
    0 < (RustDriftOuter.MergeTree.descriptor scratchLength
      (createRunTree key smallElement wholeLength eager entries)).length := by
  rw [createRunTree_descriptor key smallElement wholeLength scratchLength eager entries]
  apply RustDriftScheduler.create_run_positive
  · exact hentries
  · simp [RustStableSmallSort.generalThreshold]

/-- A source-policy run never extends beyond the remaining suffix. -/
theorem createRunTree_length_le {K : Type v} [LinearOrder K] (key : T → K)
    (smallElement : Bool) (wholeLength scratchLength : Nat) (eager : Bool)
    (entries : List T) :
    (RustDriftOuter.MergeTree.descriptor scratchLength
      (createRunTree key smallElement wholeLength eager entries)).length ≤ entries.length := by
  rw [createRunTree_descriptor key smallElement wholeLength scratchLength eager entries]
  exact RustDriftCreateRun.create_length_le (RustInsertionSort.keyLess key)
    (RustStableSmallSort.generalModel (RustInsertionSort.keyLess key) smallElement)
    (minGoodRunLen wholeLength) RustStableSmallSort.generalThreshold eager entries

/-- Therefore every actual nonempty Stage41 run discovered inside the remaining
whole-input suffix has a fully discharged machine-safe depth certificate. -/
theorem createRunTree_stepBounds {K : Type v} [LinearOrder K] (key : T → K)
    (smallElement : Bool) (wholeLength scratchLength : Nat) (eager : Bool)
    (entries : List T) (state : TreeState T) (hfit : wholeLength < scaleBase)
    (hentries : 0 < entries.length)
    (hremaining : state.scan + entries.length ≤ wholeLength) :
    StepBounds wholeLength scratchLength state
      (createRunTree key smallElement wholeLength eager entries) := by
  apply stepBounds_of_progress wholeLength scratchLength state
    (createRunTree key smallElement wholeLength eager entries) hfit
  · exact createRunTree_length_pos key smallElement wholeLength scratchLength eager entries hentries
  · have hle := createRunTree_length_le key smallElement wholeLength scratchLength eager entries
    omega

/-- Desired depth computed from the exact source loop coordinates. -/
def stepDepth (n scratchLength : Nat) (state : TreeState T)
    (nextTree : RustDriftOuter.MergeTree T)
    (h : StepBounds n scratchLength state nextTree) : RustDriftScheduler.Depth :=
  sourceDepth n (splitLeft scratchLength state) state.scan
    (state.scan + (RustDriftOuter.MergeTree.descriptor scratchLength nextTree).length) h

/-- One exact certified non-final source-driver iteration. -/
def driverStep (n scratchLength : Nat) (nextTree : RustDriftOuter.MergeTree T)
    (state : TreeState T) (h : StepBounds n scratchLength state nextTree) : TreeState T :=
  normalTreeStep scratchLength (stepDepth n scratchLength state nextTree h) nextTree state

/-- The exact source-driver iteration inherits Stage51 validity. -/
theorem driverStep_valid (n scratchLength : Nat) (nextTree : RustDriftOuter.MergeTree T)
    (state : TreeState T) (hstep : StepBounds n scratchLength state nextTree)
    (hvalid : state.Valid scratchLength) :
    (driverStep n scratchLength nextTree state hstep).Valid scratchLength := by
  exact normalTreeStep_valid scratchLength
    (stepDepth n scratchLength state nextTree hstep) nextTree state hvalid

/-- Its merge-tree depth computation is machine safe at both products and has
nonzero xor, so no conditional Stage51 depth premise remains. -/
theorem driverStep_depth_safe (n scratchLength : Nat)
    (nextTree : RustDriftOuter.MergeTree T) (state : TreeState T)
    (hstep : StepBounds n scratchLength state nextTree) :
    RustDriftScheduler.mergeTreeScaleFactor n *
        (splitLeft scratchLength state + state.scan) < u64Limit ∧
    RustDriftScheduler.mergeTreeScaleFactor n *
        (state.scan + (state.scan +
          (RustDriftOuter.MergeTree.descriptor scratchLength nextTree).length)) < u64Limit ∧
    RustDriftScheduler.mergeTreeWord (splitLeft scratchLength state) state.scan
        (state.scan + (RustDriftOuter.MergeTree.descriptor scratchLength nextTree).length)
        (RustDriftScheduler.mergeTreeScaleFactor n) ≠ 0 := by
  exact ⟨hstep.left_scaled_lt_u64,
    hstep.right_scaled_lt_u64,
    hstep.word_ne_zero⟩

/-- Its tree source is likewise exact. -/
theorem driverStep_source (n scratchLength : Nat) (nextTree : RustDriftOuter.MergeTree T)
    (state : TreeState T) (hstep : StepBounds n scratchLength state nextTree) :
    (driverStep n scratchLength nextTree state hstep).source =
      state.source ++ RustDriftOuter.MergeTree.source nextTree := by
  exact normalTreeStep_source scratchLength
    (stepDepth n scratchLength state nextTree hstep) nextTree state

/-- A finite certified source trace.  Each proof is indexed by the state reached
by all preceding exact steps, matching the Rust loop rather than precomputing a
disconnected depth list. -/
inductive Trace {T : Type u} (n scratchLength : Nat) : TreeState T → TreeState T → Type (u + 1) where
  | done (state : TreeState T) : Trace n scratchLength state state
  | step {state next : TreeState T} (tree : RustDriftOuter.MergeTree T)
      (h : StepBounds n scratchLength state tree)
      (rest : Trace n scratchLength (driverStep n scratchLength tree state h) next) :
      Trace n scratchLength state next

/-- Every exact finite driver trace preserves the accepted Stage51 scheduler
invariant. -/
theorem Trace.valid {n scratchLength : Nat} {start finish : TreeState T}
    (trace : Trace n scratchLength start finish) (hvalid : start.Valid scratchLength) :
    finish.Valid scratchLength := by
  induction trace with
  | done state => exact hvalid
  | @step state next tree h rest ih =>
      exact ih (driverStep_valid n scratchLength tree state h hvalid)

/-- Every exact finite driver trace preserves left-to-right adjacency: the final
semantic source is the initial source followed by precisely the discovered tree
sources in trace order. -/
def Trace.discoveredSource {n scratchLength : Nat} {start finish : TreeState T} :
    Trace n scratchLength start finish → List T
  | .done _ => []
  | .step tree _ rest => RustDriftOuter.MergeTree.source tree ++ rest.discoveredSource

/-- Source accounting for an exact certified trace. -/
theorem Trace.source {n scratchLength : Nat} {start finish : TreeState T}
    (trace : Trace n scratchLength start finish) :
    finish.source = start.source ++ trace.discoveredSource := by
  induction trace with
  | done state => simp [Trace.discoveredSource]
  | @step state next tree h rest ih =>
      rw [ih, driverStep_source n scratchLength tree state h]
      simp [Trace.discoveredSource, List.append_assoc]

end RegexRel.RustDriftDriver
