module

public import RegexRel.MatchRelC1ReverseSeedRefine
public import RegexRel.MatchRelA4ClosureRefine
public import RegexRel.RustCostedBuilderPreflightBudget
public import RegexRel.MatchArena

@[expose] public section

namespace RegexRel.MatchRelC1NfaResource

open RustNfaArena (Arena Nfa NfaWF State edgeCount)
open RustNfaCompile (stateCost edgeCost)
open MatchRelC1ReverseSeed (stateBytes transitionBytes intervalBytes usizeBytes)
open RustParserAnchors (eraseAnchors)

def FitsWord (value : Nat) : Prop := value < 2^64

/-- Upper limit on the padded allocation size. The measured Rust element
sizes used below are strides, so multiplying by the capacity gives the
payload size directly. This property addresses numeric layout validity. -/
def FitsLayout (stride capacity : Nat) : Prop := stride * capacity < 2^63

theorem word_product {stride capacity : Nat} (fit : FitsWord (stride * capacity)) :
    (BitVec.ofNat 64 stride * BitVec.ofNat 64 capacity).toNat = stride * capacity := by
  rw [← BitVec.ofNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]

theorem layout_word {stride capacity : Nat} (fit : FitsLayout stride capacity) :
    FitsWord (stride * capacity) :=
  fit.trans (by decide)

theorem word_increment {index count : Nat} (inside : index < count) (fit : FitsWord count) :
    (BitVec.ofNat 64 index + 1).toNat = index + 1 := by
  rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((Nat.succ_le_of_lt inside).trans_lt fit)]

theorem layout_capacity_word {stride capacity : Nat} (positive : 0 < stride)
    (fit : FitsLayout stride capacity) : FitsWord capacity := by
  have bound := Nat.le_mul_of_pos_left capacity positive
  exact bound.trans_lt (layout_word fit)

theorem layout_mono {stride smaller larger : Nat} (order : smaller ≤ larger)
    (fit : FitsLayout stride larger) : FitsLayout stride smaller :=
  (Nat.mul_le_mul_left stride order).trans_lt fit

/-- From a valid old layout at positive stride, the capacity arithmetic
for a single append is representable, even if the new layout is invalid. -/
theorem push_arithmetic {stride old length : Nat} (positive : 0 < stride)
    (fits : FitsLayout stride old) (used : length ≤ old) :
    FitsWord (2 * old) ∧ FitsWord (length + 1) := by
  have prior : old < 2^63 := (Nat.le_mul_of_pos_left old positive).trans_lt fits
  unfold FitsWord
  omega

/-- Ceiling for a capped workload with at most `peak` live entries.
The `minimum` parameter describes the growth policy's first reservation. -/
def requestCeiling (minimum peak : Nat) : Nat :=
  max minimum (max peak (2 * (peak - 1)))

theorem exact_request_le_ceiling (minimum peak : Nat) : peak ≤ requestCeiling minimum peak :=
  (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)

/-- A full vector requests space for one more element. This bound is for
a proposed reservation no larger than the usual geometric growth rule. -/
theorem push_request_le_ceiling {minimum peak old proposed : Nat}
    (next : old + 1 ≤ peak) (growth : proposed ≤ max minimum (max (old + 1) (2 * old))) :
    proposed ≤ requestCeiling minimum peak := by
  unfold requestCeiling
  apply growth.trans
  exact max_le_max (Nat.le_refl _) (max_le_max next (Nat.mul_le_mul_left _ (by omega)))

structure PlanLayouts (states edges : Nat) : Prop where
  stateGrowth : FitsLayout stateBytes (requestCeiling 4 states)
  transitionGrowth : FitsLayout transitionBytes (requestCeiling 4 edges)

structure ArenaLayouts (arena : Arena) : Prop where
  states : FitsLayout stateBytes arena.length
  stateGrowth : FitsLayout stateBytes (requestCeiling 4 arena.length)
  marks : FitsLayout 1 arena.length
  subsets : FitsLayout usizeBytes (requestCeiling 4 arena.length)
  epsilon : ∀ row ∈ arena, FitsLayout usizeBytes (requestCeiling 4 row.epsilon.length)
  transitions : ∀ row ∈ arena, FitsLayout transitionBytes (requestCeiling 4 row.transitions.length)
  labels : ∀ row ∈ arena, ∀ edge ∈ row.transitions, FitsLayout intervalBytes edge.label.val.length

theorem request_ceiling_mono {minimum small large : Nat} (bound : small ≤ large) :
    requestCeiling minimum small ≤ requestCeiling minimum large :=
  max_le_max (Nat.le_refl _) (max_le_max bound (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right bound _)))

private theorem row_sizes {arena : Arena} {row : State} (member : row ∈ arena) :
    row.epsilon.length + row.transitions.length ≤ edgeCount arena := by
  induction arena with
  | nil => simp at member
  | cons first rest ih =>
    rw [MatchSource.count_cons]
    rcases List.mem_cons.mp member with same | later
    · rw [same]; omega
    · have bound := ih later
      omega

theorem label_layout (label : RustAstAdapter.CheckedSet)
    (admitted : RustNfaArena.labelAdmitted label = true) :
    FitsLayout intervalBytes label.val.length := by
  have length := RustCostedBuilderPreflightBudget.unicode_label_length_bound label admitted
  apply layout_mono length
  change 8 * 0x110000 < 2^63
  decide

theorem arena_layouts {arena : Arena} {states edges : Nat}
    (plan : PlanLayouts states edges)
    (stateBound : arena.length ≤ states) (edgeBound : edgeCount arena ≤ edges)
    (admitted : ∀ row ∈ arena, ∀ edge ∈ row.transitions, RustNfaArena.labelAdmitted edge.label = true) :
    ArenaLayouts arena := by
  have stateGrowth := layout_mono (request_ceiling_mono stateBound) plan.stateGrowth
  have stateExact := layout_mono (exact_request_le_ceiling 4 arena.length) stateGrowth
  have transitionGrowth := plan.transitionGrowth
  refine ⟨stateExact, stateGrowth, ?_, ?_, ?_, ?_, ?_⟩
  · change 48 * arena.length < 2^63 at stateExact
    change 1 * arena.length < 2^63
    omega
  · change 48 * requestCeiling 4 arena.length < 2^63 at stateGrowth
    change 8 * requestCeiling 4 arena.length < 2^63
    omega
  · intro row member
    have size := row_sizes member
    have bound : row.epsilon.length ≤ edges := by omega
    have localFit := layout_mono (request_ceiling_mono bound) transitionGrowth
    change 32 * requestCeiling 4 row.epsilon.length < 2^63 at localFit
    change 8 * requestCeiling 4 row.epsilon.length < 2^63
    omega
  · intro row member
    have size := row_sizes member
    exact layout_mono (request_ceiling_mono (show row.transitions.length ≤ edges by omega))
      transitionGrowth
  · exact fun row member edge found => label_layout edge.label (admitted row member edge found)

theorem arena_row_push_requests {arena : Arena} (layouts : ArenaLayouts arena)
    {row : State} (member : row ∈ arena) :
    (∀ old proposed, old + 1 ≤ row.epsilon.length →
      proposed ≤ max 4 (max (old + 1) (2 * old)) → FitsLayout usizeBytes proposed) ∧
    (∀ old proposed, old + 1 ≤ row.transitions.length →
      proposed ≤ max 4 (max (old + 1) (2 * old)) → FitsLayout transitionBytes proposed) :=
  ⟨fun _ _ next growth => layout_mono (push_request_le_ceiling next growth) (layouts.epsilon row member),
    fun _ _ next growth => layout_mono (push_request_le_ceiling next growth)
      (layouts.transitions row member)⟩

theorem closure_worklist_layouts {graph : Nfa} (layouts : ArenaLayouts graph.states)
    {seeds done : List Nat} {work : RustNfaClosure.Worklist}
    (valid : RustNfaClosure.Invariant graph seeds done work) :
    FitsLayout 1 work.marks.length ∧
    FitsLayout usizeBytes (requestCeiling 4 work.pending.length) := by
  have count := RustNfaClosure.count_bound valid
  exact ⟨valid.size ▸ layouts.marks,
    layout_mono (request_ceiling_mono (show work.pending.length ≤ graph.states.length by omega))
      layouts.subsets⟩

theorem captured_closure_layout {rs : RustNfaArena.Resources} {graph : Nfa}
    (wf : NfaWF rs graph) (layouts : ArenaLayouts graph.states) (seeds : List Nat)
    (valid : ∀ seed ∈ seeds, seed < graph.states.length) :
    ∃ ids, MatchRelA4Closure.execute MatchRelA4Closure.capturedClosure graph rs.stateSlots seeds =
      some ids ∧ FitsLayout usizeBytes (requestCeiling 4 ids.length) := by
  obtain ⟨ids, ran, _, _, count, _⟩ :=
    MatchRelA4Closure.captured_closure_reach wf wf.stateSlots seeds valid
  exact ⟨ids, ran, layout_mono (request_ceiling_mono count) layouts.subsets⟩

theorem reverse_prefix_counts (graph : Nfa) (n : Nat) {rows : Array State}
    (ran : MatchSource.executeWrites (MatchSource.blankArray graph.states.length)
      ((MatchSource.flattenRows 0 graph.states).take n) = some rows) :
    rows.toList.length = graph.states.length ∧ edgeCount rows.toList ≤ edgeCount graph.states := by
  refine ⟨?_, ?_⟩
  · rw [Array.length_toList, MatchSource.execute_size ran]
    simp [MatchSource.blankArray]
  · rw [MatchSource.sequence_cost ran, MatchSource.blank_count, Nat.zero_add]
    rw [List.length_take, MatchSource.tape_count]
    exact Nat.min_le_right _ _

theorem reverse_prefix_layouts {graph : Nfa} (plan : PlanLayouts graph.states.length (edgeCount graph.states))
    (n : Nat) {rows : Array State}
    (ran : MatchSource.executeWrites (MatchSource.blankArray graph.states.length)
      ((MatchSource.flattenRows 0 graph.states).take n) = some rows)
    (admitted : ∀ row ∈ rows.toList, ∀ edge ∈ row.transitions, RustNfaArena.labelAdmitted edge.label = true) :
    ArenaLayouts rows.toList := by
  obtain ⟨states, edges⟩ := reverse_prefix_counts graph n ran
  exact arena_layouts plan states.le edges admitted

theorem configured_layouts {j : MatchConfig.Job} {c : MatchConfig.Checked}
    (size : MatchConfig.Sized j.rs.wordMax c.val) {z : RustParserRecursive.Parsed}
    (parsed : ParserSites.parse (MatchConfig.request j c).policy j.pattern = .ok z)
    (room : MatchArena.Room j.rs z.expr)
    (plan : PlanLayouts (stateCost j.rs.wordMax z.expr) (edgeCost j.rs.wordMax z.expr)) :
    ∃ graph, NfaWF j.rs graph ∧ ArenaLayouts graph.states ∧
      (∀ mode : MatchOrient.Mode,
        MatchRelC1ReverseSeed.compileRoute j.rs mode (eraseAnchors z.expr) =
          some (graph, MatchArena.routedGraph graph mode) ∧
        ArenaLayouts (MatchArena.routedGraph graph mode).states) := by
  have fits := (MatchArena.fit_erased j.rs z.expr).mpr ((MatchArena.parsed_fit size parsed).mpr room)
  obtain ⟨admitted, envelope⟩ := (MatchArena.preflight ..).mp fits
  obtain ⟨graph, built, wf, states, edges, _⟩ :=
    MatchRelC2Compile.linked_compile_represents j.rs (eraseAnchors z.expr) admitted envelope
  have erased : PlanLayouts (stateCost j.rs.wordMax (eraseAnchors z.expr))
      (edgeCost j.rs.wordMax (eraseAnchors z.expr)) := by
    simpa only [stateCost, edgeCost, MatchArena.plan_erased] using plan
  refine ⟨graph, wf, arena_layouts erased states.le edges.le wf.labels, fun mode => ?_⟩
  have routed := MatchRelC1ReverseSeed.routedWF wf mode
  obtain ⟨sameStates, sameEdges⟩ := MatchRelC1ReverseSeed.routed_size_cost wf mode
  refine ⟨?_, arena_layouts erased (sameStates.trans states).le (sameEdges.trans edges).le routed.labels⟩
  simp [MatchRelC1ReverseSeed.compileRoute, built,
    MatchRelC1ReverseSeed.routed_capture_exact wf, Option.pure_def]

end RegexRel.MatchRelC1NfaResource
