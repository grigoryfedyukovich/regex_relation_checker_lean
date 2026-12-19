module

public import RegexRel.MatchRelC1ReverseSeedImage

@[expose] public section

namespace RegexRel.MatchRelC1ReverseSeed

open RustNfaArena (Nfa NfaWF Resources State Transition edgeCount interpret)
open RustAstAdapter (Expr)
open RustPublicParsedMatch (sourceWord)
open MatchRelC2Compile (pinnedRoot pinnedBuilder)
open MatchRelC1MirReverseCaptured (reversed)

theorem captured_transition_clone (edge : Transition) :
    capturedClone.transition cloneLabel edge = edge := by
  cases edge
  simp [capturedClone, CloneProgram.transition, clone_label_exact]

theorem captured_state_clone (row : State) : capturedClone.state cloneLabel row = row := by
  have each : capturedClone.transition cloneLabel = id := funext captured_transition_clone
  rw [CloneProgram.state, each]
  cases row
  simp [capturedClone]

theorem pinned_initial_exact (n : Nat) : pinnedInitial.initial n = MatchSource.blankArray n := by
  change Array.replicate n (capturedClone.state cloneLabel pinnedInitial.seed.state) =
    MatchSource.blankArray n
  rw [captured_state_clone, decoded_default_seed_empty]
  rfl

theorem reverse_with_captured_seed (graph : Nfa) :
    pinnedInitial.execute reversed graph = MatchSource.reverseArray graph := by
  have route : pinnedInitial.execute reversed graph = reversed.run cloneLabel graph := by
    rw [SeededReverse.execute, MatchRelC1MirReverse.Control.run, pinned_initial_exact]
  exact route.trans (MatchRelC1MirReverse.captured_reverse_exact cloneLabel clone_label_exact graph)

theorem reverse_seed_mirror {rs : Resources} {graph : Nfa} (wf : NfaWF rs graph) :
    pinnedInitial.execute reversed graph = some (MatchArena.mirror graph) :=
  (reverse_with_captured_seed graph).trans (MatchRelC1.array_eq_mirror wf).1

/-- If the vector byte reservation fits the signed native address span,
the size multiplication is represented exactly by the usize word. -/
theorem state_vector_word_exact (count : Nat) (addressable : count * stateBytes < 2^63) :
    (BitVec.ofNat 64 count * BitVec.ofNat 64 stateBytes).toNat = count * stateBytes := by
  rw [← BitVec.ofNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
    (addressable.trans (by decide : 2^63 < 2^64))]

theorem native_state_index (graph : Nfa) (index : Nat) (present : index < graph.states.length)
    (addressable : graph.states.length * stateBytes < 2^63) :
    (BitVec.ofNat 64 index + 1).toNat = index + 1 := by
  have count : index + 1 < 2^64 := by
    change graph.states.length * 48 < 2^63 at addressable
    omega
  rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
    ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt count]

def routed (mode : MatchOrient.Mode) (graph : Nfa) : Option Nfa :=
  match mode with
  | .forward | .auto => some graph
  | .reversed => pinnedInitial.execute reversed graph

theorem routed_capture_exact {rs : Resources} {graph : Nfa} (wf : NfaWF rs graph)
    (mode : MatchOrient.Mode) : routed mode graph = some (MatchArena.routedGraph graph mode) := by
  cases mode with
  | forward | auto => rfl
  | reversed => exact reverse_seed_mirror wf

def compileRoute (rs : Resources) (mode : MatchOrient.Mode) (expr : Expr) :
    Option (Nfa × Nfa) := do
  let original ← pinnedRoot.execute pinnedBuilder.buildFrom rs expr
  let routed ← routed mode original
  return (original, routed)

theorem routedWF {rs : Resources} {graph : Nfa} (wf : NfaWF rs graph) :
    ∀ mode : MatchOrient.Mode, NfaWF rs (MatchArena.routedGraph graph mode)
  | .forward | .auto => wf
  | .reversed => MatchArena.mirror_wf wf

theorem routed_size_cost {rs : Resources} {graph : Nfa} (wf : NfaWF rs graph)
    (mode : MatchOrient.Mode) :
    (MatchArena.routedGraph graph mode).states.length = graph.states.length ∧
      edgeCount (MatchArena.routedGraph graph mode).states = edgeCount graph.states := by
  cases mode with
  | forward | auto => exact ⟨rfl, rfl⟩
  | reversed => exact ⟨MatchArena.mirror_size _, MatchArena.mirror_cost wf⟩

theorem subject_route_language {rs : Resources} {graph : Nfa} (wf : NfaWF rs graph)
    (mode : MatchOrient.Mode) (subject : String) :
    sourceWord (MatchOrient.send mode subject) ∈
      (interpret (MatchArena.routedGraph graph mode) (routedWF wf mode)).toMathlib.accepts ↔
      sourceWord subject ∈ (interpret graph wf).toMathlib.accepts := by
  cases mode with
  | forward | auto => rfl
  | reversed =>
    change sourceWord (MatchOrient.flipText subject) ∈
      (interpret (MatchArena.mirror graph) (MatchArena.mirror_wf wf)).toMathlib.accepts ↔ _
    have language := (MatchRelC1MirReverse.captured_reverse_language wf cloneLabel clone_label_exact).2
    rw [language, MatchOrient.flip_word, List.reverse_reverse]

/-- The executable compile and routing stages retain the original graph
for independent replay and provide the worker's directed graph. -/
theorem compile_route_refines (rs : Resources) (mode : MatchOrient.Mode) (expr : Expr)
    (admitted : RustNfaCompile.SourceAdmissible rs.wordMax expr)
    (envelope : RustNfaCompile.BuildEnvelope rs [] expr) :
    ∃ graph, compileRoute rs mode expr = some (graph, MatchArena.routedGraph graph mode) ∧
      ∃ wf : NfaWF rs graph,
        (MatchArena.routedGraph graph mode).states.length = RustNfaCompile.stateCost rs.wordMax expr ∧
        edgeCount (MatchArena.routedGraph graph mode).states = RustNfaCompile.edgeCost rs.wordMax expr ∧
        ∀ subject, sourceWord (MatchOrient.send mode subject) ∈
          (interpret (MatchArena.routedGraph graph mode) (routedWF wf mode)).toMathlib.accepts ↔
          sourceWord subject ∈ expr.denote := by
  obtain ⟨graph, build, wf, states, edges, meaning⟩ :=
    MatchRelC2Compile.linked_compile_represents rs expr admitted envelope
  have route : compileRoute rs mode expr = some (graph, MatchArena.routedGraph graph mode) := by
    simp [compileRoute, build, routed_capture_exact wf, Option.pure_def]
  obtain ⟨sameStates, sameEdges⟩ := routed_size_cost wf mode
  refine ⟨graph, route, wf, sameStates.trans states, sameEdges.trans edges, fun subject => ?_⟩
  exact (subject_route_language wf mode subject).trans
    (((interpret graph wf).accepts_iff_mathlib (sourceWord subject)).symm.trans (meaning _))

/-- The original graph remains available to the public validation path.
Running the linked validator on either graph yields the same Boolean
answer after applying the captured orientation to the routed subject. -/
theorem compiled_route_replay (rs : Resources) (mode : MatchOrient.Mode) (expr : Expr)
    (admitted : RustNfaCompile.SourceAdmissible rs.wordMax expr)
    (envelope : RustNfaCompile.BuildEnvelope rs [] expr) (subject : String) :
    ∃ graph, compileRoute rs mode expr = some (graph, MatchArena.routedGraph graph mode) ∧
      ∃ answer,
        MatchRelA4Linked.bit rs.stateSlots graph subject = some answer ∧
        MatchRelA4Linked.bit rs.stateSlots (MatchArena.routedGraph graph mode)
          (MatchOrient.send mode subject) = some answer ∧
        (answer = true ↔ sourceWord subject ∈ expr.denote) := by
  obtain ⟨graph, compiled, wf, _, _, target⟩ := compile_route_refines rs mode expr admitted envelope
  have directed := routedWF wf mode
  obtain ⟨first, ⟨_, original, originalLanguage, _, _, _, _⟩, _⟩ :=
    MatchRelA4Linked.validator_refines wf wf.stateSlots subject
  obtain ⟨last, ⟨_, route, routeLanguage, _, _, _, _⟩, _⟩ :=
    MatchRelA4Linked.validator_refines directed directed.stateSlots (MatchOrient.send mode subject)
  have agrees : first.exit.bit = last.exit.bit := by
    have same := originalLanguage.trans ((subject_route_language wf mode subject).symm.trans routeLanguage.symm)
    cases before : first.exit.bit <;> cases after : last.exit.bit <;>
      simp [before, after] at same ⊢
  refine ⟨graph, compiled, first.exit.bit, original, ?_, ?_⟩
  · simpa only [agrees] using route
  · rw [agrees]
    exact routeLanguage.trans (target subject)


end RegexRel.MatchRelC1ReverseSeed
