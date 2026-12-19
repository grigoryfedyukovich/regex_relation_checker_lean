module

public import RegexRel.MatchRelC1NfaResourcePrefixes

@[expose] public section

namespace RegexRel.MatchRelC1NfaResource

open RustNfaCompile (stateCost edgeCost)
open MatchRelC1ReverseSeed (stateBytes transitionBytes)

/-- Exact slot cutoffs for the declared two geometric reservation envelopes. -/
theorem plan_layouts_iff (states edges : Nat) :
    PlanLayouts states edges ↔ states ≤ 96076792050570582 ∧ edges ≤ 2^57 := by
  have stateFit : FitsLayout stateBytes (requestCeiling 4 states) ↔
      states ≤ 96076792050570582 := by
    change 48 * max 4 (max states (2 * (states - 1))) < 2^63 ↔ _
    simp only [← Nat.mul_max_mul_left, max_lt_iff]
    omega
  have edgeFit : FitsLayout transitionBytes (requestCeiling 4 edges) ↔ edges ≤ 2^57 := by
    change 32 * max 4 (max edges (2 * (edges - 1))) < 2^63 ↔ _
    simp only [← Nat.mul_max_mul_left, max_lt_iff]
    omega
  exact ⟨fun fit => ⟨stateFit.mp fit.stateGrowth, edgeFit.mp fit.transitionGrowth⟩,
    fun ⟨s, e⟩ => ⟨stateFit.mpr s, edgeFit.mpr e⟩⟩

/-- The plan's edge/state inequality supplies both ceilings from one state
bound, including plans that leave most configured resource slots unused. -/
theorem state_plan_suffices {word : Nat} {expr : RustAstAdapter.Expr}
    (bounded : stateCost word expr ≤ 2^56) :
    PlanLayouts (stateCost word expr) (edgeCost word expr) := by
  have edges := RustNfaCompile.uniform_edge_bound word expr
  apply (plan_layouts_iff ..).mpr
  omega

theorem configured_state_slots_suffice {j : MatchConfig.Job} {c : MatchConfig.Checked}
    (size : MatchConfig.Sized j.rs.wordMax c.val) {z : RustParserRecursive.Parsed}
    (parsed : ParserSites.parse (MatchConfig.request j c).policy j.pattern = .ok z)
    (room : MatchArena.Room j.rs z.expr) (bounded : j.rs.stateSlots ≤ 2^56) :
    ∃ graph, RustNfaArena.NfaWF j.rs graph ∧ ArenaLayouts graph.states ∧
      (∀ mode : MatchOrient.Mode,
        MatchRelC1ReverseSeed.compileRoute j.rs mode (RustParserAnchors.eraseAnchors z.expr) =
          some (graph, MatchArena.routedGraph graph mode) ∧
        ArenaLayouts (MatchArena.routedGraph graph mode).states) :=
  configured_layouts size parsed room (state_plan_suffices (room.1.trans bounded))

end RegexRel.MatchRelC1NfaResource
