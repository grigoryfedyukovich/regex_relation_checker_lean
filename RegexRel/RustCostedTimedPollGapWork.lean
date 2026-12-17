module

public import RegexRel.RustCostedTimedTransitionWorkspace

@[expose] public section

namespace RegexRel.RustCostedTimedPollGapWork

open RustNfaArena (Nfa NfaWF Transition)
open RustNfaMatch (Position Report Trace atLimit expired initial advance)
open RustNfaSubset (Canonical)
open RustSearchExpand (ObservationSupply)
open RustCostedTransition (transitionCost admitted_transition_cost_bound)
open RustCostedWord (letterBudget)

inductive MeteredMoves (graph : Nfa) (capacity : Nat) :
    List Scalar → Position → Report → List Nat → Prop where
  | finished {pos answer} :
      MeteredMoves graph capacity [] pos (RustNfaMatch.finish pos answer) []
  | expired {pos scalar rest} :
      MeteredMoves graph capacity (scalar::rest) pos (RustNfaMatch.expired pos) []
  | refused {pos scalar rest next}
      (calculated : (transitionCost graph capacity pos.subset scalar).result = some next) :
      MeteredMoves graph capacity (scalar::rest) pos (atLimit pos next)
        [(transitionCost graph capacity pos.subset scalar).work]
  | next {pos scalar rest next report costs}
      (calculated : (transitionCost graph capacity pos.subset scalar).result = some next)
      (tail : MeteredMoves graph capacity rest (advance pos next) report costs) :
      MeteredMoves graph capacity (scalar::rest) pos report
        ((transitionCost graph capacity pos.subset scalar).work::costs)

theorem metered_moves_length {graph capacity word position report costs}
    (logged : MeteredMoves graph capacity word position report costs) :
    report.transitions = position.cursor + costs.length := by
  induction logged with
  | finished => simp [RustNfaMatch.finish]
  | expired => simp [RustNfaMatch.expired]
  | refused computed => simp [RustNfaMatch.atLimit]
  | next computed continued ih =>
    rw [ih]
    simp only [advance,List.length_cons]
    omega

theorem timed_trace_meters_each_attempted_transition {resources graph capacity cap deadline clock word position report}
    (wf : NfaWF resources graph) (fit : graph.states.length ≤ capacity)
    (observed : Trace graph capacity cap deadline clock word position report)
    (canonical : Canonical graph.states.length position.subset) (maxEdges width maxEpsilon : Nat)
    (labeled : ∀ row ∈ graph.states, row.transitions.length ≤ maxEdges ∧
      ∀ edge ∈ row.transitions, edge.label.val.length ≤ width)
    (epsilon : ∀ row ∈ graph.states, row.epsilon.length ≤ maxEpsilon) :
    ∃ costs, MeteredMoves graph capacity word position report costs ∧
      ∀ cost ∈ costs, cost ≤ letterBudget graph.states.length maxEdges width maxEpsilon := by
  have metered (pos : Position) (valid : Canonical graph.states.length pos.subset) (scalar : Scalar) :
      (transitionCost graph capacity pos.subset scalar).result = RustNfaStep.step graph capacity pos.subset scalar ∧
      (transitionCost graph capacity pos.subset scalar).work ≤ letterBudget graph.states.length maxEdges width maxEpsilon := by
    obtain ⟨exact,bound⟩ := admitted_transition_cost_bound wf capacity fit pos.subset scalar valid
      maxEdges width maxEpsilon labeled epsilon
    have size := RustCostedTimedMatchStorage.canonical_key_length_le _ _ valid
    have bigger := Nat.mul_le_mul_right (1+maxEdges*(2*width+2)) size
    unfold letterBudget
    exact ⟨exact,by omega⟩
  induction observed with
  | finish accepted => exact ⟨[],.finished,by simp⟩
  | timeout late => exact ⟨[],.expired,by simp⟩
  | @limit pos scalar rest next timely moved fresh full =>
    obtain ⟨exact,cost⟩ := metered pos canonical scalar
    exact ⟨_,.refused (exact.trans moved),by simpa only [List.mem_singleton,forall_eq] using cost⟩
  | @take pos scalar rest next report timely moved room continued ih =>
    obtain ⟨actual,read,sorted,_⟩ := RustNfaStep.step_semantic wf capacity fit pos.subset scalar canonical
    have nextCanonical : Canonical graph.states.length (advance pos next).subset :=
      (Option.some.inj (read.symm.trans moved)) ▸ sorted
    obtain ⟨costs,logged,bounds⟩ := ih nextCanonical
    obtain ⟨exact,cost⟩ := metered pos canonical scalar
    refine ⟨_,.next (exact.trans moved) logged,?_⟩
    intro value member
    rcases List.mem_cons.mp member with rfl | listed
    · exact cost
    · exact bounds value listed

end RegexRel.RustCostedTimedPollGapWork
