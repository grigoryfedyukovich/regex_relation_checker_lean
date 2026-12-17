module

public import RegexRel.RustCostedTimedCompiledMatch
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace RegexRel.RustCostedTimedMatchStorage

open RustAstAdapter (Expr)
open RustNfaArena (Resources NfaWF)
open RustNfaSubset (Canonical)
open RustNfaMatch (Position Report Trace Key advance initial run)
open RustSearchExpand (ObservationSupply)
open RustNfaCompile (SourceAdmissible BuildEnvelope from_expr_contract stateCost)
open RustCostedTimedCompiledMatch (runCompiled run_compiled_match_exact)

theorem canonical_key_length_le (states : Nat) (key : Key) (canonical : Canonical states key) :
    key.length ≤ states := by
  have distinct : key.Nodup := canonical.1.imp Nat.ne_of_lt
  have inRange : key.toFinset ⊆ Finset.range states := by
    intro id member
    exact Finset.mem_range.mpr (canonical.2 id (List.mem_toFinset.mp member))
  simpa [List.toFinset_card_of_nodup distinct] using Finset.card_le_card inRange

structure PositionBound (states cap : Nat) (position : Position) : Prop where
  active : Canonical states position.subset
  remembered : ∀ key ∈ position.seen, Canonical states key
  count : position.seen.card ≤ max 1 cap

def positionCells (position : Position) : Nat :=
  position.subset.length + position.seen.sum (fun key => 1+key.length)

/-- A state-limit report may retain one newly computed, refused key while
the admitted cache is full. Timeout reports have no extra key. -/
def refusedCells (report : Report) : Nat :=
  match report.stop with
  | .stateLimit refused => refused.length
  | _ => 0

def matchReportCellBudget (states cap : Nat) : Nat :=
  2*states + max 1 cap * (1+states)

private theorem position_cells_bound {states cap : Nat} {position : Position}
    (safe : PositionBound states cap position) :
    positionCells position ≤ states + max 1 cap*(1+states) := by
  have sum : position.seen.sum (fun key => 1+key.length) ≤
      position.seen.sum (fun _ => 1+states) := by
    apply Finset.sum_le_sum
    intro key member
    exact Nat.add_le_add_left (canonical_key_length_le _ _ (safe.remembered key member)) 1
  rw [Finset.sum_const, nsmul_eq_mul] at sum
  have current := canonical_key_length_le _ _ safe.active
  unfold positionCells
  exact Nat.add_le_add current (sum.trans (Nat.mul_le_mul_right _ safe.count))

private theorem trace_keys_preserved {resources graph slots cap deadline clock word position report}
    (wf : NfaWF resources graph) (slotsFit : graph.states.length ≤ slots)
    (trace : Trace graph slots cap deadline clock word position report)
    (safe : PositionBound graph.states.length cap position) :
    PositionBound graph.states.length cap report.position ∧
      refusedCells report ≤ graph.states.length := by
  induction trace with
  | finish accepted => exact ⟨safe,Nat.zero_le _⟩
  | timeout late => exact ⟨safe,Nat.zero_le _⟩
  | @limit position scalar more next timely moved fresh full =>
    obtain ⟨checked,built,canonical,_⟩ := RustNfaStep.step_semantic wf slots slotsFit position.subset scalar safe.active
    have eq := Option.some.inj (moved.symm.trans built)
    exact ⟨safe,canonical_key_length_le _ _ (eq.symm ▸ canonical)⟩
  | @take position scalar more next report timely moved room continued ih =>
    obtain ⟨checked,built,canonical,_⟩ := RustNfaStep.step_semantic wf slots slotsFit position.subset scalar safe.active
    have eq := Option.some.inj (moved.symm.trans built)
    have freshCanonical : Canonical graph.states.length next := eq.symm ▸ canonical
    refine ih ⟨freshCanonical,?_,?_⟩
    · intro key member
      rcases Finset.mem_insert.mp member with rfl | recorded
      · exact freshCanonical
      · exact safe.remembered key recorded
    · rw [RustNfaMatch.advance_card]
      by_cases already : next ∈ position.seen
      · simpa only [ite_eq_left already] using safe.count
      · rw [ite_eq_right already]
        exact (Nat.succ_le_of_lt (room.resolve_left already)).trans (Nat.le_max_right _ _)

theorem native_match_report_storage_bound {resources graph slots cap deadline clock word report}
    (wf : NfaWF resources graph) (slotsFit : graph.states.length ≤ slots)
    (ran : run graph slots cap deadline clock word = some report) :
    positionCells report.position + refusedCells report ≤ matchReportCellBudget graph.states.length cap := by
  obtain ⟨start,started,canonical,_⟩ := RustNfaStep.start_semantic wf slots slotsFit
  have executed : RustNfaMatch.loop graph slots cap deadline clock word (initial start) = some report := by
    simpa [run,started] using ran
  have initialBound : PositionBound graph.states.length cap (initial start) := by
    refine ⟨canonical,?_,?_⟩
    · intro key member
      have equal : key = start := Finset.mem_singleton.mp member
      exact equal.symm ▸ canonical
    · change ({start} : Finset Key).card ≤ max 1 cap
      rw [Finset.card_singleton]
      exact Nat.le_max_left _ _
  have trace := (RustNfaMatch.loop_trace _ _ _ _ _ _ _ _).mp executed
  obtain ⟨safe,refused⟩ := trace_keys_preserved wf slotsFit trace initialBound
  have resident := position_cells_bound safe
  unfold matchReportCellBudget
  omega

theorem compiled_timed_match_storage_bound (resources : Resources) (source : Expr)
    (admitted : SourceAdmissible resources.wordMax source) (envelope : BuildEnvelope resources [] source)
    (cap deadline : Nat) (clock : ObservationSupply) (word : List Scalar) (report : Report)
    (returned : runCompiled resources source cap deadline clock word = some report) :
    positionCells report.position + refusedCells report ≤
      matchReportCellBudget (stateCost resources.wordMax source) cap := by
  obtain ⟨graph,built,wf,stateCount,_,_⟩ := from_expr_contract resources source admitted envelope
  rw [run_compiled_match_exact,built,Option.bind_some] at returned
  simpa only [stateCount] using native_match_report_storage_bound wf wf.stateSlots returned

end RegexRel.RustCostedTimedMatchStorage
