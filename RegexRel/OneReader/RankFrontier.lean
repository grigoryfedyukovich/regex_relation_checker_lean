import RegexRel.OneReader.RankValidator

/-! Exact finite inventory for the remaining direct calls. This is computed
from the three core programs and their policies. A name on this list need
not be executed on every input. The validator case is further restricted
by the actual witness field. -/
namespace RegexRel.OneReader.ClosedRegistry
open ValueMemory
set_option maxHeartbeats 7000000
set_option maxRecDepth 32000

def Portal.unresolved (p : Portal) : List String :=
  ["parse","Nfa::from_expr","unsupported_report","build_refusal_report"] ++
  match p with
  | .membership => ["<dyn RelationBackend as RelationBackend>::match_input",
                    "report_from_match_outcome","validate_match_witness"]
  | .empty => ["<dyn RelationBackend as RelationBackend>::analyze_empty_expr",
               "report_from_empty_outcome","validate_empty_witness"]
  | .binary => ["<dyn RelationBackend as RelationBackend>::analyze_binary_expr",
                "report_from_binary_outcome","validate_binary_witness"]

def Portal.remainingNames (p : Portal) : List String :=
  (callNames p.code).eraseDups.filter (fun n => p.core.policy.child n && !Ranked.handled n)

theorem Portal.inventory (p : Portal) :
    (p.remainingNames.all (fun n => p.unresolved.contains n) &&
     p.unresolved.all (fun n => p.remainingNames.contains n)) = true ∧
    p.unresolved.length = 7 ∧ p.unresolved.Nodup := by
  cases p <;> decide

theorem Portal.in_inventory (p : Portal) {n : String} (site : n ∈ callNames p.code) :
    n ∈ p.unresolved ↔ p.core.policy.child n = true ∧ Ranked.handled n = false := by
  obtain ⟨small,full⟩ := Bool.and_eq_true_iff.mp p.inventory.1
  have iff : n ∈ p.unresolved ↔ n ∈ p.remainingNames :=
    ⟨fun h => List.contains_iff_mem.mp (List.all_eq_true.mp full n h),
     fun h => List.contains_iff_mem.mp (List.all_eq_true.mp small n h)⟩
  rw [iff]
  simp [remainingNames,site]

theorem Invocation.in_inventory (a : Invocation) (w : World) {r : CallRecord}
    (mem : r ∈ a.reached w) :
    r.name ∈ a.command.portal.unresolved ↔
      a.command.portal.core.policy.child r.name = true ∧ Ranked.handled r.name = false := by
  apply Portal.in_inventory
  unfold reached at mem
  cases ran : runCalls w a.command.portal.code a.setup.fuel 0 a.core.initial with
  | none => simp [ran] at mem
  | some p =>
    obtain ⟨t,cs⟩ := p
    apply runCalls_name_in_code ran
    simpa only [ran,Option.map_some,Option.getD_some] using mem

theorem Invocation.remaining_iff (a : Invocation) (w : World) :
    a.remaining w ↔ ∀ r ∈ a.reached w, r.name ∈ a.command.portal.unresolved →
      r.Exact (a.rooted w).evaluator := by
  constructor
  · intro h r m i
    obtain ⟨direct,rest⟩ := (a.in_inventory w m).mp i
    exact h r m direct rest
  · intro h r m direct rest
    exact h r m ((a.in_inventory w m).mpr ⟨direct,rest⟩)

theorem Invocation.pending_iff (a : Invocation) (w : World) :
    LiveRelation.pending a w ↔ ∀ r ∈ a.reached w, r.name ∈ a.command.portal.unresolved →
      ¬ LiveRelation.AbsentCall a r → r.Exact (LiveRelation.evaluator (a.rooted w)) := by
  constructor
  · intro h r m i
    obtain ⟨direct,rest⟩ := (a.in_inventory w m).mp i
    exact h r m direct rest
  · intro h r m direct rest
    exact h r m ((a.in_inventory w m).mpr ⟨direct,rest⟩)

end RegexRel.OneReader.ClosedRegistry
