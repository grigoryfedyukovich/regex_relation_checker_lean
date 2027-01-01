import RegexRel.OneReader.ClosedPublic
import RegexRel.OneReader.MatchCheckedEntry

/-! Compare the closed public-entry selector with the old Match wrapper's
actual core handoff. Both preserve the same four caller journals. -/
namespace RegexRel.OneReader.ClosedRegistry
open ValueMemory
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem Setup.entryPick_preserves_membership (cfg : Setup) (core : World)
    (gate : MatchRoute.check cfg.img = true)
    (typed : typedAuditGate MatchRoute.coreCapture cfg.img MatchRoute.coreCode = true)
    (n : String) (args : List Val) (s : Store) :
    (MatchCheckedEntry.entryService cfg.img core cfg.fuel).call n args s =
      (cfg.entryPick .membership n args s).bind (fun (f,_) => f.invoke (fun _ => core)) := by
  have compiled := gate
  simp only [MatchRoute.check,Bool.and_eq_true,decide_eq_true_eq] at compiled
  simp only [MatchCheckedEntry.entryService,Setup.entryPick]
  split
  · simp [gate,guard,compiled.2.1,Frame.invoke,Portal.start,Portal.name,Portal.capture,Portal.code,
      typed,Portal.resume,initialCore,passBack,MatchCheckedEntry.passBack,Bind.bind]
  · rename_i noCore
    simp only [Portal.start]
    split <;> first | contradiction | rfl | skip
    rename_i pat input receiver _
    have denied : n ≠ "analyze_match_with_backend" := fun named => noCore pat input receiver named rfl
    simp [Portal.name,denied,Bind.bind]

theorem Setup.membership_entry_answered (cfg : Setup) (core : World)
    (gate : MatchRoute.check cfg.img = true)
    (typed : typedAuditGate MatchRoute.coreCapture cfg.img MatchRoute.coreCode = true)
    {n args s out t}
    (answer : (MatchCheckedEntry.entryService cfg.img core cfg.fuel).call n args s = some (out,t)) :
    ∃ f child, cfg.entryPick .membership n args s = some (f,child) ∧
      n = Portal.membership.name ∧ typedAuditGate MatchRoute.coreCapture cfg.img f.code = true ∧
      f.pc = 0 ∧ f.invoke (fun _ => core) = some (out,t) := by
  rw [cfg.entryPick_preserves_membership core gate typed] at answer
  obtain ⟨⟨f,child⟩,picked,ran⟩ := Option.bind_eq_some_iff.mp answer
  obtain ⟨named,passed,pc⟩ := Setup.entryPick_checked picked
  exact ⟨f,child,picked,named,passed,pc,ran⟩

end RegexRel.OneReader.ClosedRegistry
