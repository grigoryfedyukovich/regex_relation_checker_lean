import RegexRel.OneReader.NoClonesCalls
import RegexRel.OneReader.ClosedSelected

/-! The finite call-name inventories and the selected capture starts
exclude the derived clone bodies. The accessor override is checked
separately because its actual Option clone site is on this route. -/
namespace RegexRel.OneReader.ClosedCli
open ClosedRegistry
open ClosedCallbacks (callbackNames callbackCapture isName isName_iff isChildName Child rules)
open ValueMemory (CallRecord CallbackRequest Frame directFrameStarts directFrameAllowed)
open MatchSizeBuilderCalls (matchCoreFirst matchCoreFirstNames matchCoreE3 matchCoreE3Names)
open RelationDispatch (relationCoreFirst relationCoreFirstNames relationCoreE3 relationCoreE3Names)
set_option maxRecDepth 24000
set_option maxHeartbeats 30000000
set_option linter.unusedSimpArgs false

private theorem names_free :
    (directNames ++ callbackNames ++ rules.map Prod.fst ++ externalNames ++
      matchCoreFirstNames ++ matchCoreE3Names ++ relationCoreFirstNames ++ relationCoreE3Names).all
        (fun name => !trackedCloneName name) = true := by decide +kernel

private theorem inventories :
    directNames.all (fun n => !trackedCloneName n) = true ∧
    callbackNames.all (fun n => !trackedCloneName n) = true ∧
    (rules.map Prod.fst).all (fun n => !trackedCloneName n) = true ∧
    externalNames.all (fun n => !trackedCloneName n) = true ∧
    matchCoreFirstNames.all (fun n => !trackedCloneName n) = true ∧
    matchCoreE3Names.all (fun n => !trackedCloneName n) = true ∧
    relationCoreFirstNames.all (fun n => !trackedCloneName n) = true ∧
    relationCoreE3Names.all (fun n => !trackedCloneName n) = true := by
  simpa [List.all_append,Bool.and_eq_true,and_assoc] using names_free

private theorem free_of_inventory {ns : List String}
    (free : ns.all (fun n => !trackedCloneName n) = true) {n : String} (known : n ∈ ns) :
    trackedCloneName n = false :=
  (Bool.not_eq_true' _).mp (List.all_eq_true.mp free n known)

private theorem nested_no_clone : cloneFreePolicy nested := by
  intro name enabled
  simp only [nested,Bool.or_eq_true] at enabled
  rcases enabled with ((direct|child)|wrapper)|external
  · exact free_of_inventory inventories.1 (List.contains_iff_mem.mp direct)
  · exact free_of_inventory inventories.2.1 (List.contains_iff_mem.mp child)
  · exact free_of_inventory inventories.2.2.1 (isName_iff.mp wrapper)
  · exact free_of_inventory inventories.2.2.2.1 (List.contains_iff_mem.mp external)

private theorem match_no_clone : cloneFreePolicy matchRoot := by
  intro name enabled
  simp only [matchRoot,Bool.or_false,Bool.or_eq_true,matchCoreFirst,matchCoreE3] at enabled
  rcases enabled with direct|external
  · exact free_of_inventory inventories.2.2.2.2.1 (List.contains_iff_mem.mp direct)
  · exact free_of_inventory inventories.2.2.2.2.2.1 (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp external).2)

private theorem relation_no_clone : cloneFreePolicy relationRoot := by
  intro name enabled
  simp only [relationRoot,Bool.or_false,Bool.or_eq_true,relationCoreFirst,relationCoreE3] at enabled
  rcases enabled with direct|external
  · exact free_of_inventory inventories.2.2.2.2.2.2.1 (List.contains_iff_mem.mp direct)
  · exact free_of_inventory inventories.2.2.2.2.2.2.2 (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp external).2)

private theorem budget_no_clone (i : Nat) : cloneFreePolicy (Budget.policy i) := by
  intro name enabled
  unfold Budget.policy at enabled
  split at enabled
  · simp only [Bool.or_false,Bool.or_eq_true,beq_iff_eq] at enabled
    rcases enabled with rfl|member
    · decide +kernel
    · exact free_of_inventory (ns := Budget.services) (by decide +kernel) (List.contains_iff_mem.mp member)
  · simp only [Bool.or_false,beq_iff_eq] at enabled
    subst name
    decide +kernel
  · contradiction

private theorem size_no_clone (i : Nat) : cloneFreePolicy ((SizeRec.sizeLayout #[]).policy i) := by
  intro name enabled
  rcases Bool.or_eq_true_iff.mp enabled with inside|outside
  · rcases Bool.or_eq_true_iff.mp inside with direct|wrap
    · change (name == "count_states" || name == "sum_states" ||
        name == "count_states::{closure#0}" || name == "count_states::{closure#1}") = true at direct
      simp only [Bool.or_eq_true,beq_iff_eq] at direct
      rcases direct with ((rfl|rfl)|rfl)|rfl <;> decide +kernel
    · exact free_of_inventory inventories.2.2.1 (isName_iff.mp (Ranked.sizeWrapper wrap))
  · exact free_of_inventory (ns := Ranked.externalList) (by decide +kernel) (List.contains_iff_mem.mp outside)

theorem install_no_clone_policy (c : ClosedRegistry.Place) : cloneFreePolicy c.policy := by
  cases c with
  | entry k =>
    intro name enabled
    simp only [ClosedRegistry.Place.policy,entryPolicy,Bool.or_false,beq_iff_eq] at enabled
    subst name
    cases k <;> decide +kernel
  | leaf _ => intro n enabled; contradiction
  | budget i => exact budget_no_clone i
  | size i => exact size_no_clone i
  | matchCore => exact match_no_clone
  | emptyCore | binaryCore => exact relation_no_clone
  | direct _ | callback _ => exact nested_no_clone

def cloneLines : List Nat := [selectionClone,probeClone,7219,68380,68812]

theorem cloneRole_listed (role : CloneRole) : role.line ∈ cloneLines := by
  cases role <;> decide +kernel

private theorem direct_lines_free :
    directFrameStarts.all (fun named => !cloneLines.contains named.2) = true := by decide +kernel

private theorem callback_line_free (c : Child) : c.capture.first ∉ cloneLines := by
  cases c with
  | parser child => cases child <;> decide +kernel
  | leaf child => cases child <;> decide +kernel
  | nfa child => cases child <;> decide +kernel
  | report child => cases child <;> decide +kernel

theorem checked_capture_excludes_clones {name cap} (admitted : Admitted name cap) :
    cap.first ∉ cloneLines := by
  rcases admitted with ⟨p,_,rfl⟩|callback|direct
  · cases p <;> decide +kernel
  · obtain ⟨child,_,rfl⟩ := Option.map_eq_some_iff.mp callback
    exact callback_line_free child
  · unfold directFrameAllowed at direct
    intro tracked
    have clear := List.all_eq_true.mp direct_lines_free _ (List.contains_iff_mem.mp direct)
    have yes := List.contains_iff_mem.mpr tracked
    have no := (Bool.not_eq_true' _).mp clear
    rw [yes] at no
    cases no

/-- Every selected original frame has an audited entry distinct from the
five clone bodies. This result identifies the capture independently of
the spelling that led to the selected frame. -/
theorem checked_selected_entry {cfg : Setup} {here n vs s f c}
    (selected : cfg.machine.select here n vs s = some (f,c)) :
    ∃ cap, ValueMemory.parserTypedAuditGate cap cfg.img f.code = true ∧ cap.first ∉ cloneLines := by
  unfold ClosedRegistry.Machine.select at selected
  split at selected
  · obtain ⟨cap,admitted,typed,_⟩ := Setup.pick_checked selected
    exact ⟨cap,typed,checked_capture_excludes_clones admitted⟩
  · contradiction

def CheckedNoncloneBody (img : Array String) (code : List Code) : Prop :=
  ∃ cap : LinkedBodies.Capture, cap.check img = true ∧ cap.first ∉ cloneLines ∧
    (compile cap.text = some code ∨ ValueMemory.parserTypedAuditGate cap img code = true)

theorem checked_override_entry {cfg : Setup} {here : SelectionContext ClosedRegistry.Place} {n vs s f c}
    (selected : (withAccessor cfg.machine cfg.img).select here n vs s = some (f,c)) :
    CheckedNoncloneBody cfg.img f.code := by
  unfold ClosedRegistry.Machine.select at selected
  split at selected
  · cases here with
    | accessor r => cases selected
    | core r place =>
      change ((cfg.pick place n vs s).map _) = some (f,c) at selected
      obtain ⟨⟨raw,next⟩,picked,ret⟩ := Option.map_eq_some_iff.mp selected
      change (if n = selectionMethod ∧ Cell.selectionCapture.check cfg.img = true ∧
          defaultSelectionFrame raw then (r.replaceFrame raw,SelectionContext.accessor r)
        else (raw,SelectionContext.core r next)) = (f,c) at ret
      by_cases gate : n = selectionMethod ∧ Cell.selectionCapture.check cfg.img = true ∧
        defaultSelectionFrame raw
      · rw [ite_eq_left gate] at ret
        cases ret
        exact ⟨Cell.selectionCapture,gate.2.1,by decide +kernel,.inl accessor_compiled⟩
      · rw [ite_eq_right gate] at ret
        cases ret
        obtain ⟨cap,admitted,typed,_⟩ := Setup.pick_checked picked
        exact ⟨cap,ValueMemory.parserTypedAuditGate_capture typed,
          checked_capture_excludes_clones admitted,.inr typed⟩
  · contradiction

variable {C : Type}

def HasSelectionFrame (j : Job (SelectionContext C)) : Prop :=
  match j.ctx with
  | .core _ _ => True
  | .accessor r => ∃ finish, j = job (r.frame finish) (.accessor r)

theorem actually_selected_frame (p : ClosedRegistry.Machine C) (img : Array String)
    {here : SelectionContext C} {name args s f next}
    (chosen : (withAccessor p img).select here name args s = some (f,next)) :
    HasSelectionFrame (job f next) := by
  unfold ClosedRegistry.Machine.select at chosen
  split at chosen
  · cases here with
    | accessor r => cases chosen
    | core r c =>
      change ((p.pick c name args s).map _) = some (f,next) at chosen
      obtain ⟨⟨raw,ctx⟩,_,ret⟩ := Option.map_eq_some_iff.mp chosen
      change (if name = selectionMethod ∧ Cell.selectionCapture.check img = true ∧
          defaultSelectionFrame raw then (r.replaceFrame raw,SelectionContext.accessor r)
        else (raw,SelectionContext.core r ctx)) = (f,next) at ret
      by_cases gate : name = selectionMethod ∧ Cell.selectionCapture.check img = true ∧
        defaultSelectionFrame raw
      · rw [ite_eq_left gate] at ret
        cases ret
        exact ⟨_,rfl⟩
      · rw [ite_eq_right gate] at ret
        cases ret
        trivial
  · contradiction

theorem actual_child_frame (p : ClosedRegistry.Machine C) (img : Array String)
    {d : Nat} {j child : Job (SelectionContext C)}
    (childJob : child ∈ (withAccessor p img).children d j) : HasSelectionFrame child := by
  obtain ⟨request,_,selected⟩ := List.mem_filterMap.mp childJob
  obtain ⟨⟨f,next⟩,chosen,rfl⟩ := Option.map_eq_some_iff.mp selected
  exact actually_selected_frame p img chosen

theorem directory_frame (p : ClosedRegistry.Machine C) (img : Array String)
    {depth d : Nat} {root entered : Job (SelectionContext C)}
    (rootFrame : HasSelectionFrame root)
    (member : (d,entered) ∈ (withAccessor p img).directory depth root) :
    HasSelectionFrame entered := by
  induction depth generalizing root with
  | zero =>
    simp only [ClosedRegistry.Machine.directory,List.mem_singleton] at member
    have same : entered = root := congrArg Prod.snd member
    rwa [same]
  | succ depth ih =>
    simp only [ClosedRegistry.Machine.directory,List.mem_cons] at member
    rcases member with head|later
    · have same : entered = root := congrArg Prod.snd head
      rwa [same]
    · obtain ⟨next,child,member⟩ := List.mem_flatMap.mp later
      exact ih (actual_child_frame p img child) member

theorem reached_frame_calls (p : ClosedRegistry.Machine C) (img : Array String)
    (free : ∀ c, cloneFreePolicy (p.policy c))
    {d : Nat} {entered : Job (SelectionContext C)}
    (frame : HasSelectionFrame entered) {record : CallRecord}
    (reached : record ∈ (withAccessor p img).records d entered) : ¬ TrackedCloneCall record.name := by
  cases context : entered.ctx with
  | core r c =>
    have allowed := recorded_policy (withAccessor p img) reached
    rw [context] at allowed
    have safe := free c _ allowed
    rintro ⟨clone,_⟩
    rw [safe] at clone
    cases clone
  | accessor r =>
    rw [HasSelectionFrame,context] at frame
    obtain ⟨finish,rfl⟩ := frame
    exact accessor_only_option p img r d finish reached

theorem reached_frame_requests (p : ClosedRegistry.Machine C) (img : Array String)
    (free : ∀ c, cloneFreePolicy (p.policy c))
    {d : Nat} {entered : Job (SelectionContext C)}
    (frame : HasSelectionFrame entered) {record : CallRecord}
    (reached : record ∈ (withAccessor p img).records (d+1) entered)
    {request : CallbackRequest Store}
    (requested : request ∈ (withAccessor p img).requests d entered.ctx record) :
    trackedCloneName request.name = false := by
  cases context : entered.ctx with
  | core r c =>
    apply requests_free (withAccessor p img) _ reached requested
    simpa only [context,withAccessor] using free c
  | accessor r =>
    rw [HasSelectionFrame,context] at frame
    obtain ⟨finish,rfl⟩ := frame
    exact accessor_no_clone_request p img r d finish reached requested

end RegexRel.OneReader.ClosedCli
