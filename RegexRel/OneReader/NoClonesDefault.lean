import RegexRel.OneReader.NoClonesCalls
import RegexRel.OneReader.ClosedSelected
import RegexRel.OneReader.NoClonesDefaultSpan

/-! Recover the default method selected by the built-in portal machinery
from its pinned span. This identifies when the CLI's live dispatch
replaces that method with the OrientedBackend override. -/
namespace RegexRel.OneReader.ClosedCli
open ClosedImage (Body Location directBody location readCapture)
open ClosedRegistry (Setup Job)
open ValueMemory (Frame directBodyStart)
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

private theorem default_location :
    location 6499 = some defaultSelectionLocation := by rfl

private theorem default_start :
    directBodyStart selectionMethod = some 6499 := by rfl

private theorem default_body {pin img : Array String} {b : Body}
    (gate : Leaves.Id.selection.capture.check pin = true)
    (found : directBody pin img selectionMethod = some b) :
    b.capture.first = 6499 ∧ b.code = defaultSelectionCode := by
  simp only [directBody,default_start,default_location,Bind.bind,Option.bind_some] at found
  obtain ⟨body,loaded,ok⟩ := Option.bind_eq_some_iff.mp found
  split at ok
  · cases Option.some.inj ok
    simp only [ClosedImage.load,Bind.bind,Option.bind_eq_some_iff] at loaded
    obtain ⟨cap,captured,locals,_,code,compiled,eq⟩ := loaded
    cases Option.some.inj eq
    obtain ⟨line,body⟩ := default_capture gate captured
    refine ⟨line,?_⟩
    rw [body] at compiled
    have exactCode : compileTyped (ValueMemory.LocalLayout.lookup locals)
        Leaves.Id.selection.capture.text = some defaultSelectionCode := by cbv
    rw [exactCode] at compiled
    exact (Option.some.inj compiled).symm
  · cases ok

private theorem default_frame_shape {cfg : Setup} {c : ClosedRegistry.Place} {args s f next}
    (pin : Leaves.Id.selection.capture.check cfg.pin = true)
    (selected : cfg.machine.select c selectionMethod args s = some (f,next)) :
    f.code = defaultSelectionCode ∧ f.pc = 0 ∧ f.fuel = cfg.fuel := by
  unfold ClosedRegistry.Machine.select at selected
  split at selected
  · rename_i active
    change cfg.pick c selectionMethod args s = some (f,next) at selected
    unfold Setup.pick at selected
    split at selected
    · have n := (Setup.entryPick_checked selected).1
      rename_i k
      cases k <;> contradiction
    · contradiction
    · rename_i i
      change (ClosedRegistry.Budget.policy i).child selectionMethod = true at active
      unfold ClosedRegistry.Budget.policy at active
      split at active <;> contradiction
    · contradiction
    · have top : cfg.pickRoot c selectionMethod args s =
          cfg.standardPick c selectionMethod args s := by rfl
      simp only [top,ite_self,Setup.standardPick] at selected
      have noCallback : ClosedCallbacks.isChildName selectionMethod = false := by decide +kernel
      simp only [noCallback,Bool.false_eq_true,ite_false] at selected
      obtain ⟨base,raw,eq⟩ := Option.map_eq_some_iff.mp selected
      have prepares : ClosedRegistry.prepared cfg.pin cfg.img selectionMethod = some := by
        funext frame
        rfl
      cases branch : ClosedStack.select cfg.pin cfg.img cfg.fuel selectionMethod args s with
      | none => simp [branch] at raw
      | some g =>
        simp only [branch,Option.bind_some] at raw
        obtain ⟨_,_,_,h,ready,published⟩ := ClosedRegistry.Sync.prepare_spec raw
        rw [prepares] at ready
        cases Option.some.inj ready
        subst base
        cases eq
        have shape := ClosedRegistry.Sync.observeFrame_shape c.journalOwner selectionMethod args s g
        rw [shape.1,shape.2.2.1,shape.2.1]
        obtain ⟨b,code,got,lower,_,made,_,_,_⟩ := ClosedStack.select_spec branch
        obtain ⟨line,compiled⟩ := default_body pin got
        have ordinary : ValueMemory.parserCharSwitchAllowed b.capture = false := by
          simp only [ValueMemory.parserCharSwitchAllowed,line]
          rfl
        simp only [ClosedStack.selectedCode,ordinary,Bool.false_eq_true,ite_false,Pure.pure] at lower
        have same : b.code = code := Option.some.inj lower
        simp [made,ClosedStack.makeFrame,←same,compiled]
  · cases selected

theorem select_default {cfg : Setup} {c : ClosedRegistry.Place} {args s f next}
    (pin : Leaves.Id.selection.capture.check cfg.pin = true) (fuel : 0 < cfg.fuel)
    (selected : cfg.machine.select c selectionMethod args s = some (f,next)) :
    defaultSelectionFrame f := by
  obtain ⟨code,pc,fuelEq⟩ := default_frame_shape pin selected
  exact ⟨code,pc,by rwa [fuelEq]⟩

theorem checked_override_selected {cfg : Setup} {r : SelectionReceiver}
    {c args s f next} (pin : Leaves.Id.selection.capture.check cfg.pin = true)
    (accessor : Cell.selectionCapture.check cfg.img = true) (fuel : 0 < cfg.fuel)
    (old : cfg.machine.select c selectionMethod args s = some (f,next)) :
    (withAccessor cfg.machine cfg.img).select (.core r c) selectionMethod args s =
      some (r.replaceFrame f,.accessor r) :=
  select_accessor cfg.machine r old accessor (select_default pin fuel old)

private theorem selection_is_internal (c : ClosedRegistry.Place) :
    c.policy.wrapper selectionMethod = false ∧ c.policy.outside selectionMethod = false := by
  cases c with
  | entry p => cases p <;> exact ⟨rfl,rfl⟩
  | budget i =>
    change (ClosedRegistry.Budget.policy i).wrapper selectionMethod = false ∧
      (ClosedRegistry.Budget.policy i).outside selectionMethod = false
    unfold ClosedRegistry.Budget.policy
    split <;> exact ⟨rfl,rfl⟩
  | _ => exact ⟨rfl,rfl⟩

/-- A successful selection-method packet in the actual run uses the
override. The checked block's terminator and its evaluated call packet
provide the call site, and the caller's admitted owner is its receiver. -/
theorem executed_accessor {cfg : Setup} {r : SelectionReceiver}
    {d : Nat} {j : Job (SelectionContext ClosedRegistry.Place)} {c : ClosedRegistry.Place} {record : ValueMemory.CallRecord}
    (pin : Leaves.Id.selection.capture.check cfg.pin = true)
    (accessorCheck : Cell.selectionCapture.check cfg.img = true)
    (bound : j.ctx = .core r c)
    (reached : record ∈ (withAccessor cfg.machine cfg.img).records (d+1) j)
    (method : record.name = selectionMethod) :
    record.AtSite j.code ∧
      ∃ f next, cfg.machine.select c selectionMethod record.args record.caller = some (f,next) ∧
        (withAccessor cfg.machine cfg.img).select j.ctx selectionMethod record.args record.caller =
          some (r.replaceFrame f,.accessor r) := by
  let q := withAccessor cfg.machine cfg.img
  obtain ⟨site,ran⟩ := recorded_site q reached
  refine ⟨site,?_⟩
  unfold ValueMemory.CallRecord.Exact at ran
  rw [bound,method] at ran
  have internal := selection_is_internal c
  rw [ClosedRegistry.Machine.eval] at ran
  change (if c.policy.wrapper selectionMethod then
      (q.wrap (.core r c) selectionMethod record.args record.caller).answer
        (fun _ => q.invoke (q.eval d) (.core r c))
    else if c.policy.outside selectionMethod then
      (q.base (.core r c)).call selectionMethod record.args record.caller
    else q.invoke (q.eval d) (.core r c) selectionMethod record.args record.caller) = _ at ran
  simp only [internal.1,internal.2,Bool.false_eq_true,ite_false] at ran
  obtain ⟨⟨patched,context⟩,selected,answered⟩ := Option.bind_eq_some_iff.mp ran
  unfold ClosedRegistry.Machine.select at selected
  split at selected
  · rename_i yes
    change c.policy.child selectionMethod = true at yes
    change ((cfg.machine.pick c selectionMethod record.args record.caller).map _) =
      some (patched,context) at selected
    obtain ⟨⟨raw,next⟩,picked,patchedEq⟩ := Option.map_eq_some_iff.mp selected
    have old : cfg.machine.select c selectionMethod record.args record.caller = some (raw,next) := by
      simp only [ClosedRegistry.Machine.select,Setup.machine,yes,ite_true]
      exact picked
    have shape := default_frame_shape pin old
    have positive : 0 < cfg.fuel := by
      by_contra missing
      have zero := Nat.eq_zero_of_not_pos missing
      have absent : ¬ defaultSelectionFrame raw := by
        intro active
        have available := active.2.2
        rw [shape.2.2,zero] at available
        exact Nat.lt_irrefl _ available
      change (if selectionMethod = selectionMethod ∧ Cell.selectionCapture.check cfg.img = true ∧
          defaultSelectionFrame raw then (r.replaceFrame raw,SelectionContext.accessor r)
        else (raw,SelectionContext.core r next)) = (patched,context) at patchedEq
      rw [ite_eq_right (fun gate => absent gate.2.2)] at patchedEq
      have frameEq : raw = patched := congrArg Prod.fst patchedEq
      have ctxEq : SelectionContext.core r next = context := congrArg Prod.snd patchedEq
      change patched.invoke (fun _ => q.eval d context) = _ at answered
      rw [←frameEq,←ctxEq,Frame.invoke,shape.2.2,zero] at answered
      cases answered
    exact ⟨raw,next,old,by simpa only [bound] using checked_override_selected pin accessorCheck positive old⟩
  · cases selected

end RegexRel.OneReader.ClosedCli
