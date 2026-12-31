import RegexRel.OneReader.NoClonesScope
import RegexRel.OneReader.NoClonesDefault
import RegexRel.OneReader.ForwardCliMachine

/-! Audit the installed runner's computed call directory. The public
selector supplies checked frames carrying the receiver of its own call.
The inner machine then inherits that receiver through its descendants. -/
namespace RegexRel.OneReader.ForwardCli
open ClosedCli ClosedRegistry
open ValueMemory (CallRecord CallbackRequest Frame callNames)
open RelationCli (runnerCode)
set_option maxRecDepth 24000
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false

private theorem root_names_free :
    (callNames runnerCode).all (fun name => !trackedCloneName name) = true := by decide +kernel

private theorem root_no_clone : cloneFreePolicy rootPolicy := by
  intro name allowed
  simp only [rootPolicy,Bool.or_false,Bool.or_eq_true] at allowed
  have named : name ∈ callNames runnerCode := by
    rcases allowed with entry|site
    · simp only [publicName,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at entry
      rcases entry with rfl|rfl|rfl <;> decide +kernel
    · exact List.contains_iff_mem.mp site
  exact (Bool.not_eq_true' _).mp (List.all_eq_true.mp root_names_free name named)

private def recontext (j : Job A) (c : B) : Job B :=
  ⟨c,j.code,j.fuel,j.pc,j.initial⟩

private theorem inner_select (a : Installation C) (c : C) (name : String) (args : List Val) (s : Store) :
    a.machine.select (.inner c) name args s =
      (a.inner.select c name args s).map (fun (f,c) => (f,.inner c)) := by
  unfold ClosedRegistry.Machine.select
  simp only [Installation.machine]
  by_cases enabled : (a.inner.policy c).child name = true
  · simp only [enabled,ite_true]
  · simp only [enabled,Bool.false_eq_true,ite_false,Option.map_none]

private theorem inner_invoke (a : Installation C) (d : Nat) (c : C) :
    a.machine.invoke (a.machine.eval d) (.inner c) = a.inner.invoke (a.inner.eval d) c := by
  funext name args s
  rw [ClosedRegistry.Machine.invoke,ClosedRegistry.Machine.invoke,inner_select]
  cases h : a.inner.select c name args s with
  | none => rfl
  | some packet =>
    obtain ⟨f,ctx⟩ := packet
    simp only [Option.map_some,Option.bind_some,a.eval_inner]

private theorem inner_records (a : Installation C) (d : Nat) (j : Job (Context C)) (c : C)
    (here : j.ctx = .inner c) : a.machine.records d j = a.inner.records d (recontext j c) := by
  simp only [ClosedRegistry.Machine.records,here,recontext,a.eval_inner]

private theorem inner_requests (a : Installation C) (d : Nat) (c : C) (record : CallRecord) :
    a.machine.requests d (.inner c) record = a.inner.requests d c record := by
  have wrapper : (a.machine.policy (.inner c)).wrapper record.name =
      (a.inner.policy c).wrapper record.name := rfl
  have protocol : a.machine.wrap (.inner c) record.name record.args record.caller =
      a.inner.wrap c record.name record.args record.caller := rfl
  simp only [ClosedRegistry.Machine.requests,wrapper,protocol,inner_invoke]

private def BoundJob (img : Array String) (j : Job (Context (SelectionContext ClosedRegistry.Place))) : Prop :=
  ∀ c, j.ctx = .inner c →
    HasSelectionFrame (recontext j c) ∧ CheckedNoncloneBody img j.code

namespace Installation

variable (a : Installation (SelectionContext ClosedRegistry.Place))

def CheckedPublicFrames (img : Array String) : Prop :=
  ∀ {mode name args caller f c}, a.publicFrame mode name args caller = some (f,c) →
    HasSelectionFrame (job f c) ∧ CheckedNoncloneBody img f.code

private theorem entered_uses_bound (cfg : Setup)
    (inner : a.inner = withAccessor cfg.machine cfg.img)
    (publicFrames : a.CheckedPublicFrames cfg.img)
    {d j child} (member : child ∈ a.machine.children d j) : BoundJob cfg.img child := by
  obtain ⟨request,_,selection⟩ := List.mem_filterMap.mp member
  obtain ⟨⟨f,next⟩,selected,rfl⟩ := Option.map_eq_some_iff.mp selection
  intro c eq
  have same : next = .inner c := eq
  subst next
  cases here : j.ctx with
  | root mode =>
    rw [here] at selected
    unfold ClosedRegistry.Machine.select at selected
    split at selected
    · change ((a.publicFrame mode request.name request.args request.before).map _) =
        some (f,Context.inner c) at selected
      obtain ⟨⟨raw,ctx⟩,picked,out⟩ := Option.map_eq_some_iff.mp selected
      have eq : (raw,Context.inner ctx) = (f,Context.inner c) := out
      cases eq
      exact publicFrames picked
    · cases selected
  | inner parent =>
    rw [here,inner_select,inner] at selected
    obtain ⟨⟨raw,ctx⟩,chosen,out⟩ := Option.map_eq_some_iff.mp selected
    have eq : (raw,Context.inner ctx) = (f,Context.inner c) := out
    cases eq
    exact ⟨actually_selected_frame cfg.machine cfg.img chosen,checked_override_entry chosen⟩

private theorem directory_uses_bound (cfg : Setup)
    (inner : a.inner = withAccessor cfg.machine cfg.img)
    (publicFrames : a.CheckedPublicFrames cfg.img)
    {depth d root entered} (rooted : BoundJob cfg.img root)
    (member : (d,entered) ∈ a.machine.directory depth root) : BoundJob cfg.img entered := by
  induction depth generalizing root with
  | zero =>
    simp only [ClosedRegistry.Machine.directory,List.mem_singleton] at member
    have same : entered = root := congrArg Prod.snd member
    rwa [same]
  | succ depth ih =>
    simp only [ClosedRegistry.Machine.directory,List.mem_cons] at member
    rcases member with head|nested
    · have same : entered = root := congrArg Prod.snd head
      rwa [same]
    · obtain ⟨child,belongs,below⟩ := List.mem_flatMap.mp nested
      exact ih (a.entered_uses_bound cfg inner publicFrames belongs) below

def CloneFreeDirectory (depth : Nat) (root : Job (Context (SelectionContext ClosedRegistry.Place))) : Prop :=
  ∀ d entered, (d,entered) ∈ a.machine.directory depth root →
    (∀ record ∈ a.machine.records d entered, ¬ TrackedCloneCall record.name) ∧
    (∀ prev, d = prev+1 →
      ∀ record ∈ a.machine.records d entered,
        ∀ request ∈ a.machine.requests prev entered.ctx record,
          trackedCloneName request.name = false)

theorem clone_free_directory (cfg : Setup)
    (inner : a.inner = withAccessor cfg.machine cfg.img)
    (publicFrames : a.CheckedPublicFrames cfg.img)
    {depth : Nat} {root : Job (Context (SelectionContext ClosedRegistry.Place))} {mode : Bool}
    (rooted : root.ctx = .root mode) : a.CloneFreeDirectory depth root := by
  intro d entered member
  have shaped := a.directory_uses_bound cfg inner publicFrames (fun _ h => by rw [rooted] at h; cases h) member
  let machine := a.machine
  have free : ∀ c, cloneFreePolicy (cfg.machine.policy c) := install_no_clone_policy
  cases here : entered.ctx with
  | root mode =>
    have policy : cloneFreePolicy (machine.policy entered.ctx) := by
      rw [here]
      exact root_no_clone
    constructor
    · intro record live
      rintro ⟨clone,_⟩
      have clean := policy _ (recorded_policy machine live)
      rw [clean] at clone
      cases clone
    · intro prev same record live request requestLive
      subst d
      exact requests_free machine policy live (by simpa only [here] using requestLive)
  | inner c =>
    have shape := (shaped c here).1
    constructor
    · intro record live
      rw [inner_records a _ _ _ here,inner] at live
      exact reached_frame_calls cfg.machine cfg.img free shape live
    · intro prev same record live request requestLive
      subst d
      rw [inner_records a _ _ _ here,inner] at live
      rw [inner_requests,inner] at requestLive
      exact reached_frame_requests cfg.machine cfg.img free shape live requestLive

theorem directory_checked_entry (cfg : Setup)
    (inner : a.inner = withAccessor cfg.machine cfg.img)
    (publicFrames : a.CheckedPublicFrames cfg.img)
    {depth d : Nat} {root entered : Job (Context (SelectionContext ClosedRegistry.Place))} {mode c}
    (rooted : root.ctx = .root mode)
    (member : (d,entered) ∈ a.machine.directory depth root)
    (body : entered.ctx = .inner c) : CheckedNoncloneBody cfg.img entered.code :=
  (a.directory_uses_bound cfg inner publicFrames (fun _ h => by rw [rooted] at h; cases h) member c body).2

/-- At a reached report-selection call, the actual site selects the checked
override on the same live receiver carried by the current core context. -/
theorem reached_accessor_site (cfg : Setup)
    (inner : a.inner = withAccessor cfg.machine cfg.img)
    {d : Nat} {entered : Job (Context (SelectionContext ClosedRegistry.Place))}
    {r : SelectionReceiver} {c : ClosedRegistry.Place} {record : CallRecord}
    (pin : Leaves.Id.selection.capture.check cfg.pin = true)
    (accessorCheck : Cell.selectionCapture.check cfg.img = true)
    (bound : entered.ctx = .inner (.core r c))
    (reached : record ∈ a.machine.records (d+1) entered) (method : record.name = selectionMethod) :
    record.AtSite entered.code ∧ ∃ f,
      a.machine.select entered.ctx selectionMethod record.args record.caller =
        some (r.replaceFrame f,.inner (.accessor r)) := by
  rw [inner_records a _ _ _ bound,inner] at reached
  obtain ⟨site,f,_,_,selected⟩ := executed_accessor pin accessorCheck rfl reached method
  refine ⟨site,f,?_⟩
  change (withAccessor cfg.machine cfg.img).select (.core r c) selectionMethod
    record.args record.caller = some (r.replaceFrame f,.accessor r) at selected
  rw [bound,inner_select,inner]
  simp only [selected,Option.map_some]

end Installation
end RegexRel.OneReader.ForwardCli
