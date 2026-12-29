import RegexRel.OneReader.ClosedCallbackProtocol

/-! Direct calls and library callbacks use the same child interpreter.
At depth zero only named E3 services can produce an answer. Unknown
names and failed children cannot fall through to E3. -/
namespace RegexRel.OneReader.ClosedRegistry
open ValueMemory ClosedCallbacks
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

structure Policy where
  direct : String → Bool
  wrapper : String → Bool
  external : String → Bool

def Policy.first (p : Policy) (name : String) := p.direct name || p.wrapper name
def Policy.outside (p : Policy) (name : String) := !p.first name && p.external name
def Policy.child (p : Policy) (name : String) := p.direct name && !p.wrapper name

abbrev Selector := String → List Val → Store → Option Frame
abbrev Library := String → List Val → Store → Protocol

structure Layout where
  rank : Nat → Nat
  policy : Nat → Policy
  base : Nat → World
  pick : Nat → Selector
  library : Nat → Library

namespace Layout
variable (a : Layout)

def selected (i : Nat) (name : String) (args : List Val) (s : Store) : Option Frame :=
  if (a.policy i).child name then
    (a.pick i name args s).filter (fun f => decide (a.rank f.callee < a.rank i))
  else none

theorem selected_spec {i name args s f}
    (h : a.selected i name args s = some f) :
    (a.policy i).child name = true ∧ a.pick i name args s = some f ∧
      a.rank f.callee < a.rank i := by
  simp only [selected] at h
  split at h
  · rename_i ok
    exact ⟨ok,by simpa [Option.filter_eq_some_iff] using h⟩
  · contradiction

def permits (i : Nat) (name : String) : Bool :=
  (a.policy i).wrapper name && decide (0 < a.rank i)

def protocol (i : Nat) (name : String) (args : List Val) (s : Store) : Protocol :=
  (a.library i name args s).scope i (a.policy i).child

def invoke (i : Nat) (worlds : Nat → World) : Invoke :=
  fun n vs s => (a.selected i n vs s).bind (Frame.invoke worlds)

def step (i : Nat) (worlds : Nat → World) : World :=
  { a.base i with
    call := fun name args s =>
      if a.permits i name then
        (a.protocol i name args s).answer (fun _ => a.invoke i worlds)
      else if (a.policy i).outside name then (a.base i).call name args s
      else a.invoke i worlds name args s }

def world (i : Nat) : World :=
  (measure a.rank).wf.fix (fun j next =>
    a.step j (fun k => if h : a.rank k < a.rank j then next k h else a.base k)) i

theorem world_unfold (i : Nat) : a.world i = a.step i a.world := by
  have calls : a.invoke i (fun k => if a.rank k < a.rank i then a.world k else a.base k) =
      a.invoke i a.world := by
    funext name args s
    unfold invoke
    cases h : a.selected i name args s with
    | none => rfl
    | some f => simp [Frame.invoke,(a.selected_spec h).2.2]
  unfold world
  rw [WellFounded.fix_eq]
  change a.step i (fun k => if a.rank k < a.rank i then a.world k else a.base k) = a.step i a.world
  unfold step
  rw [calls]

theorem child_call {i name} (direct : (a.policy i).child name = true)
    (args : List Val) (s : Store) :
    (a.world i).call name args s = a.invoke i a.world name args s := by
  rw [a.world_unfold i]
  simp only [Policy.child,Bool.and_eq_true,Bool.not_eq_true'] at direct
  simp [step,permits,Policy.outside,Policy.first,direct.1,direct.2]

theorem outside_call {i name} (ext : (a.policy i).outside name = true)
    (args : List Val) (s : Store) :
    (a.world i).call name args s = (a.base i).call name args s := by
  have off : (a.policy i).wrapper name = false := by
    simp [Policy.outside,Policy.first] at ext
    exact ext.1.2
  rw [a.world_unfold i]
  simp [step,permits,off,ext]

theorem interprets : Interprets a.world a.permits a.protocol := by
  intro i name args s permitted
  have callEq : (a.world i).call name args s =
      (a.protocol i name args s).answer (fun _ => a.invoke i a.world) := by
    rw [a.world_unfold i]
    simp only [step,permitted,↓reduceIte]
  rw [callEq]
  unfold Protocol.answer
  have eq : (a.protocol i name args s).run (fun _ => a.invoke i a.world) =
      (a.protocol i name args s).run (fun j => (a.world j).call) := by
    cases h : (a.protocol i name args s).run (fun _ => a.invoke i a.world) with
    | some val =>
      obtain ⟨out,t,qs⟩ := val
      symm
      refine Protocol.run_replay h ?_
      intro q inside
      obtain ⟨ctx,direct⟩ := Protocol.scope_requests h q inside
      rw [ctx]; exact a.child_call direct _ _
    | none =>
      cases h' : (a.protocol i name args s).run (fun j => (a.world j).call) with
      | none => rfl
      | some val =>
        obtain ⟨out,t,qs⟩ := val
        have ran := Protocol.run_replay (after := fun _ => a.invoke i a.world) h' (by
          intro q inside
          obtain ⟨ctx,direct⟩ := Protocol.scope_requests h' q inside
          rw [ctx]; exact (a.child_call direct _ _).symm)
        rw [h] at ran
        contradiction
  rw [eq]

variable {State Ref : Type}

def registry (m : Memory State Ref) : CallRegistry State where
  world := a.world
  firstParty i := (a.policy i).first
  externalAllowed i := (a.policy i).outside
  select := a.selected
  e3 i x name args v y := (a.base i).call name args (m.view x) = some (v,m.view y)

def wrappers (m : Memory State Ref) := protocolRegistry m a.permits a.protocol

theorem registry_fit (m : Memory State Ref) : RegistryFit m (a.registry m) where
  frame_call i n args s f h := by
    have spec := a.selected_spec h
    refine ⟨?_,?_⟩
    · have d := (Bool.and_eq_true_iff.mp spec.1).1
      simp [registry,Policy.first,d]
    · change (a.world i).call n args s = f.invoke a.world
      change a.selected i n args s = some f at h
      rw [a.child_call spec.1,invoke,h]; rfl
  external_call i n args x v y _ ext h := (a.outside_call ext _ _).trans h

theorem callback_fit (m : Memory State Ref) : CallbackFit m (a.registry m) (a.wrappers m) := by
  apply protocolRegistry_fit _ _ a.interprets
  · intro i n ok
    have w := (Bool.and_eq_true_iff.mp ok).1
    simp [registry,Policy.outside,Policy.first,w]
  · intro i n args s ok
    have w := (Bool.and_eq_true_iff.mp ok).1
    simp [registry,selected,Policy.child,w]

theorem complete : CompleteWithCallbacks (a.registry plain) (a.wrappers plain) a.rank where
  positive i n h := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  answered i name args s out t h := by
    change (a.world i).call name args s = some (out,t) at h
    by_cases permitted : a.permits i name = true
    · refine .inr (.inr ⟨permitted,?_⟩)
      apply protocolRegistry_answered (r := a.registry plain) a.interprets permitted h
      intro q inside answer
      cases exec : (a.protocol i name args s).run (fun j => (a.world j).call) with
      | none => simp [registry,exec] at inside
      | some val =>
        obtain ⟨v,u,qs⟩ := val
        have mem : q ∈ qs := by simpa [registry,exec] using inside
        obtain ⟨ctx,direct⟩ := Protocol.scope_requests exec q mem
        change (a.world q.context).call q.name q.args q.before = some (q.result,q.after) at answer
        rw [ctx,a.child_call direct,invoke] at answer
        obtain ⟨f,hs,ran⟩ := Option.bind_eq_some_iff.mp answer
        have d := (Bool.and_eq_true_iff.mp direct).1
        rw [ctx]
        exact ⟨by simp [registry,Policy.first,d], f,hs,(a.selected_spec hs).2.2,ran⟩
    · rw [a.world_unfold i] at h
      simp only [step,ite_eq_right permitted] at h
      split at h
      · rename_i ext
        have off : (a.policy i).first name = false := by simpa using (Bool.and_eq_true_iff.mp ext).1
        exact .inl ⟨off,ext,h⟩
      · obtain ⟨f,hs,ran⟩ := Option.bind_eq_some_iff.mp h
        exact .inr (.inl ⟨Bool.eq_false_iff.mpr permitted,f,hs,(a.selected_spec hs).2.2,ran⟩)

theorem plain_trace (i fuel pc : Nat) (code : List Code) (s t : Store) :
    run (a.world i) code fuel pc s = some t ↔
      RunTrace plain plainBox (a.world i)
        (BoundCallsWithCallbacks plain plainBox (a.registry plain) (a.wrappers plain) (a.rank i) i)
        code fuel pc s t :=
  run_iff_trace_with_callbacks a.complete (a.registry_fit _) (a.callback_fit _) i fuel pc code s t

theorem project {m : Memory State Ref} {box : BoxAccess m} (mem : E4V m)
    {i depth code fuel pc x y}
    (trace : RunTrace m box (a.world i)
      (BoundCallsWithCallbacks m box (a.registry m) (a.wrappers m) depth i) code fuel pc x y) :
    run (a.world i) code fuel pc (m.view x) = some (m.view y) :=
  RunTrace.project_with_callbacks mem (a.registry_fit m) (a.callback_fit m) trace

end Layout
end RegexRel.OneReader.ClosedRegistry
