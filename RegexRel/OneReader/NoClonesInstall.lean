import RegexRel.OneReader.NoClonesAccessor
import RegexRel.OneReader.ClosedDirectoryExact

/-! The Forward CLI binds its admitted owner to the public analysis
invocation. Every descendant inherits that owner. The report's
orientation accessor selects the checked override on this route. -/
namespace RegexRel.OneReader.ClosedCli
open ClosedCallbacks (Protocol Invoke)
open ClosedRegistry (Job Policy job)
open ValueMemory (CallRecord Frame runCalls)
set_option maxRecDepth 22000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

def defaultSelectionCode : List Code :=
  [⟨[(⟨0,[]⟩,.make "None" [])],.ret⟩]

def defaultSelectionFrame (f : Frame) : Prop :=
  f.code = defaultSelectionCode ∧ f.pc = 0 ∧ 0 < f.fuel

instance (f : Frame) : Decidable (defaultSelectionFrame f) :=
  inferInstanceAs (Decidable (f.code = defaultSelectionCode ∧ f.pc = 0 ∧ 0 < f.fuel))

theorem defaultSelection_invoked (worlds : Nat → World) {f : Frame}
    (known : defaultSelectionFrame f) :
    f.invoke worlds = f.finish (f.initial.set 0 (.node "None" [])) := by
  obtain ⟨code,pc,positive⟩ := known
  unfold Frame.invoke
  rw [code,pc]
  cases h : f.fuel with
  | zero => simp [h] at positive
  | succ n => rfl

inductive SelectionContext (C : Type) where
  | core (owner : SelectionReceiver) (c : C)
  | accessor (owner : SelectionReceiver)

variable {C : Type}

def SelectionReceiver.replaceFrame (r : SelectionReceiver) (f : Frame) : Frame :=
  r.frame (fun out => f.finish (f.initial.set 0 (out 0)))

def withAccessor (p : ClosedRegistry.Machine C) (img : Array String) : ClosedRegistry.Machine (SelectionContext C) where
  base
    | .core _ c => p.base c
    | .accessor _ => Cell.world
  policy
    | .core _ c => p.policy c
    | .accessor _ => accessorPolicy
  pick
    | .core owner c => fun name args s =>
      (p.pick c name args s).map fun (f,next) =>
        if name = selectionMethod ∧ Cell.selectionCapture.check img = true ∧ defaultSelectionFrame f then
          (owner.replaceFrame f,.accessor owner)
        else (f,.core owner next)
    | .accessor _ => fun _ _ _ => none
  library
    | .core _ c => p.library c
    | .accessor _ => accessorProtocol 0

theorem eval_accessor (p : ClosedRegistry.Machine C) (img : Array String) (r : SelectionReceiver) (d : Nat) :
    let q := withAccessor p img
    q.eval (d+1) (.accessor r) =
      accessorWorld (fun _ => q.invoke (q.eval d) (.accessor r)) := by
  let q := withAccessor p img
  let invoke := q.invoke (q.eval d) (.accessor r)
  change {Cell.world with call := fun n args s =>
      if accessorPolicy.wrapper n then
        ((accessorProtocol 0 n args s).scope 0 accessorPolicy.child).answer (fun _ => invoke)
      else if accessorPolicy.outside n then Cell.service n args s else invoke n args s} =
      accessorWorld (fun _ => invoke)
  unfold accessorWorld
  apply congrArg (fun call : Invoke => (⟨Cell.world.tagNumber,Cell.world.const,call⟩ : World))
  funext n args s
  have absent : invoke n args s = none := by
    change ((if accessorPolicy.child n then none else none) :
      Option (Frame × SelectionContext C)).bind _ = _
    split <;> rfl
  rw [absent]

theorem select_accessor (p : ClosedRegistry.Machine C) {img : Array String} (r : SelectionReceiver)
    {c args s f next}
    (selected : p.select c selectionMethod args s = some (f,next))
    (gate : Cell.selectionCapture.check img = true) (body : defaultSelectionFrame f) :
    (withAccessor p img).select (.core r c) selectionMethod args s =
      some (r.replaceFrame f,.accessor r) := by
  unfold ClosedRegistry.Machine.select at selected
  split at selected
  · rename_i permitted
    change (if (p.policy c).child selectionMethod then
      (p.pick c selectionMethod args s).map _ else none) = _
    rw [ite_eq_left permitted,selected,Option.map_some]
    have active : selectionMethod = selectionMethod ∧ Cell.selectionCapture.check img = true ∧
        defaultSelectionFrame f := ⟨rfl,gate,body⟩
    change some (if selectionMethod = selectionMethod ∧ Cell.selectionCapture.check img = true ∧
      defaultSelectionFrame f then (r.replaceFrame f,SelectionContext.accessor r)
      else (f,SelectionContext.core r next)) = _
    rw [ite_eq_left active]
  · cases selected

private theorem selection_return {p : ClosedRegistry.Machine C} {img : Array String} {r : SelectionReceiver}
    {d : Nat} {f : Frame} :
    (r.replaceFrame f).invoke (fun _ => (withAccessor p img).eval (d+1) (.accessor r)) =
      f.finish (f.initial.set 0 (.node "None" [])) := by
  let q := withAccessor p img
  let invocation := fun _ : Nat => q.invoke (q.eval d) (.accessor r)
  have obs := accessorWorld_return r invocation
  rw [← eval_accessor p img r d] at obs
  change (run (q.eval (d+1) (.accessor r)) accessorCode 5 0 r.initial).map
      Cell.observeAccessor = _ at obs
  obtain ⟨out,ran,returned⟩ := Option.map_eq_some_iff.mp obs
  have value : out 0 = .node "None" [] := congrArg Prod.fst returned
  change (run (q.eval (d+1) (.accessor r)) accessorCode 5 0 r.initial).bind
    (fun out => f.finish (f.initial.set 0 (out 0))) = _
  rw [ran,Option.bind_some,value]

private theorem invoke_ext (p : ClosedRegistry.Machine C) (img : Array String) (r : SelectionReceiver) (d : Nat)
    (ext : ∀ c, WorldExt (p.eval d c) ((withAccessor p img).eval (d+1) (.core r c)))
    (c : C) (name : String) (args : List Val) (s : Store) {v t}
    (ran : p.invoke (p.eval d) c name args s = some (v,t)) :
    (withAccessor p img).invoke ((withAccessor p img).eval (d+1)) (.core r c) name args s =
      some (v,t) := by
  obtain ⟨⟨f,next⟩,selected,answer⟩ := Option.bind_eq_some_iff.mp ran
  have chosen := selected
  unfold ClosedRegistry.Machine.select at chosen
  split at chosen
  · rename_i permitted
    have newSelect :
        (withAccessor p img).select (.core r c) name args s =
          some (if name = selectionMethod ∧ Cell.selectionCapture.check img = true ∧
              defaultSelectionFrame f then (r.replaceFrame f,.accessor r)
            else (f,.core r next)) := by
      simp only [ClosedRegistry.Machine.select,withAccessor,permitted,ite_true,chosen,Option.map_some]
    rw [ClosedRegistry.Machine.invoke,newSelect,Option.bind_some]
    by_cases active : name = selectionMethod ∧ Cell.selectionCapture.check img = true ∧
        defaultSelectionFrame f
    · rw [ite_eq_left active]
      change (r.replaceFrame f).invoke (fun _ => (withAccessor p img).eval (d+1) (.accessor r)) = _
      rw [selection_return]
      change f.invoke (fun _ => p.eval d next) = _ at answer
      rwa [defaultSelection_invoked _ active.2.2] at answer
    · rw [ite_eq_right active]
      obtain ⟨out,body,returned⟩ := Option.bind_eq_some_iff.mp answer
      exact Option.bind_eq_some_iff.mpr ⟨out,(ext next).run body,returned⟩
  · contradiction

/-- The selected override preserves every previously successful call and
its complete caller store. One extra rank pays for its library protocol. -/
theorem withAccessor_ext (p : ClosedRegistry.Machine C) (img : Array String) (r : SelectionReceiver)
    (d : Nat) (c : C) : WorldExt (p.eval d c) ((withAccessor p img).eval (d+1) (.core r c)) := by
  induction d generalizing c with
  | zero =>
    refine ⟨rfl,rfl,?_⟩
    intro n args s v t ran
    change (if (p.policy c).outside n then (p.base c).call n args s else none) =
      some (v,t) at ran
    split at ran
    · rename_i ext
      have outside := Bool.and_eq_true_iff.mp ext
      have neither : (p.policy c).first n = false := (Bool.not_eq_true' _).mp outside.1
      have unwrapped := (Bool.or_eq_false_iff.mp neither).2
      simp only [ClosedRegistry.Machine.eval,withAccessor,unwrapped,Bool.false_eq_true,ite_false,ext,ite_true]
      exact ran
    · contradiction
  | succ d ih =>
    refine ⟨rfl,rfl,?_⟩
    intro n args s v t ran
    let q := withAccessor p img
    change (if (p.policy c).wrapper n then (p.wrap c n args s).answer (fun _ => p.invoke (p.eval d) c)
      else if (p.policy c).outside n then (p.base c).call n args s
      else p.invoke (p.eval d) c n args s) = some (v,t) at ran
    change (if (p.policy c).wrapper n then (p.wrap c n args s).answer
          (fun _ => q.invoke (q.eval (d+1)) (.core r c))
      else if (p.policy c).outside n then (p.base c).call n args s
      else q.invoke (q.eval (d+1)) (.core r c) n args s) = some (v,t)
    by_cases wrapped : (p.policy c).wrapper n = true
    · rw [ite_eq_left wrapped] at ran ⊢
      change ((p.wrap c n args s).run (fun _ => p.invoke (p.eval d) c)).map
        (fun z => (z.1,z.2.1)) = some (v,t) at ran
      change ((p.wrap c n args s).run
        (fun _ => q.invoke (q.eval (d+1)) (.core r c))).map
        (fun z => (z.1,z.2.1)) = some (v,t)
      obtain ⟨⟨out,after,requests⟩,was,returned⟩ := Option.map_eq_some_iff.mp ran
      have packet := (p.wrap c n args s).run_receipt (fun _ => p.invoke (p.eval d) c) was
      refine Option.map_eq_some_iff.mpr ⟨(out,after,requests),?_,returned⟩
      apply Protocol.run_replay was
      intro request mem
      have called := packet.2 request mem
      rw [called]
      exact invoke_ext p img r d ih c _ _ _ called
    · rw [ite_eq_right wrapped] at ran ⊢
      by_cases outside : (p.policy c).outside n = true
      · rw [ite_eq_left outside] at ran ⊢
        exact ran
      · rw [ite_eq_right outside] at ran ⊢
        exact invoke_ext p img r d ih c n args s ran

end RegexRel.OneReader.ClosedCli
