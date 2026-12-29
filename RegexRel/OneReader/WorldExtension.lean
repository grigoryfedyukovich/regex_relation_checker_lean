import RegexRel.OneReader.MirRun

/-! A closed world can gain an additional service without changing any
previously successful execution. Failures need not be preserved: that is
the point of installing a service which was previously refused. Tags,
constants, and every successful call (including its updated store and
drop evidence) must be retained exactly. -/
namespace RegexRel.OneReader

structure WorldExt (old new : World) : Prop where
  tags : old.tagNumber = new.tagNumber
  constants : old.const = new.const
  calls : ∀ name args s v t, old.call name args s = some (v,t) →
    new.call name args s = some (v,t)

namespace WorldExt

theorem refl (w : World) : WorldExt w w := ⟨rfl,rfl,fun _ _ _ _ _ h => h⟩

theorem trans {a b c : World} (ab : WorldExt a b) (bc : WorldExt b c) : WorldExt a c :=
  ⟨ab.tags.trans bc.tags,ab.constants.trans bc.constants,
    fun name args s v t h => bc.calls name args s v t (ab.calls name args s v t h)⟩

theorem of_eq {a b : World} (eq : a = b) : WorldExt a b := eq ▸ refl a

theorem arg_eval {old new : World} (ext : WorldExt old new) (s : Store) (a : Arg) :
    a.eval old s = a.eval new s := by
  rcases old with ⟨tag,const,call⟩
  rcases new with ⟨tag',const',call'⟩
  obtain ⟨tags,constants,_⟩ := ext
  dsimp only at tags constants
  subst tag'; subst const'
  cases a <;> rfl

theorem rhs_eval {old new : World} (ext : WorldExt old new) (s : Store) (rhs : Rhs) :
    rhs.eval old s = rhs.eval new s := by
  rcases old with ⟨tag,const,call⟩
  rcases new with ⟨tag',const',call'⟩
  obtain ⟨tags,constants,_⟩ := ext
  dsimp only at tags constants
  subst tag'; subst const'
  cases rhs <;> rfl

theorem args_eval {old new : World} (ext : WorldExt old new) (s : Store) (args : List Arg) :
    args.mapM (Arg.eval old s) = args.mapM (Arg.eval new s) := by
  induction args with
  | nil => rfl
  | cons a rest ih => simp [List.mapM_cons,ext.arg_eval,ih]

theorem assigns {old new : World} (ext : WorldExt old new) (s : Store) (xs : List (Loc × Rhs)) :
    assignAll old s xs = assignAll new s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨p,rhs⟩
    simp only [assignAll,List.foldlM_cons,ext.rhs_eval]

/-- Preservation of a successful terminator, including arbitrary resolved
drop paths, branch discriminants, and mutation through service contracts. -/
theorem next {old new : World} (ext : WorldExt old new) {e : End} {s t : Store} {pc : Nat}
    (ran : e.next old s = some (pc,t)) : e.next new s = some (pc,t) := by
  cases e with
  | ret => exact ran
  | stop => exact ran
  | goto n => exact ran
  | switch arg arms other =>
    simp only [End.next] at ran ⊢
    rw [← ext.arg_eval]
    exact ran
  | check want arg n =>
    simp only [End.next] at ran ⊢
    rw [← ext.arg_eval]
    exact ran
  | call d name args n =>
    change (args.mapM (Arg.eval old s)).bind (fun vs =>
      (old.call name vs s).bind fun (v,u) =>
        (store u d v).bind fun out => some (n,out)) = some (pc,t) at ran
    obtain ⟨vs,read,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨result,called,stored⟩ := Option.bind_eq_some_iff.mp ran
    rcases result with ⟨v,u⟩
    change (args.mapM (Arg.eval new s)).bind (fun vs =>
      (new.call name vs s).bind fun (v,u) =>
        (store u d v).bind fun out => some (n,out)) = some (pc,t)
    rw [← ext.args_eval,read,Option.bind_some,ext.calls name vs s v u called,Option.bind_some]
    exact stored
  | drop d n =>
    change (dropArgs s d).bind (fun args =>
      (old.call "@drop" args s).bind (finishDrop s d n)) = some (pc,t) at ran
    obtain ⟨args,read,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨result,called,finished⟩ := Option.bind_eq_some_iff.mp ran
    rcases result with ⟨v,u⟩
    change (dropArgs s d).bind (fun args =>
      (new.call "@drop" args s).bind (finishDrop s d n)) = some (pc,t)
    rw [read,Option.bind_some,ext.calls "@drop" args s v u called,Option.bind_some]
    exact finished

theorem advance {old new : World} (ext : WorldExt old new) {c : Code} {s t : Store} {pc : Nat}
    (ran : OneReader.advance old c s = some (pc,t)) : OneReader.advance new c s = some (pc,t) := by
  obtain ⟨mid,assign,next⟩ := Option.bind_eq_some_iff.mp ran
  unfold OneReader.advance
  rw [← ext.assigns,assign,Option.bind_some]
  exact ext.next next

/-- Every previously returning execution has exactly the same store in
the expanded world, with the same fuel and every journal unchanged. -/
theorem run {old new : World} (ext : WorldExt old new) {g : List Code}
    {fuel pc : Nat} {s t : Store} (ran : OneReader.run old g fuel pc s = some t) :
    OneReader.run new g fuel pc s = some t := by
  induction fuel generalizing pc s with
  | zero => contradiction
  | succ fuel ih =>
    change (g[pc]?).bind (fun c => (assignAll old s c.body).bind fun mid =>
      if c.last = .ret then some mid else
        (c.last.next old mid).bind fun (next,u) => OneReader.run old g fuel next u) = some t at ran
    obtain ⟨c,found,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨mid,body,ran⟩ := Option.bind_eq_some_iff.mp ran
    change (g[pc]?).bind (fun c => (assignAll new s c.body).bind fun mid =>
      if c.last = .ret then some mid else
        (c.last.next new mid).bind fun (next,u) => OneReader.run new g fuel next u) = some t
    rw [found,Option.bind_some,← ext.assigns,body,Option.bind_some]
    by_cases ret : c.last = .ret
    · simpa [ret] using ran
    · simp only [ret,ite_false] at ran ⊢
      obtain ⟨result,next,tail⟩ := Option.bind_eq_some_iff.mp ran
      rcases result with ⟨nextPC,u⟩
      rw [ext.next next,Option.bind_some]
      exact ih tail

theorem returns {old new : World} (ext : WorldExt old new) {g : List Code} {pc : Nat}
    {s : Store} {P : Store → Prop} (ret : Returns old g pc s P) : Returns new g pc s P := by
  obtain ⟨fuel,t,post,ran⟩ := ret
  exact ⟨fuel,t,post,fun k => ext.run (ran k)⟩

/-- A single service replacement is an extension if the name was refused
by the previous world for all inputs and stores. -/
theorem add_refused (old : World) (name : String)
    (newCall : List Val → Store → Option (Val × Store))
    (absent : ∀ args s, old.call name args s = none) :
    WorldExt old {old with call := fun n args s =>
      if n = name then newCall args s else old.call n args s} := by
  refine ⟨rfl,rfl,?_⟩
  intro n args s v t ran
  by_cases eq : n = name
  · subst n
    rw [absent] at ran
    contradiction
  · simpa [eq] using ran

end WorldExt
end RegexRel.OneReader
