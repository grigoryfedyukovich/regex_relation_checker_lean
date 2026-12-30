import RegexRel.OneReader.MirRun

/-! Composition lemmas for checked CLI execution. A prefix certifies actual
interpreter transitions, and the whole body continues in their final store. -/

namespace RegexRel.OneReader.ClosedCli

set_option linter.unusedSimpArgs false

theorem run_step {w code p q fuel s t c}
    (at_ : code[p]? = some c) (moved : advance w c s = some (q,t)) :
    run w code (fuel+1) p s = run w code fuel q t := by
  obtain ⟨mid,assigned,next⟩ := Option.bind_eq_some_iff.mp moved
  have live : c.last ≠ .ret := by
    intro ret
    simp [ret,End.next] at next
  simp [run,at_,live,assigned,next]

theorem run_more {w code fuel p s t}
    (ran : run w code fuel p s = some t) (extra : Nat) :
    run w code (fuel+extra) p s = some t := by
  induction fuel generalizing p s with
  | zero => contradiction
  | succ fuel ih =>
    rw [show fuel + 1 + extra = fuel + extra + 1 by omega]
    simp only [run,Bind.bind] at ran ⊢
    obtain ⟨c,found,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨mid,assigned,ran⟩ := Option.bind_eq_some_iff.mp ran
    rw [found,Option.bind_some,assigned,Option.bind_some]
    split at ran
    · rename_i ret
      simp only [ret,ite_true]
      exact ran
    · rename_i ret
      simp only [ret,ite_false] at ran ⊢
      obtain ⟨⟨q,u⟩,next,rest⟩ := Option.bind_eq_some_iff.mp ran
      rw [next,Option.bind_some]
      exact ih rest

inductive Prefix (w : World) (code : List Code) : Nat → Nat → Store → Nat → Store → Prop
  | here (p s) : Prefix w code 0 p s p s
  | step {cost p s q u stop t c}
      (found : code[p]? = some c) (moved : advance w c s = some (q,u))
      (rest : Prefix w code cost q u stop t) :
      Prefix w code (cost+1) p s stop t

theorem Prefix.splice {w code cost p s q t}
    (pref : Prefix w code cost p s q t) (fuel : Nat) :
    run w code (fuel+cost) p s = run w code fuel q t := by
  induction pref with
  | here => rfl
  | step found moved _ ih =>
    rw [Nat.add_succ,run_step found moved,ih]

theorem Prefix.spliceWithin {w code cost p s q u t remaining total}
    (pref : Prefix w code cost p s q u)
    (tail : run w code remaining q u = some t) (enough : cost+remaining ≤ total) :
    run w code total p s = some t := by
  have h := (pref.splice remaining).trans tail
  have raised := run_more h (total - (remaining+cost))
  rwa [show remaining+cost+(total-(remaining+cost)) = total by omega] at raised

theorem Prefix.join {w code a p s q t b r u}
    (pref : Prefix w code a p s q t) (tail : Prefix w code b q t r u) :
    Prefix w code (b+a) p s r u := by
  induction pref with
  | here => exact tail
  | step found moved _ ih => exact .step found moved (ih tail)

/-- Positive extension at constants, discriminants and calls suffices for
a successful expression. The bound CLI world can install new, disjoint
services without modifying the startup services. -/
structure Extension (old new : World) : Prop where
  tags : old.tagNumber = new.tagNumber
  constants : ∀ n v, old.const n = some v → new.const n = some v
  calls : ∀ n args s ans, old.call n args s = some ans → new.call n args s = some ans

namespace Extension

theorem layoutAlignment {old new : World} (e : Extension old new) {ty n}
    (ran : OneReader.layoutAlignment old ty = some n) :
    OneReader.layoutAlignment new ty = some n := by
  unfold OneReader.layoutAlignment at ran ⊢
  obtain ⟨v,read,ran⟩ := Option.bind_eq_some_iff.mp ran
  rw [e.constants _ _ read]
  exact ran

theorem layoutSize {old new : World} (e : Extension old new) {ty n}
    (ran : OneReader.layoutSize old ty = some n) :
    OneReader.layoutSize new ty = some n := by
  unfold OneReader.layoutSize at ran ⊢
  obtain ⟨v,read,ran⟩ := Option.bind_eq_some_iff.mp ran
  rw [e.constants _ _ read]
  exact ran

theorem arg {old new : World} (e : Extension old new) {s a v}
    (ran : Arg.eval old s a = some v) : Arg.eval new s a = some v := by
  cases a with
  | named n => exact e.constants n v ran
  | alignment ty =>
    obtain ⟨align,read,found⟩ := Option.map_eq_some_iff.mp ran
    simp [Arg.eval,e.layoutAlignment read,found]
  | size ty =>
    obtain ⟨size,read,found⟩ := Option.map_eq_some_iff.mp ran
    simp [Arg.eval,e.layoutSize read,found]
  | _ => exact ran

theorem args {old new : World} (e : Extension old new) {s : Store} {as : List Arg} {vs : List Val}
    (ran : as.mapM (Arg.eval old s) = some vs) :
    as.mapM (Arg.eval new s) = some vs := by
  induction as generalizing vs with
  | nil => exact ran
  | cons a as ih =>
    simp only [List.mapM_cons,Bind.bind] at ran ⊢
    obtain ⟨v,read,rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨tail,readTail,done⟩ := Option.bind_eq_some_iff.mp rest
    rw [e.arg read,Option.bind_some,ih readTail,Option.bind_some]
    exact done

theorem cast {old new : World} (e : Extension old new) {s kind v t}
    (ran : Cast.eval old s kind v = some t) : Cast.eval new s kind v = some t := by
  cases kind with
  | boxDeref ty =>
    cases v with
    | boxPointer sourceTy addr root path =>
      simp only [Cast.eval] at ran ⊢
      split at ran
      · rename_i valid
        simp only [valid,ite_true,Bind.bind]
        obtain ⟨n,align,last⟩ := Option.bind_eq_some_iff.mp ran
        rw [e.layoutAlignment align,Option.bind_some]
        exact last
      · rename_i bad
        simp only [bad,ite_false]
        exact ran
    | _ => exact ran
  | _ => cases v <;> exact ran

theorem rhs {old new : World} (e : Extension old new) {s r v}
    (ran : Rhs.eval old s r = some v) : Rhs.eval new s r = some v := by
  cases r with
  | use a => exact e.arg ran
  | ref => exact ran
  | disc p =>
    simp only [Rhs.eval,← e.tags]
    exact ran
  | cast kind a =>
    obtain ⟨x,read,out⟩ := Option.bind_eq_some_iff.mp ran
    simp only [Rhs.eval,e.arg read,Option.bind_some]
    exact e.cast out
  | wordOp name width a b =>
    simp only [Rhs.eval,Bind.bind] at ran ⊢
    obtain ⟨x,read,ran⟩ := Option.bind_eq_some_iff.mp ran
    simp only [e.arg read,Option.bind_some]
    cases x with
    | nat left =>
      obtain ⟨y,read,ran⟩ := Option.bind_eq_some_iff.mp ran
      simp only [e.arg read,Option.bind_some]
      exact ran
    | _ => exact ran
  | op name xs =>
    cases xs with
    | nil => exact ran
    | cons a xs =>
      cases xs with
      | nil =>
        obtain ⟨x,read,out⟩ := Option.bind_eq_some_iff.mp ran
        simp only [Rhs.eval,e.arg read,Option.bind_some]
        exact out
      | cons b xs =>
        cases xs with
        | nil =>
          obtain ⟨x,readA,rest⟩ := Option.bind_eq_some_iff.mp ran
          obtain ⟨y,readB,out⟩ := Option.bind_eq_some_iff.mp rest
          simp only [Rhs.eval,Bind.bind,e.arg readA,e.arg readB,Option.bind_some]
          exact out
        | cons => exact ran
  | make tag xs =>
    obtain ⟨ys,read,done⟩ := Option.bind_eq_some_iff.mp ran
    simp only [Rhs.eval,Bind.bind,e.args read,Option.bind_some]
    exact done

theorem assigns {old new : World} (e : Extension old new) {s body t}
    (ran : assignAll old s body = some t) : assignAll new s body = some t := by
  induction body generalizing s with
  | nil => exact ran
  | cons a body ih =>
    rcases a with ⟨p,r⟩
    simp only [assignAll,List.foldlM_cons,Bind.bind] at ran ⊢
    obtain ⟨mid,first,rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨v,eval,write⟩ := Option.bind_eq_some_iff.mp first
    rw [e.rhs eval,Option.bind_some,write,Option.bind_some]
    exact ih rest

theorem next {old new : World} (e : Extension old new) {s last q t}
    (ran : End.next old s last = some (q,t)) : End.next new s last = some (q,t) := by
  cases last with
  | goto | ret | stop => exact ran
  | switch a arms other =>
    simp only [End.next,Bind.bind] at ran ⊢
    obtain ⟨n,read,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨v,eval,truthValue⟩ := Option.bind_eq_some_iff.mp read
    rw [e.arg eval,Option.bind_some,truthValue,Option.bind_some]
    exact ran
  | check want a n =>
    simp only [End.next,Bind.bind] at ran ⊢
    obtain ⟨n,read,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨v,eval,truthValue⟩ := Option.bind_eq_some_iff.mp read
    rw [e.arg eval,Option.bind_some,truthValue,Option.bind_some]
    exact ran
  | call d name args n =>
    simp only [End.next,Bind.bind] at ran ⊢
    obtain ⟨vs,eval,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨v,u⟩,called,out⟩ := Option.bind_eq_some_iff.mp ran
    rw [e.args eval,Option.bind_some,e.calls _ _ _ _ called,Option.bind_some]
    exact out
  | drop d n =>
    simp only [End.next,Bind.bind] at ran ⊢
    obtain ⟨vs,eval,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨ans,called,out⟩ := Option.bind_eq_some_iff.mp ran
    rw [eval,Option.bind_some,e.calls _ _ _ _ called,Option.bind_some]
    exact out

theorem step {old new : World} (e : Extension old new) {c s q t}
    (ran : advance old c s = some (q,t)) : advance new c s = some (q,t) := by
  obtain ⟨mid,assigned,next⟩ := Option.bind_eq_some_iff.mp ran
  unfold advance
  rw [e.assigns assigned,Option.bind_some]
  exact e.next next

end Extension

theorem Prefix.extend {old new : World} {code cost p s q t} (e : Extension old new)
    (pref : Prefix old code cost p s q t) : Prefix new code cost p s q t := by
  induction pref with
  | here => exact .here _ _
  | step found moved _ ih => exact .step found (e.step moved) ih

end RegexRel.OneReader.ClosedCli
