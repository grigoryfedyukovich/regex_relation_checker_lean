import RegexRel.OneReader.ClosedCliRun

/-! Local world agreement at a block. Discriminants are checked where the
block actually reads them. Callee agreement includes the returned store. -/

namespace RegexRel.OneReader.ClosedCli

def endArgs : End → List Arg
  | .call _ _ args _ => args
  | .switch a _ _ | .check _ a _ => [a]
  | _ => []

def endCalls : End → List String
  | .call _ name _ _ => [name]
  | .drop _ _ => ["@drop"]
  | _ => []

def targets : End → List Nat
  | .call _ _ _ q | .drop _ q | .goto q | .check _ _ q => [q]
  | .switch _ arms other => arms.map Prod.snd ++ other.toList
  | .ret | .stop => []

theorem args_agree {w z : World} {args : List Arg}
    (agree : ∀ a ∈ args, ∀ s, a.eval w s = a.eval z s) (s : Store) :
    args.mapM (Arg.eval w s) = args.mapM (Arg.eval z s) := by
  induction args with
  | nil => rfl
  | cons a args ih =>
    simp only [List.mapM_cons,agree a List.mem_cons_self]
    rw [ih (fun a h => agree a (List.mem_cons_of_mem _ h))]

/-- The operand's needed named constants. Layout operands are excluded
from this simple check; the captured CLI body does not inspect layout
constants at its own call or assignment sites. -/
def plainArg (constants : List String) : Arg → Bool
  | .named n => constants.contains n
  | .alignment _ | .size _ => false
  | _ => true

def plainRhs (constants : List String) : Rhs → Bool
  | .use a => plainArg constants a
  | .ref _ => true
  | .disc _ | .cast (.boxDeref _) _ => false
  | .cast _ a => plainArg constants a
  | .wordOp _ _ a b => plainArg constants a && plainArg constants b
  | .op _ args | .make _ args => args.all (plainArg constants)

theorem plainArg_agree {w z : World} {constants ans}
    (const : ∀ n ∈ constants, w.const n = z.const n)
    (ok : plainArg constants ans = true) (s : Store) :
    ans.eval w s = ans.eval z s := by
  cases ans with
  | named n => exact const n (List.contains_iff_mem.mp ok)
  | alignment ty | size ty => contradiction
  | _ => rfl

theorem plainRhs_agree {w z : World} {constants rhs}
    (const : ∀ n ∈ constants, w.const n = z.const n)
    (ok : plainRhs constants rhs = true) (s : Store) :
    rhs.eval w s = rhs.eval z s := by
  cases rhs with
  | use a => exact plainArg_agree const ok s
  | ref => rfl
  | disc => contradiction
  | cast kind a =>
    cases kind with
    | boxDeref => contradiction
    | _ =>
      have h := plainArg_agree const ok s
      change (Arg.eval w s a).bind _ = (Arg.eval z s a).bind _
      rw [h]
      congr 1 <;> funext value <;> cases value <;> rfl
  | wordOp name width a b =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    simp only [Rhs.eval,plainArg_agree const left s,plainArg_agree const right s]
  | op name args =>
    have each := (List.all_eq_true.mp ok : ∀ a ∈ args, plainArg constants a = true)
    match args with
    | [] => rfl
    | [a] => simp only [Rhs.eval,plainArg_agree const (each a (by simp)) s]
    | [a,b] =>
      simp only [Rhs.eval,plainArg_agree const (each a (by simp)) s,
        plainArg_agree const (each b (by simp)) s]
    | _ :: _ :: _ :: _ => rfl
  | make tag args =>
    have eval := args_agree (w:=w) (z:=z) (args:=args)
      (fun a h => plainArg_agree const (List.all_eq_true.mp ok a h)) s
    simp only [Rhs.eval,eval]

theorem plainBody_agree {w z : World} {constants} {body : List (Loc × Rhs)}
    (const : ∀ n ∈ constants, w.const n = z.const n)
    (ok : body.all (plainRhs constants ∘ Prod.snd) = true) (s : Store) :
    assignAll w s body = assignAll z s body := by
  induction body generalizing s with
  | nil => rfl
  | cons b body ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    simp only [assignAll,List.foldlM_cons,plainRhs_agree const first]
    have eq : ∀ t, assignAll w t body = assignAll z t body := ih rest
    change (_ : Option Store).bind (fun t => assignAll w t body) = _
    rw [show (fun t => assignAll w t body) = (fun t => assignAll z t body) from funext eq]
    rfl

theorem next_transfer {w z : World} {last : End}
    (args : ∀ a ∈ endArgs last, ∀ s, a.eval w s = a.eval z s)
    (calls : ∀ n ∈ endCalls last, ∀ vs s ans,
      w.call n vs s = some ans → z.call n vs s = some ans)
    {s q t} (moved : last.next w s = some (q,t)) :
    last.next z s = some (q,t) := by
  cases last with
  | ret | stop | goto => exact moved
  | switch a arms other =>
    simp only [End.next, ← args a (by simp [endArgs])]
    exact moved
  | check want a next =>
    simp only [End.next, ← args a (by simp [endArgs])]
    exact moved
  | call d name as n =>
    have reads : as.mapM (Arg.eval w s) = as.mapM (Arg.eval z s) :=
      args_agree (w:=w) (z:=z) args s
    simp only [End.next,Bind.bind] at moved ⊢
    rw [← reads]
    obtain ⟨vs,read,moved⟩ := Option.bind_eq_some_iff.mp moved
    obtain ⟨⟨v,u⟩,called,out⟩ := Option.bind_eq_some_iff.mp moved
    rw [read,Option.bind_some,calls _ (by simp [endCalls]) _ _ _ called,Option.bind_some]
    exact out
  | drop d n =>
    simp only [End.next,Bind.bind] at moved ⊢
    obtain ⟨vs,read,moved⟩ := Option.bind_eq_some_iff.mp moved
    obtain ⟨ans,called,out⟩ := Option.bind_eq_some_iff.mp moved
    rw [read,Option.bind_some,calls _ (by simp [endCalls]) _ _ _ called,Option.bind_some]
    exact out

theorem advance_transfer {w z : World} {c : Code} {s q t}
    (assigns : assignAll w s c.body = assignAll z s c.body)
    (args : ∀ a ∈ endArgs c.last, ∀ s, a.eval w s = a.eval z s)
    (calls : ∀ n ∈ endCalls c.last, ∀ vs s ans,
      w.call n vs s = some ans → z.call n vs s = some ans)
    (moved : advance w c s = some (q,t)) : advance z c s = some (q,t) := by
  obtain ⟨mid,assigned,next⟩ := Option.bind_eq_some_iff.mp moved
  rw [advance,← assigns,assigned,Option.bind_some]
  exact next_transfer args calls next

theorem next_target {w : World} {e : End} {s q t}
    (moved : e.next w s = some (q,t)) : q ∈ targets e := by
  cases e with
  | ret | stop => contradiction
  | goto n =>
    exact List.mem_singleton.mpr (congrArg Prod.fst (Option.some.inj moved)).symm
  | call d name args n =>
    simp only [End.next,Bind.bind] at moved
    obtain ⟨vs,_,moved⟩ := Option.bind_eq_some_iff.mp moved
    obtain ⟨⟨v,u⟩,_,moved⟩ := Option.bind_eq_some_iff.mp moved
    obtain ⟨out,_,eq⟩ := Option.bind_eq_some_iff.mp moved
    exact List.mem_singleton.mpr (congrArg Prod.fst (Option.some.inj eq)).symm
  | drop d n =>
    simp only [End.next,Bind.bind] at moved
    obtain ⟨vs,_,moved⟩ := Option.bind_eq_some_iff.mp moved
    obtain ⟨ans,_,finish⟩ := Option.bind_eq_some_iff.mp moved
    unfold finishDrop at finish
    split at finish
    · simp only [Bind.bind] at finish
      obtain ⟨⟨root,path⟩,_,finish⟩ := Option.bind_eq_some_iff.mp finish
      obtain ⟨val,_,eq⟩ := Option.bind_eq_some_iff.mp finish
      exact List.mem_singleton.mpr (congrArg Prod.fst (Option.some.inj eq)).symm
    · contradiction
  | check want a n =>
    simp only [End.next,Bind.bind] at moved
    obtain ⟨v,_,moved⟩ := Option.bind_eq_some_iff.mp moved
    split at moved
    · exact List.mem_singleton.mpr (congrArg Prod.fst (Option.some.inj moved)).symm
    · contradiction
  | switch a arms other =>
    simp only [End.next,Bind.bind] at moved
    obtain ⟨v,_,moved⟩ := Option.bind_eq_some_iff.mp moved
    cases found : arms.find? (fun x => x.1 == v) with
    | none =>
      rw [found] at moved
      obtain ⟨n,member,seen⟩ := Option.map_eq_some_iff.mp moved
      cases seen
      simp [targets,member]
    | some x =>
      rw [found] at moved
      have member := List.mem_of_find?_eq_some found
      have seen : x.2 = q := congrArg Prod.fst (Option.some.inj moved)
      rw [← seen]
      exact List.mem_append_left _ (List.mem_map_of_mem member)

theorem advance_target {w c s q t} (moved : advance w c s = some (q,t)) :
    q ∈ targets c.last := by
  obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp moved
  exact next_target next

/-- Use the actual branch service reply to recover a result tag written
to a local destination by a call block. -/
theorem callWrites {w : World} {body : List (Loc × Rhs)} {s : Store}
    {n : Nat} {name : String} {args : List Arg} {q r : Nat} {t : Store}
    (moved : advance w ⟨body,.call ⟨n,[]⟩ name args q⟩ s = some (r,t)) :
    ∃ vs mid value out, w.call name vs mid = some (value,out) ∧ t n = value := by
  obtain ⟨mid,_,next⟩ := Option.bind_eq_some_iff.mp moved
  simp only [End.next,Bind.bind] at next
  obtain ⟨vs,_,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨⟨v,u⟩,called,out⟩ := Option.bind_eq_some_iff.mp next
  have eq : some (q,u.set n v) = some (r,t) := out
  obtain ⟨_,same⟩ := Prod.mk.inj (Option.some.inj eq)
  rw [← same]
  exact ⟨vs,mid,v,u,called,by simp [Store.set]⟩

theorem run_transfer {w z : World} {code : List Code}
    {inv : Nat → Store → Prop}
    (step : ∀ p s c q t, inv p s → code[p]? = some c →
      advance w c s = some (q,t) → advance z c s = some (q,t) ∧ inv q t)
    (ret : ∀ p s c, inv p s → code[p]? = some c → c.last = .ret →
      assignAll w s c.body = assignAll z s c.body)
    {fuel p s t} (start : inv p s) (ran : run w code fuel p s = some t) :
    run z code fuel p s = some t := by
  induction fuel generalizing p s with
  | zero => contradiction
  | succ fuel ih =>
    simp only [run,Bind.bind] at ran
    obtain ⟨c,found,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨mid,assigned,ran⟩ := Option.bind_eq_some_iff.mp ran
    by_cases done : c.last = .ret
    · simp only [done,ite_true] at ran
      simpa only [run,Bind.bind,found,Option.bind_some,done,ite_true,
        ← ret p s c start found done,assigned] using ran
    · simp only [done,ite_false] at ran
      obtain ⟨⟨q,u⟩,next,ran⟩ := Option.bind_eq_some_iff.mp ran
      have moved : advance w c s = some (q,u) := by simp [advance,assigned,next]
      obtain ⟨update,valid⟩ := step p s c q u start found moved
      rw [run_step found update]
      exact ih valid ran

end RegexRel.OneReader.ClosedCli
