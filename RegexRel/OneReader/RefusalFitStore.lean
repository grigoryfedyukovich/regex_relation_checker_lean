import RegexRel.OneReader.MirRun

namespace RegexRel.OneReader.RefusalFit

theorem step {w : World} {code : List Code} {pc next fuel : Nat} {s t : Store} {c : Code}
    (block : code[pc]? = some c) (nonret : c.last ≠ .ret)
    (advanced : advance w c s = some (next,t)) :
    run w code (fuel+1) pc s = run w code fuel next t := by
  obtain ⟨mid,assigned,moved⟩ := Option.bind_eq_some_iff.mp advanced
  simp [run,block,assigned,nonret,moved]

theorem step_bind {w : World} {code : List Code} {pc fuel : Nat} {s : Store} {c : Code}
    (block : code[pc]? = some c) (nonret : c.last ≠ .ret) :
    run w code (fuel+1) pc s =
      (advance w c s).bind fun (next,t) => run w code fuel next t := by
  simp [run,block,nonret,advance,Option.bind_assoc]

theorem ret {w : World} {code : List Code} {pc fuel : Nat} {s t : Store} {c : Code}
    (block : code[pc]? = some c) (returned : c.last = .ret)
    (assigned : assignAll w s c.body = some t) :
    run w code (fuel+1) pc s = some t := by
  simp [run,block,assigned,returned]

def privateUpdate (bound : Nat) (s t : Store) : Prop :=
  ∀ i, bound ≤ i → t i = s i

theorem private_refl (bound : Nat) (s : Store) : privateUpdate bound s s :=
  fun _ _ => rfl

theorem private_trans {bound s t u} (first : privateUpdate bound s t)
    (second : privateUpdate bound t u) : privateUpdate bound s u :=
  fun i hi => (second i hi).trans (first i hi)

theorem private_set {bound s t i} (h : privateUpdate bound s t)
    (privateCell : i < bound) (v : Val) : privateUpdate bound s (t.set i v) := by
  intro j hj
  simp [Store.set,show j ≠ i by omega,h j hj]

theorem private_setList {bound s t} (h : privateUpdate bound s t)
    {entries : List (Nat × Val)} (privateCells : ∀ e ∈ entries, e.1 < bound) :
    privateUpdate bound s (entries.foldl (fun u (i,v) => u.set i v) t) := by
  induction entries generalizing t with
  | nil => exact h
  | cons p rest ih =>
    apply ih (private_set h (privateCells p (by simp)) p.2)
    intro e mem
    exact privateCells e (by simp [mem])

theorem store_same (s : Store) (i : Nat) (v : Val) : s.set i v i = v := by
  simp [Store.set]

theorem store_other (s : Store) {i j : Nat} (h : j ≠ i) (v : Val) : s.set i v j = s j := by
  simp [Store.set,h]

theorem set_set (s : Store) (i : Nat) (v w : Val) : (s.set i v).set i w = s.set i w := by
  funext j
  by_cases h : j = i <;> simp [Store.set,h]

theorem set_comm {i j : Nat} (ne : i ≠ j) (s : Store) (v w : Val) :
    (s.set i v).set j w = (s.set j w).set i v := by
  funext k
  by_cases hi : k = i
  · subst k
    simp [Store.set,ne]
  · simp [Store.set,hi]

theorem set_order {i j : Nat} (ordered : j < i) (s : Store) (v w : Val) :
    (s.set i v).set j w = (s.set j w).set i v :=
  set_comm (by omega) s v w

macro "refusalStep" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (rw [step_bind]
   case block => rfl
   case nonret => decide
   simp (config := { maxDischargeDepth := 10 }) [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,truth,
     dropArgs,finishDrop,store_same,store_other,$hs,*]))

macro "refusalRet" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (rw [run.eq_2]
   simp (config := { maxDischargeDepth := 10 }) [assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
     store_same,store_other,$hs,*]))

end RegexRel.OneReader.RefusalFit
