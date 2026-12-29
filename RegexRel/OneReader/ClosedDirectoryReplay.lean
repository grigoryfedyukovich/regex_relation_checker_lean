import RegexRel.OneReader.ClosedDirectory

/-! Assigning addresses leaves every successful recursive execution intact.
No hypothesis about an inventory of nested contexts or requests is used. -/
namespace RegexRel.OneReader.ClosedRegistry
open ValueMemory ClosedCallbacks
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem request_answer (id : Nat) (invoke : Invoke) (n : String) (args : List Val)
    (s : Store) (k : Val → Store → Protocol) :
    (Protocol.request id n args s k).answer (fun _ => invoke) =
      (invoke n args s).bind fun (out,t) => (k out t).answer (fun _ => invoke) := by
  cases h : invoke n args s with
  | none => simp [Protocol.answer,Protocol.run,h]
  | some result =>
    obtain ⟨v,t⟩ := result
    cases ran : (k v t).run (fun _ => invoke) with
    | none => simp [Protocol.answer,Protocol.run,h,ran]
    | some packet =>
      obtain ⟨out,u,qs⟩ := packet
      simp [Protocol.answer,Protocol.run,h,ran]

theorem scope_answer (program : Protocol) (i j : Nat) (allowed : String → Bool) (invoke : Invoke) :
    (program.scope i allowed).answer (fun _ => invoke) =
      (program.scope j allowed).answer (fun _ => invoke) := by
  induction program with
  | refuse | returnValue => rfl
  | request ctx name args before resume ih =>
    cases ok : allowed name with
    | false => simp [Protocol.scope,ok]
    | true =>
      simp only [Protocol.scope,ok,↓reduceIte,request_answer]
      cases invoke name args before with
      | none => rfl
      | some a => exact ih a.1 a.2

namespace Machine
variable {C : Type} (p : Machine C)
variable {ns : Nodes C} {root : Job C}

theorem world_ops {i d j} (here : ns[i]? = some (d,j)) :
    SameOps (p.eval d j.ctx) ((p.layout ns root).world i) := by
  rw [Layout.world_unfold]
  cases d <;> simp [SameOps,eval,Layout.step,layout,node,here]

theorem leaf_call {i j} (here : ns[i]? = some (0,j)) {r : CallRecord}
    (actual : r.Exact (p.eval 0 j.ctx)) : r.Exact ((p.layout ns root).world i) := by
  simp only [CallRecord.Exact,eval] at actual
  split at actual
  · rename_i ext
    have ok : ((p.layout ns root).policy i).outside r.name = true := by
      simpa [layout,node,here] using ext
    unfold CallRecord.Exact
    rw [Layout.outside_call _ ok]
    simpa [layout,node,here] using actual
  · contradiction

def Preserves (p : Machine C) (ns : Nodes C) (root : Job C) (d : Nat) : Prop :=
  ∀ i j, ns[i]? = some (d,j) → ∀ t,
    run (p.eval d j.ctx) j.code j.fuel j.pc j.initial = some t →
      run ((p.layout ns root).world i) j.code j.fuel j.pc j.initial = some t

theorem invoke_replay {d i j r q}
    (prior : p.Preserves ns root d)
    (here : ns[i]? = some (d+1,j))
    (closed : ∀ child ∈ p.children d j, (d,child) ∈ ns)
    (reached : r ∈ p.records (d+1) j) (inside : q ∈ p.requests d j.ctx r)
    (got : p.invoke (p.eval d) j.ctx q.name q.args q.before = some (q.result,q.after)) :
    (p.layout ns root).invoke i (p.layout ns root).world q.name q.args q.before =
      some (q.result,q.after) := by
  obtain ⟨⟨f,c⟩,selected,ran⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨k,hs,atChild⟩ := p.select_present (root := root) here selected
    (closed _ (p.child_mem reached inside selected))
  simp only [Frame.invoke,Option.bind_eq_some_iff] at ran
  obtain ⟨t,returned,finished⟩ := ran
  rw [Layout.invoke,hs,Option.bind_some]
  exact Option.bind_eq_some_iff.mpr ⟨t,prior _ _ atChild _ returned,finished⟩

theorem one_call {d i j r}
    (prior : p.Preserves ns root d)
    (here : ns[i]? = some (d+1,j))
    (closed : ∀ child ∈ p.children d j, (d,child) ∈ ns)
    (reached : r ∈ p.records (d+1) j)
    (actual : r.Exact (p.eval (d+1) j.ctx)) :
    r.Exact ((p.layout ns root).world i) := by
  let a := p.layout ns root
  have pol : a.policy i = p.policy j.ctx := by simp [a,layout,node,here]
  have base : a.base i = p.base j.ctx := by simp [a,layout,node,here]
  have lib : a.library i = p.library j.ctx := by simp [a,layout,node,here]
  have rank : a.rank i = d+1 := by simp [a,layout,node,here]
  change (a.world i).call r.name r.args r.caller = some (r.result,r.returned)
  rw [a.world_unfold i]
  simp only [Layout.step,Layout.permits,rank,Nat.zero_lt_succ,decide_true,
    Bool.and_true,Layout.protocol,lib,pol,base]
  simp only [CallRecord.Exact,eval] at actual
  by_cases w : (p.policy j.ctx).wrapper r.name = true
  · rw [ite_eq_left w] at actual ⊢
    rw [scope_answer _ i 0]
    obtain ⟨⟨out,t,qs⟩,ran,eq⟩ := Option.map_eq_some_iff.mp actual
    have receipt := Protocol.run_receipt _ _ ran
    have replay := Protocol.run_replay (after := fun _ => a.invoke i a.world) ran (by
      intro q mem
      have inside : q ∈ p.requests d j.ctx r := by simp [requests,w,ran,mem]
      rw [receipt.2 q mem]
      exact p.invoke_replay prior here closed reached inside (receipt.2 q mem))
    exact Option.map_eq_some_iff.mpr ⟨_,replay,eq⟩
  · rw [ite_eq_right w] at actual ⊢
    by_cases ext : (p.policy j.ctx).outside r.name = true
    · rw [ite_eq_left ext] at actual ⊢
      exact actual
    · rw [ite_eq_right ext] at actual ⊢
      exact p.invoke_replay (q := ⟨0,r.name,r.args,r.caller,r.result,r.returned⟩) prior here closed
        reached (by simp [requests,w]) actual


theorem preserves (height : Nat) (top : Job C) (depth : Nat) :
    p.Preserves (p.directory height top) top depth := by
  induction depth with
  | zero =>
    intro i j here t ran
    obtain ⟨cs,history,actual⟩ := runCalls_exists ran
    exact (p.world_ops here).replay history (fun r mem => p.leaf_call here (actual r mem))
  | succ d ih =>
    intro i j here t ran
    obtain ⟨cs,history,actual⟩ := runCalls_exists ran
    refine (p.world_ops here).replay history ?_
    intro r mem
    have reached : r ∈ p.records (d+1) j := by simp [records,history,mem]
    exact p.one_call ih here (fun _ child => p.directory_closed (List.mem_of_getElem? here) child)
      reached (actual r mem)

theorem compile_run {depth : Nat} {top : Job C} {t : Store}
    (ran : run (p.eval depth top.ctx) top.code top.fuel top.pc top.initial = some t) :
    run ((p.compile depth top).world 0) top.code top.fuel top.pc top.initial = some t :=
  p.preserves depth top depth 0 top (p.directory_root depth top) t ran

theorem root_rank (depth : Nat) (top : Job C) : (p.compile depth top).rank 0 = depth := by
  simp [compile,layout,node,p.directory_root]

/-- Every successful run before numbering has a full recursive trace, with
the identical final store and the generated one-based descent budget. -/
theorem realize {depth : Nat} {top : Job C} {t : Store}
    (ran : run (p.eval depth top.ctx) top.code top.fuel top.pc top.initial = some t) :
    let a := p.compile depth top
    RunTrace plain plainBox (a.world 0)
      (BoundCallsWithCallbacks plain plainBox (a.registry plain) (a.wrappers plain) depth 0)
      top.code top.fuel top.pc top.initial t := by
  have tr := ((p.compile depth top).plain_trace 0 top.fuel top.pc top.code top.initial t).mp
    (p.compile_run ran)
  rw [p.root_rank] at tr
  exact tr

/-- Any physical trace of the same command has that final value store,
independently of the physical trace depth and reference representation. -/
theorem deterministic {State Ref : Type} {m : Memory State Ref} {box : BoxAccess m} (mem : E4V m)
    {depth : Nat} {top : Job C} {t : Store}
    (ran : run (p.eval depth top.ctx) top.code top.fuel top.pc top.initial = some t)
    {x y : State} {steps : Nat} (start : m.view x = top.initial)
    (trace : let a := p.compile depth top
             RunTrace m box (a.world 0)
               (BoundCallsWithCallbacks m box (a.registry m) (a.wrappers m) steps 0)
               top.code top.fuel top.pc x y) :
    m.view y = t ∧ allowed [] (m.history y) = true ∧
      ∀ a b i, m.occupies y a i → m.occupies y b i → a = b := by
  have physical := (p.compile depth top).project mem trace
  rw [start,p.compile_run ran] at physical
  have endpts := trace.memory_endpoints mem
  exact ⟨(Option.some.inj physical).symm,endpts.2.1,endpts.2.2.2⟩

end Machine
end RegexRel.OneReader.ClosedRegistry
