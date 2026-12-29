import RegexRel.OneReader.ClosedDirectoryReplay
import RegexRel.OneReader.WorldExtension

/-! Addressing is conservative in both directions. A bad packet, absent
body or insufficient depth cannot be repaired by allocating a numeric ID. -/
namespace RegexRel.OneReader.ClosedRegistry
open ValueMemory ClosedCallbacks
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

namespace Machine
variable {C : Type} (p : Machine C)
variable {ns : Nodes C} {root : Job C}

theorem selected_address {i d j n vs s f}
    (here : ns[i]? = some (d+1,j))
    (selected : (p.layout ns root).selected i n vs s = some f) :
    ∃ raw c k, p.select j.ctx n vs s = some (raw,c) ∧ ns[k]? = some (d,job raw c) ∧
      FrameAt raw k = f := by
  obtain ⟨enabled,picked,_⟩ := (p.layout ns root).selected_spec selected
  simp only [layout,node,here,Option.getD_some,Nat.add_sub_cancel] at enabled picked
  obtain ⟨⟨raw,c⟩,sel,bound⟩ := Option.bind_eq_some_iff.mp picked
  obtain ⟨k,found,eq⟩ := Option.map_eq_some_iff.mp bound
  exact ⟨raw,c,k,by simp [select,enabled,sel],address_valid found,eq⟩

theorem no_rank_zero {a : Layout} {i} (rank : a.rank i = 0) (n vs s) :
    a.invoke i a.world n vs s = none := by
  unfold Layout.invoke
  cases h : a.selected i n vs s with
  | none => rfl
  | some f =>
    have lt := (a.selected_spec h).2.2
    omega

theorem back_invoke {d i j n vs s v t}
    (prior : ∀ k c, ns[k]? = some (d,c) → WorldExt ((p.layout ns root).world k) (p.eval d c.ctx))
    (here : ns[i]? = some (d+1,j))
    (called : (p.layout ns root).invoke i (p.layout ns root).world n vs s = some (v,t)) :
    p.invoke (p.eval d) j.ctx n vs s = some (v,t) := by
  obtain ⟨f,selected,executed⟩ := Option.bind_eq_some_iff.mp called
  obtain ⟨raw,c,k,picked,found,rfl⟩ := p.selected_address here selected
  rw [invoke,picked,Option.bind_some]
  obtain ⟨finished,ran,returned⟩ := Option.bind_eq_some_iff.mp executed
  have extended := (prior k _ found).run ran
  exact Option.bind_eq_some_iff.mpr ⟨_,extended,returned⟩

theorem extends_eval (ns : Nodes C) (root : Job C) (d : Nat) :
    ∀ i j, ns[i]? = some (d,j) → WorldExt ((p.layout ns root).world i) (p.eval d j.ctx) := by
  induction d with
  | zero =>
    intro i j here
    have ops := p.world_ops (root := root) here
    refine ⟨ops.1.symm,ops.2.symm,?_⟩
    intro n vs s v t h
    let a := p.layout ns root
    have pol : a.policy i = p.policy j.ctx := by simp [a,layout,node,here]
    have base : a.base i = p.base j.ctx := by simp [a,layout,node,here]
    have rank : a.rank i = 0 := by simp [a,layout,node,here]
    rw [a.world_unfold] at h
    simpa [Layout.step,Layout.permits,pol,rank,base,no_rank_zero rank,eval] using h
  | succ d ih =>
    intro i j here
    have ops := p.world_ops (root := root) here
    refine ⟨ops.1.symm,ops.2.symm,?_⟩
    intro n vs s v t h
    let a := p.layout ns root
    have pol : a.policy i = p.policy j.ctx := by simp [a,layout,node,here]
    have base : a.base i = p.base j.ctx := by simp [a,layout,node,here]
    have lib : a.library i = p.library j.ctx := by simp [a,layout,node,here]
    have rank : a.rank i = d+1 := by simp [a,layout,node,here]
    rw [a.world_unfold] at h
    simp only [Layout.step,Layout.permits,rank,Nat.zero_lt_succ,decide_true,
      Bool.and_true,Layout.protocol,lib,pol,base] at h
    rw [eval]
    by_cases w : (p.policy j.ctx).wrapper n = true
    · simp only [w,↓reduceIte] at h ⊢
      rw [scope_answer _ i 0] at h
      obtain ⟨⟨out,after,qs⟩,ran,eq⟩ := Option.map_eq_some_iff.mp h
      have receipt := Protocol.run_receipt _ _ ran
      have replay := Protocol.run_replay (after := fun _ => p.invoke (p.eval d) j.ctx) ran (by
        intro q mem
        rw [receipt.2 q mem]
        exact p.back_invoke ih here (receipt.2 q mem))
      exact Option.map_eq_some_iff.mpr ⟨_,replay,eq⟩
    · simp only [ite_eq_right w] at h ⊢
      split at h
      · rename_i outside
        simpa only [outside,↓reduceIte] using h
      · rename_i denied
        rw [ite_eq_right denied]
        exact p.back_invoke ih here h

theorem compile_exact (depth : Nat) (top : Job C) :
    run ((p.compile depth top).world 0) top.code top.fuel top.pc top.initial =
      run (p.eval depth top.ctx) top.code top.fuel top.pc top.initial := by
  have ext := p.extends_eval _ top _ _ _ (p.directory_root depth top)
  cases before : run (p.eval depth top.ctx) top.code top.fuel top.pc top.initial with
  | some t => exact p.compile_run before
  | none =>
    cases after : run ((p.compile depth top).world 0) top.code top.fuel top.pc top.initial with
    | none => rfl
    | some t =>
      have ran := ext.run after
      rw [before] at ran
      contradiction

theorem run_iff_trace (depth : Nat) (top : Job C) (t : Store) :
    let a := p.compile depth top
    run (p.eval depth top.ctx) top.code top.fuel top.pc top.initial = some t ↔
      RunTrace plain plainBox (a.world 0)
        (BoundCallsWithCallbacks plain plainBox (a.registry plain) (a.wrappers plain) depth 0)
        top.code top.fuel top.pc top.initial t := by
  constructor
  · exact p.realize
  · intro trace
    rw [←p.compile_exact]
    exact (p.compile depth top).project plain_e4v trace

end Machine
end RegexRel.OneReader.ClosedRegistry
