import RegexRel.OneReader.ClosedCommand

/-! Strengthen the registry completeness clause with checked bodies and
the external name boundary. This applies to every call that is answered,
including those made inside callbacks. -/
namespace RegexRel.OneReader.ClosedRegistry
open ValueMemory ClosedCallbacks MatchSizeBuilderCalls RelationDispatch
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem Place.external_only {k : Place} {n : String} (ok : k.policy.outside n = true) :
    n ∈ externalNames ∧ isName n = false ∧ isChildName n = false ∧ n ∉ directNames := by
  suffices nested.outside n = true from nested_external this
  cases k with
  | entry p => simp [policy,entryPolicy,Policy.outside] at ok
  | matchCore =>
    have external := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).2
    exact List.all_eq_true.mp core_scope.1 n (List.mem_append_left _ (List.contains_iff_mem.mp external))
  | binaryCore | emptyCore =>
    have external := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).2
    exact List.all_eq_true.mp core_scope.1 n (List.mem_append_right _ (List.contains_iff_mem.mp external))
  | direct _ | callback _ => exact ok
  | leaf _ => contradiction
  | budget i => exact Budget.allowed (i := i) ok
  | size i => exact Ranked.sizeExternal (i := i) ok

theorem Place.wrapper_named {k : Place} {n} (h : k.policy.wrapper n = true) : isName n = true := by
  cases k with
  | budget i => exact absurd h (by rw [policy,Budget.noWrapper]; decide)
  | size i => exact Ranked.sizeWrapper (i := i) h
  | direct _ | callback _ => exact h
  | _ => contradiction

namespace Invocation
variable (a : Invocation)

def CheckedAnswer (limit i : Nat) (n : String) (vs : List Val) (s : Store) (out : Val) (t : Store) : Prop :=
  ∃ f cap, a.layout.selected i n vs s = some f ∧ a.layout.rank f.callee < limit ∧
    Admitted n cap ∧ parserTypedAuditGate cap a.setup.img f.code = true ∧ f.pc = 0 ∧
    f.invoke a.layout.world = some (out,t)

theorem answered {i n vs s out t}
    (ran : (a.layout.world i).call n vs s = some (out,t)) :
    (n ∈ externalNames ∧ isName n = false ∧ isChildName n = false ∧ n ∉ directNames ∧
      (a.layout.base i).call n vs s = some (out,t)) ∨
    a.CheckedAnswer (a.layout.rank i) i n vs s out t ∨
    (isName n = true ∧ ∃ requests,
      (a.layout.wrappers plain).trace i s n vs requests out t ∧
      ∀ q ∈ requests, a.CheckedAnswer (a.layout.rank i) q.context q.name q.args q.before q.result q.after) := by
  rcases a.complete.answered i n vs s out t ran with ⟨_,external,answer⟩|⟨_,f,sel,less,call⟩|⟨ok,qs,tr,each⟩
  · have h := Place.external_only (k := (Machine.node
      (a.setup.machine.directory (a.depth+1) a.top) a.top i).2.ctx) external
    exact .inl ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,answer⟩
  · obtain ⟨_,cap,named,gate,pc⟩ := a.frame sel
    exact .inr (.inl ⟨f,cap,sel,less,named,gate,pc,call⟩)
  · have permitted : (a.layout.policy i).wrapper n = true := (Bool.and_eq_true_iff.mp ok).1
    refine .inr (.inr ⟨?_,qs,tr,?_⟩)
    · let ctx := (Machine.node (a.setup.machine.directory (a.depth+1) a.top) a.top i).2.ctx
      change ctx.policy.wrapper n = true at permitted
      exact Place.wrapper_named (k := ctx) permitted
    · intro q mem
      obtain ⟨_,f,sel,less,call⟩ := each q mem
      obtain ⟨_,cap,named,gate,pc⟩ := a.frame sel
      exact ⟨f,cap,sel,less,named,gate,pc,call⟩

end Invocation
end RegexRel.OneReader.ClosedRegistry
