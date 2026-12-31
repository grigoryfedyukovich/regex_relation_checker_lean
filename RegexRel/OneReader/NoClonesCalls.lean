import RegexRel.OneReader.NoClonesInstall
import RegexRel.OneReader.ValueCallSites

/-! Inspect actual calls and suspended requests before looking up a child
frame. The accessor contributes an Option clone invocation but its
executed protocol contributes no first-party clone request. -/
namespace RegexRel.OneReader.ClosedCli
open ClosedCallbacks (Protocol Invoke)
open ClosedRegistry (Job Policy job)
open ValueMemory (CallRecord CallbackRequest runCalls CallRecord.Exact)
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

def trackedCloneName (name : String) : Bool :=
  cloneSpelling.any (fun e => name == e.1 || (name ++ "(") == e.1)

def cloneFreePolicy (policy : Policy) : Prop :=
  ∀ name, (policy.direct name || policy.wrapper name || policy.external name) = true →
    trackedCloneName name = false

def TrackedCloneCall (name : String) : Prop :=
  trackedCloneName name = true ∧ name ≠ Cell.cloneName

private theorem outside_external {policy : Policy} {name}
    (outside : policy.outside name = true) : policy.external name = true :=
  (Bool.and_eq_true_iff.mp outside).2

private theorem child_direct {policy : Policy} {name}
    (child : policy.child name = true) : policy.direct name = true :=
  (Bool.and_eq_true_iff.mp child).1

theorem recorded_site (p : ClosedRegistry.Machine C) {d : Nat} {j : Job C} {r : CallRecord}
    (member : r ∈ p.records d j) : r.AtSite j.code ∧ r.Exact (p.eval d j.ctx) := by
  unfold ClosedRegistry.Machine.records at member
  cases ran : runCalls (p.eval d j.ctx) j.code j.fuel j.pc j.initial with
  | none => simp [ran] at member
  | some packet =>
    obtain ⟨out,calls⟩ := packet
    have reached : r ∈ calls := by simpa only [ran,Option.map_some,Option.getD_some] using member
    exact ⟨ValueMemory.runCalls_sites ran r reached,ValueMemory.runCalls_exact ran r reached⟩

theorem recorded_policy (p : ClosedRegistry.Machine C) {d : Nat} {j : Job C} {r : CallRecord}
    (member : r ∈ p.records d j) :
    ((p.policy j.ctx).direct r.name || (p.policy j.ctx).wrapper r.name ||
      (p.policy j.ctx).external r.name) = true := by
  have call := (recorded_site p member).2
  unfold CallRecord.Exact at call
  cases d with
  | zero =>
    simp only [ClosedRegistry.Machine.eval] at call
    split at call
    · rename_i outside
      simp [outside_external outside]
    · contradiction
  | succ d =>
    simp only [ClosedRegistry.Machine.eval] at call
    split at call
    · rename_i wrapped
      simp [wrapped]
    · split at call
      · rename_i outside
        simp [outside_external outside]
      · obtain ⟨pair,chosen,_⟩ := Option.bind_eq_some_iff.mp call
        unfold ClosedRegistry.Machine.select at chosen
        split at chosen
        · rename_i child
          simp [child_direct child]
        · contradiction

theorem requests_free (p : ClosedRegistry.Machine C) {d : Nat} {j : Job C} (free : cloneFreePolicy (p.policy j.ctx))
    {record : CallRecord} (reached : record ∈ p.records (d+1) j) {request : CallbackRequest Store}
    (requested : request ∈ p.requests d j.ctx record) : trackedCloneName request.name = false := by
  unfold ClosedRegistry.Machine.requests at requested
  split at requested
  · cases read : ((p.wrap j.ctx record.name record.args record.caller).run
        (fun _ => p.invoke (p.eval d) j.ctx)) with
    | none => simp [read] at requested
    | some packet =>
      obtain ⟨out,after,requests⟩ := packet
      have mem : request ∈ requests := by simpa only [read,Option.map_some,Option.getD_some] using requested
      have allowed := (Protocol.scope_requests (by simpa only [ClosedRegistry.Machine.wrap] using read) request mem).2
      exact free request.name (by simp [child_direct allowed])
  · simp only [List.mem_singleton] at requested
    subst request
    exact free record.name (recorded_policy p reached)

theorem accessor_records (p : ClosedRegistry.Machine C) (img : Array String) (r : SelectionReceiver)
    (d : Nat) (finish : Store → Option (Val × Store)) :
    (withAccessor p img).records (d+1) (job (r.frame finish) (.accessor r)) =
      ((runCalls Cell.world accessorCode 5 0 r.initial).map Prod.snd).getD [] := by
  simp only [ClosedRegistry.Machine.records,job,SelectionReceiver.frame,eval_accessor,accessorWorld_calls]

theorem accessor_reads_none (p : ClosedRegistry.Machine C) (img : Array String) (r : SelectionReceiver)
    (d : Nat) (finish : Store → Option (Val × Store)) :
    ∀ c ∈ (withAccessor p img).records (d+1) (job (r.frame finish) (.accessor r)),
      c.name = Cell.cloneName → c.args = [.ref 4 [1]] ∧ sub (c.caller 4) [1] = some (.node "None" []) := by
  rw [accessor_records]
  intro c mem name
  change c ∈ ((runCalls Cell.world accessorCode 5 0
    (accessorInitial (fun _ => .released) r.inner)).map Prod.snd).getD [] at mem
  cases a : runCalls Cell.world accessorCode 5 0
      (accessorInitial (fun _ => .released) r.inner) with
  | none => simp [a] at mem
  | some packet =>
    obtain ⟨out,calls⟩ := packet
    exact (reached_option_operand a (by simpa only [a,Option.map_some,Option.getD_some] using mem) name).2

theorem accessor_no_callback (p : ClosedRegistry.Machine C) (img : Array String) (r : SelectionReceiver)
    (d : Nat) (finish : Store → Option (Val × Store)) {c : CallRecord}
    (member : c ∈ (withAccessor p img).records (d+1) (job (r.frame finish) (.accessor r)))
    (clone : c.name = Cell.cloneName) :
    (withAccessor p img).requests d (.accessor r) c = [] := by
  obtain ⟨args,read⟩ := accessor_reads_none p img r d finish c member clone
  simp only [ClosedRegistry.Machine.requests,withAccessor,ClosedRegistry.Machine.wrap,clone,args,accessorPolicy,
    beq_self_eq_true,ite_true,accessorProtocol_none read,Protocol.scope,Protocol.run,
    Option.map_some,Option.getD_some]

private theorem accessor_names :
    (ValueMemory.callNames accessorCode).all
      (fun n => !trackedCloneName n || n == Cell.cloneName) = true := by decide +kernel

theorem accessor_only_option (p : ClosedRegistry.Machine C) (img : Array String) (r : SelectionReceiver)
    (d : Nat) (finish : Store → Option (Val × Store)) {c : CallRecord}
    (member : c ∈ (withAccessor p img).records d (job (r.frame finish) (.accessor r))) :
    ¬ TrackedCloneCall c.name := by
  have site := (recorded_site (withAccessor p img) member).1
  have name : c.name ∈ ValueMemory.callNames accessorCode := ValueMemory.CallRecord.name_in_code site
  have safe := List.all_eq_true.mp accessor_names _ name
  rintro ⟨clone,other⟩
  simp [clone,other] at safe

theorem accessor_no_clone_request (p : ClosedRegistry.Machine C) (img : Array String) (r : SelectionReceiver)
    (d : Nat) (finish : Store → Option (Val × Store)) {c : CallRecord}
    (member : c ∈ (withAccessor p img).records (d+1) (job (r.frame finish) (.accessor r)))
    {q : CallbackRequest Store} (requested : q ∈ (withAccessor p img).requests d (.accessor r) c) :
    trackedCloneName q.name = false := by
  by_cases option : c.name = Cell.cloneName
  · rw [accessor_no_callback p img r d finish member option] at requested
    contradiction
  · change q ∈ (if accessorPolicy.wrapper c.name then _ else
      [⟨0,c.name,c.args,c.caller,c.result,c.returned⟩]) at requested
    simp only [accessorPolicy,beq_iff_eq,option,ite_false,List.mem_singleton] at requested
    subst q
    exact Bool.eq_false_iff.mpr
      (fun tracked => accessor_only_option p img r (d+1) finish member ⟨tracked,option⟩)

end RegexRel.OneReader.ClosedCli
