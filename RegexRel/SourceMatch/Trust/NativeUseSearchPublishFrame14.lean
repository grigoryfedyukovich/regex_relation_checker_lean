module

public import RegexRel.SourceMatch.Trust.NativeUseSearchRegister14

/-! Successful node and queue writes preserve the owner registry.
    This property holds independently of the contents of the store
    and of the branch taken by the visited-key insertion. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchPublishFrame14

open NativeDomainOwners14 (State)
open NativeUseSearchAppend14 (Child)
open NativeUseSearchCommit14 (Layout Outcome)
open NativeUseSearchPublish14 (Plan)
open NativeUseSearchRegister14 (outcomeState)
open RustSearchMachine (Query)
open SourceRelation.Checked
open SourceRelation.Checked.CapturedKeys14 (Program)

theorem node_reserve {query : Query} {s t : State} {table : Nat} {reply : Option (Nat × Nat)}
    (ran : NativeUseSearchEnqueue14.reserve query s table reply = some t) :
    t.owners = s.owners := by
  unfold NativeUseSearchEnqueue14.reserve at ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  split at ran
  · cases ran; rfl
  · obtain ⟨⟨_,_⟩,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    unfold NativeUseSearchTableGrow14.run at ran
    obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    cases ran
    rfl

theorem append {query : Query} {s t : State} {table id : Nat} {child : Child}
    (ran : NativeUseSearchAppend14.append query s table child = some (id,t)) :
    t.owners = s.owners := by
  unfold NativeUseSearchAppend14.append at ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  cases ran
  rfl

theorem queue_reserve {s t : State} {queue : Nat} {reply : Option NativeUseSearchQueueGrow14.Reply}
    (ran : NativeUseSearchQueueGrow14.reserve s queue reply = some t) :
    t.owners = s.owners := by
  unfold NativeUseSearchQueueGrow14.reserve at ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  split at ran
  · cases ran; rfl
  · obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    unfold NativeUseSearchQueueGrow14.grow at ran
    obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    cases ran
    rfl

theorem push {s t : State} {queue id : Nat} {reply : Option NativeUseSearchQueueGrow14.Reply}
    (ran : NativeUseSearchQueueGrow14.push s queue id reply = some t) :
    t.owners = s.owners := by
  unfold NativeUseSearchQueueGrow14.push at ran
  obtain ⟨u,got,ran⟩ := Option.bind_eq_some_iff.mp ran
  unfold NativeUseSearchEnqueue14.push at ran
  obtain ⟨⟨_,_⟩,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  cases ran
  exact queue_reserve (t := u) got

theorem publish {query : Query} {s t : State} {table queue id : Nat} {child : Child} {plan : Plan}
    (ran : NativeUseSearchPublish14.run query s table queue child plan = some (id,t)) :
    t.owners = s.owners := by
  unfold NativeUseSearchPublish14.run at ran
  obtain ⟨_,reserved,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_,_⟩,appended,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,pushed,ran⟩ := Option.bind_eq_some_iff.mp ran
  cases ran
  exact (push pushed).trans ((append appended).trans (node_reserve reserved))

theorem commit {query : Query} {s : State} {program : Program} {service : KeyServices14.Service}
    {l : Layout} {addresses : List Nat} {cloned : Nat} {child : Child} {plan : Plan} {outcome : Outcome}
    (ran : NativeUseSearchCommitGrowth14.commit program service query s l addresses cloned child plan =
      some outcome) : (outcomeState outcome).owners = s.owners := by
  unfold NativeUseSearchCommitGrowth14.commit at ran
  obtain ⟨⟨fresh,after⟩,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  cases fresh with
  | false =>
    have same : some (.duplicate s after) = some outcome := ran
    cases same
    rfl
  | true =>
    change (VecHeader14.read s.bytes l.table).bind _ = some outcome at ran
    obtain ⟨h,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨limit,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    by_cases full : limit ≤ h.len
    · simp only [full,ite_true] at ran
      cases ran
      rfl
    · simp only [full,ite_false] at ran
      obtain ⟨⟨_,_⟩,published,ran⟩ := Option.bind_eq_some_iff.mp ran
      cases ran
      exact publish published

end RegexRel.SourceMatch.Trust.NativeUseSearchPublishFrame14
