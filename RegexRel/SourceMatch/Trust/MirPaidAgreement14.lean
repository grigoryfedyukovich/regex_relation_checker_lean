module

public import RegexRel.SourceMatch.Trust.MirPaid14
public import RegexRel.SourceMatch.Trust.JournalStack

/-! Compositional first-denial criterion for the online typed machine.
The specification carries a finite reference trace and its independent
normal result; the runner does not consume this trace. Agreement is
stable under sequencing, including the defensive missing-owner case.
The general first-denial theorem then identifies the exact prefix. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirPaidAgreement14
open MirPaid14 (Exec Meter lift)
open ParserClassTimeline (Cut)
open Journal (Receipt)

structure Spec (α : Type) where
  cuts : List Cut
  result : Option α

def Spec.bind (x : Spec α) (k : α → Spec β) : Spec β :=
  match x.result with
  | none => ⟨x.cuts,none⟩
  | some y => ⟨x.cuts ++ (k y).cuts,(k y).result⟩

def Agrees (m : Meter) (x : Exec α) (s : Spec α) : Prop :=
  x.erase = ClassLiveReceipt.follow m.fails s.cuts (ClassLiveReceipt.Receipt.pure s.result)

theorem lift_agrees (m : Meter) (result : Option α) : Agrees m (lift result) ⟨[],result⟩ := rfl

theorem pure_agrees (m : Meter) (x : α) :
    Agrees m (MirPaid14.pure x) ⟨[],some x⟩ := rfl

theorem bind_agrees (m : Meter) (x : Exec α) (s : Spec α)
    (k : α → Exec β) (t : α → Spec β) (first : Agrees m x s)
    (later : ∀ y, s.result = some y → Agrees m (k y) (t y)) :
    Agrees m (MirPaid14.bind x k) (s.bind t) := by
  unfold Agrees at *
  rw [MirPaid14.bind,Receipt.erase_bind,first,ClassLiveReceipt.follow_bind]
  rcases s with ⟨cuts,out⟩
  cases out with
  | none => rfl
  | some y =>
    change ClassLiveReceipt.follow m.fails cuts (k y).erase =
      ClassLiveReceipt.follow m.fails (cuts ++ (t y).cuts) (ClassLiveReceipt.Receipt.pure (t y).result)
    rw [later y rfl,ClassLiveReceipt.follow_append]

theorem issue_agrees (m : Meter) (site : ParserAllocation.Site) (slots : Nat)
    (k : Unit → Exec α) (s : Spec α) (h : Agrees m (k ()) s) :
    Agrees m (MirPaid14.charge m site slots k) ⟨.parser ⟨site,slots⟩ :: s.cuts,s.result⟩ := by
  unfold Agrees at *
  unfold MirPaid14.charge Journal.issue ClassLiveReceipt.follow ClassLiveReceipt.issue
  cases stop : m.fails (.parser ⟨site,slots⟩)
  · simp only [stop,Bool.false_eq_true,ite_false,Receipt.erase_prepend,h]
  · simp only [stop,ite_true]
    rfl

theorem admitted (m : Meter) (x : Exec α) (s : Spec α) (h : Agrees m x s)
    (ok : s.cuts.find? m.fails = none) : x = ⟨s.cuts,.ok s.result⟩ := by
  apply Receipt.accepted
  rw [h,ClassLiveReceipt.follow_admission _ _ ok _]
  simp [ClassLiveReceipt.Receipt.pure,ClassLiveReceipt.Receipt.prepend]

theorem first_denied (m : Meter) (x : Exec α) (s : Spec α) (h : Agrees m x s)
    (paid : List Cut) (op : Cut) :
    (∃ f : Journal.Halt, x = ⟨paid,.error f⟩ ∧ f.cut = op) ↔
      ∃ rest, s.cuts = paid ++ op :: rest ∧
        (∀ e ∈ paid, m.fails e = false) ∧ m.fails op = true := by
  unfold Agrees at h
  rw [ClassLiveReceipt.follow_find] at h
  constructor
  · rintro ⟨f,eq,rfl⟩
    rw [eq] at h
    cases found : s.cuts.find? m.fails with
    | none =>
      rw [found] at h
      have result := congrArg ClassLiveReceipt.Receipt.output h
      change (Except.error f.cut : Except Cut (Option α)) = .ok s.result at result
      contradiction
    | some denied =>
      rw [found] at h
      obtain ⟨rest,split,bad,ok⟩ := Journal.split_first _ _ _ found
      change ClassLiveReceipt.Receipt.mk paid (.error f.cut : Except Cut (Option α)) = _ at h
      obtain ⟨cost,reason⟩ := ClassLiveReceipt.Receipt.mk.inj h
      rw [cost,Except.error.inj reason]
      exact ⟨rest,split,ok,bad⟩
  · rintro ⟨rest,split,good,bad⟩
    have found : s.cuts.find? m.fails = some op :=
      List.find?_eq_some_iff_append.mpr ⟨bad,paid,rest,split,fun e he => by simpa using good e he⟩
    rw [found] at h
    have first : s.cuts.takeWhile (fun e => !m.fails e) = paid := by
      rw [split]
      clear h found split
      induction paid with
      | nil => simp [bad,List.takeWhile]
      | cons head tail ih =>
        have hhead := good head (by simp)
        have htail : ∀ e ∈ tail, m.fails e = false := fun e he => good e (by simp [he])
        simp [List.takeWhile,hhead,ih htail]
    rw [first] at h
    exact Receipt.declined x paid op h

end RegexRel.SourceMatch.Trust.MirPaidAgreement14
