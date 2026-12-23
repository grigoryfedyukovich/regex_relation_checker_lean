module

public import RegexRel.SourceMatch.Trust.ParserClassTimeline

/-! Online execution receipts for independent parser slot limits and class
interval-byte limits. An admitted request invokes its continuation exactly
once, and a refused request invokes no continuation. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassLiveReceipt

open ParserAllocation (Site)
open ParserClassTimeline (Cut denied)

structure Receipt (α : Type) where
  admitted : List Cut
  output : Except Cut α

def Receipt.pure (value : α) : Receipt α := ⟨[],.ok value⟩

def Receipt.stop (cut : Cut) : Receipt α := ⟨[],.error cut⟩

def Receipt.prepend (before : List Cut) (after : Receipt α) : Receipt α :=
  ⟨before ++ after.admitted,after.output⟩

def Receipt.bind (first : Receipt α) (next : α → Receipt β) : Receipt β :=
  match first.output with
  | .error cut => ⟨first.admitted,.error cut⟩
  | .ok value => (next value).prepend first.admitted

def issue (short : Cut → Bool) (cut : Cut) (next : Unit → Receipt α) : Receipt α :=
  if short cut then .stop cut else (next ()).prepend [cut]

def check (limits : Site → Nat) (classBytes : Nat) (cut : Cut)
    (next : Unit → Receipt α) : Receipt α :=
  issue (denied limits classBytes) cut next

def follow (short : Cut → Bool) : List Cut → Receipt α → Receipt α
  | [], after => after
  | cut::rest, after => issue short cut fun _ => follow short rest after

theorem follow_append (short : Cut → Bool) (xs ys : List Cut) (r : Receipt α) :
    follow short (xs ++ ys) r = follow short xs (follow short ys r) := by
  induction xs with
  | nil => rfl
  | cons cut xs ih =>
    simpa only [List.cons_append,follow] using congrArg (fun tail => issue short cut fun _ => tail) ih

theorem bind_prepend (p : List Cut) (first : Receipt α) (next : α → Receipt β) :
    (first.prepend p).bind next = (first.bind next).prepend p := by
  cases first with
  | mk paid output => cases output <;> simp [Receipt.prepend,Receipt.bind,List.append_assoc]

theorem issue_bind (short : Cut → Bool) (cut : Cut) (first : Unit → Receipt α)
    (next : α → Receipt β) :
    (issue short cut first).bind next = issue short cut (fun u => (first u).bind next) := by
  unfold issue
  split
  · rfl
  · exact bind_prepend _ _ _

theorem follow_bind (short : Cut → Bool) (cuts : List Cut)
    (first : Receipt α) (next : α → Receipt β) :
    (follow short cuts first).bind next = follow short cuts (first.bind next) := by
  induction cuts with
  | nil => rfl
  | cons cut rest ih => rw [follow,issue_bind,follow,ih]

theorem follow_find (short : Cut → Bool) (cuts : List Cut) (next : Receipt α) :
    follow short cuts next =
      match cuts.find? short with
      | some cut => ⟨cuts.takeWhile (fun cut => !short cut),.error cut⟩
      | none => next.prepend cuts := by
  induction cuts with
  | nil => rfl
  | cons cut rest ih =>
    cases stop : short cut
    · cases found : rest.find? short with
      | none => simp [follow,issue,stop,ih,found,Receipt.prepend,List.find?,List.cons_append]
      | some denied =>
        simp [follow,issue,stop,ih,found,Receipt.prepend,List.find?,List.takeWhile]
    · simp [follow,issue,stop,List.find?,List.takeWhile,Receipt.stop]

theorem follow_refusal (short : Cut → Bool) (cuts : List Cut) (cut : Cut)
    (denial : cuts.find? short = some cut) (next : Receipt α) :
    follow short cuts next = ⟨cuts.takeWhile (fun cut => !short cut),.error cut⟩ := by
  rw [follow_find,denial]

theorem follow_admission (short : Cut → Bool) (cuts : List Cut)
    (admitted : cuts.find? short = none) (next : Receipt α) :
    follow short cuts next = next.prepend cuts := by
  rw [follow_find,admitted]

end RegexRel.SourceMatch.Trust.ClassLiveReceipt
