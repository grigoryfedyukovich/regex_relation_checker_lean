module
public import RegexRel.SourceMatch.Trust.LiveClassBoundary
public import RegexRel.SourceMatch.Trust.ScopedProjection

/-! The single-pass parser keeps the scalar cursor of each entered class even
if a later reservation fails. The journal retains its full failure stack. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.Live
open ParserClassTimeline (Cut)
open NestedFrames (Attempt)
open RustAstAdapter (Expr)
variable {mir : String}

abbrev Stack := List Journal.Context

structure Step (α : Type) where
  journal : Journal.Receipt α
  reads : List Nat

def Step.pure (x : α) : Step α := ⟨.pure x, []⟩

def Step.lift (r : Journal.Receipt α) : Step α := ⟨r, []⟩

def Step.bind (r : Step α) (k : α → Step β) : Step β :=
  match r.journal.output with
  | .error f => ⟨⟨r.journal.admitted, .error f⟩, r.reads⟩
  | .ok x =>
    let next := k x
    ⟨next.journal.prepend r.journal.admitted, r.reads ++ next.reads⟩

def Step.issue (fails : Cut → Bool) (parents : Stack) (op : Cut) (k : Unit → Step α) : Step α :=
  if fails op then ⟨⟨[], .error ⟨op, Journal.context op :: parents⟩⟩, []⟩
  else
    let next := k ()
    ⟨next.journal.prepend [op], next.reads⟩

def Step.erase (r : Step α) : ClassLiveReceipt.Receipt α := r.journal.erase

theorem Step.erase_pure (x : α) :
    (Step.pure x).erase = ClassLiveReceipt.Receipt.pure x := rfl

theorem Step.erase_lift (r : Journal.Receipt α) : (Step.lift r).erase = r.erase := rfl

theorem Step.erase_bind (r : Step α) (k : α → Step β) :
    (r.bind k).erase = r.erase.bind (fun x => (k x).erase) := by
  rcases r with ⟨⟨paid, f|x⟩, reads⟩ <;> rfl

theorem Step.erase_issue (fails : Cut → Bool) (parents : Stack) (op : Cut)
    (k : Unit → Step α) :
    (Step.issue fails parents op k).erase =
      ClassLiveReceipt.issue fails op (fun x => (k x).erase) := by
  unfold Step.issue ClassLiveReceipt.issue
  split <;> rfl

abbrev Leaf := Stack → Nat → Step Attempt
abbrev Cat := Stack → Nat → Nat → List Expr → Step Attempt
abbrev More := Stack → Nat → Nat → Expr → List Expr → Step Attempt

def native (c : ScopedFrames.Context mir) (n : Nat) : NestedFrames.Layer :=
  NativeVectorFrames.layer c.program c.image c.p c.s
    (ScopedProjection.handler c.program c.image c.im c.p c.s) n

def timeline (c : ScopedFrames.Context mir) (n : Nat) : RecursiveCleanup.Layer :=
  ScopedProjection.source c.im c.p c.s n

def spec (c : ScopedFrames.Context mir) (events : List RecursiveCleanup.Event) (out : Attempt) :
    ClassLiveReceipt.Receipt Attempt :=
  ClassLiveReceipt.follow c.fails (events.flatMap c.cost) (.pure out)

def LeafOK (c : ScopedFrames.Context mir) (n : Nat) (leaf : Leaf) : Prop :=
  ∀ stack i, (leaf stack i).erase = spec c ((timeline c n).leaf i).events ((native c n).leaf i)

def CatOK (c : ScopedFrames.Context mir) (n : Nat) (cat : Cat) : Prop :=
  ∀ stack call i parts, (cat stack call i parts).erase =
    spec c ((timeline c n).cat i parts.length).events ((native c n).cat call i parts)

def MoreOK (c : ScopedFrames.Context mir) (n : Nat) (more : More) : Prop :=
  ∀ stack call i x parts, (more stack call i x parts).erase =
    spec c ((timeline c n).branches i (parts.length + 1)).events ((native c n).branches call i x parts)

def AltOK (c : ScopedFrames.Context mir) (n : Nat) (alt : Leaf) : Prop :=
  ∀ stack i, (alt stack i).erase = spec c ((timeline c n).alt i).events ((native c n).alt i)

end RegexRel.SourceMatch.Trust.Live
