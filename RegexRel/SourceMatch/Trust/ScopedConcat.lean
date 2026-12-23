module
public import RegexRel.SourceMatch.Trust.ScopedRepeat
@[expose] public section
namespace RegexRel.SourceMatch.Trust.ScopedFrames
open ClassLiveReceipt (Receipt issue follow)
open SiteSteps (Env)
variable {mir : String}

def concatSlot (c : Env mir) (n : Nat) (k : Unit → Receipt α) :=
  issue c.fails (.parser ⟨.concatPush,n⟩) k

theorem concatSlot_exact (c : Env mir) (n : Nat) (k : Unit → Receipt α) :
    concatSlot c n k =
      follow c.fails (c.cost ⟨.transfer,13,⟨.catItems,n⟩⟩) (k ()) := rfl

theorem concat_write (c : Env mir) (xs : List α) (x : α) (k : List α → Receipt β) :
    concatSlot c (xs.length+1) (fun _ => k (xs ++ [x])) = SiteVectors.push c .sequence xs x k := rfl

theorem concat_preserves (c : Env mir) (xs : List α) (x : α) (k : List α → Receipt β)
    (room : xs.length < c.limits .concatPush) :
    concatSlot c (xs.length+1) (fun _ => k (xs ++ [x])) =
      (k (xs ++ [x])).prepend [.parser ⟨.concatPush,xs.length+1⟩] :=
  SiteVectors.admitted c .sequence xs x room k

theorem concat_stopped (c : Env mir) (n : Nat) (k : Unit → Receipt α)
    (denial : c.limits .concatPush < n) (next : α → Receipt β) :
    (concatSlot c n k).bind next = ⟨[],.error (.parser ⟨.concatPush,n⟩)⟩ := by
  simp [concatSlot,issue,Env.fails,ParserClassTimeline.denied,denial,Receipt.bind,Receipt.stop]
end RegexRel.SourceMatch.Trust.ScopedFrames
