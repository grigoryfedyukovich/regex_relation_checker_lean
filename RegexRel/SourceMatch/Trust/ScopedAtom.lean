module
public import RegexRel.SourceMatch.Trust.ScopedAlt
public import RegexRel.SourceMatch.Trust.ScopedClass

/-! Interpret the marker for the reached character class at its own
cursor. A refused scan suppresses the continuation of its caller. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.ScopedFrames
open SiteSteps (Env)
open ClassLiveReceipt (Receipt follow)
open ParserReleases (Program)
variable {mir : String}

def memberCall (c : Env mir) (prog : Program) (faults : FaultReturn.Image mir)
    (i : Nat) (k : Unit → Receipt α) : Receipt α :=
  (ScopedClass.run c prog faults i).bind (fun _ => k ())

theorem memberCall_exact (c : Env mir) {prog : Program} (dec : ParserReleases.decode mir = some prog)
    (faults : FaultReturn.Image mir) (i : Nat) (k : Unit → Receipt α) :
    memberCall c prog faults i k =
      follow c.fails (c.cost (ParserClassTimeline.classCall i)) (k ()) := by
  rw [memberCall,ScopedClass.run_exact c dec,ClassLiveReceipt.follow_bind]
  simp only [Receipt.bind,Receipt.pure,Receipt.prepend,List.nil_append]

theorem memberCall_stop (c : Env mir) {prog : Program} (dec : ParserReleases.decode mir = some prog)
    (faults : FaultReturn.Image mir) (i : Nat) (k : Unit → Receipt α)
    (op : ParserClassTimeline.Cut)
    (no : (c.cost (ParserClassTimeline.classCall i)).find? c.fails = some op) :
    memberCall c prog faults i k =
      ⟨(c.cost (ParserClassTimeline.classCall i)).takeWhile (fun x => !c.fails x),.error op⟩ :=
  (ScopedClass.first_refusal c dec faults i no).2 (fun _ => k ())
end RegexRel.SourceMatch.Trust.ScopedFrames
