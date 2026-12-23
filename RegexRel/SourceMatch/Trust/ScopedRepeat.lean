module
public import RegexRel.SourceMatch.Trust.SiteGrammar

/-! The repeat owner is transferred only when the box reservation succeeds. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.ScopedFrames
open ClassLiveReceipt (Receipt issue follow)
open SiteSteps (Env)
variable {mir : String}

def repeatBox (c : Env mir) (k : Unit → Receipt α) :=
  issue c.fails (.parser ⟨.repeatBox,1⟩) k

theorem repeatBox_exact (c : Env mir) (k : Unit → Receipt α) :
    repeatBox c k =
      follow c.fails (c.cost ⟨.transfer,55,⟨.repeatAtom,1⟩⟩) (k ()) := rfl

theorem repeatBox_failed (c : Env mir) (k : Unit → Receipt α) (noneLeft : c.limits .repeatBox = 0) :
    repeatBox c k = ⟨[],.error (.parser ⟨.repeatBox,1⟩)⟩ := by
  simp [repeatBox,issue,Env.fails,ParserClassTimeline.denied,noneLeft,Receipt.stop]

theorem repeatBox_paid (c : Env mir) (k : Unit → Receipt α) (room : 0 < c.limits .repeatBox) :
    repeatBox c k = (k ()).prepend [.parser ⟨.repeatBox,1⟩] := by
  have fit : ¬ c.limits .repeatBox < 1 := by omega
  simp [repeatBox,issue,Env.fails,ParserClassTimeline.denied,fit]
end RegexRel.SourceMatch.Trust.ScopedFrames
