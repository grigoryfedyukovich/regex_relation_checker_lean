module
public import RegexRel.SourceMatch.Trust.ScopedConcat
@[expose] public section
namespace RegexRel.SourceMatch.Trust.ScopedFrames
open ClassLiveReceipt (Receipt issue follow)
open SiteSteps (Env)
variable {mir : String}

def seed (c : Env mir) (n : Nat) (k : Unit → Receipt α) :=
  issue c.fails (.parser ⟨.alternateSeed,n⟩) k

def arm (c : Env mir) (n : Nat) (k : Unit → Receipt α) :=
  issue c.fails (.parser ⟨.alternatePush,n⟩) k

theorem initial (c : Env mir) (n : Nat) (k : Unit → Receipt α) :
    seed c n k = follow c.fails (c.cost ⟨.transfer,1,⟨.altSeed,n⟩⟩) (k ()) := rfl

theorem arm_write (c : Env mir) (xs : List α) (x : α) (k : List α → Receipt β) :
    arm c (xs.length+1) (fun _ => k (xs ++ [x])) = SiteVectors.push c .branches xs x k := rfl

theorem seed_then_arm (c : Env mir) (n : Nat) (k : Unit → Receipt α)
    (seedFits : 1 ≤ c.limits .alternateSeed) (noRoom : c.limits .alternatePush < n) :
    seed c 1 (fun _ => arm c n k) =
      ⟨[.parser ⟨.alternateSeed,1⟩],.error (.parser ⟨.alternatePush,n⟩)⟩ := by
  simp [seed,arm,issue,Env.fails,ParserClassTimeline.denied,not_lt.mpr seedFits,noRoom,
    Receipt.prepend,Receipt.stop]
end RegexRel.SourceMatch.Trust.ScopedFrames
