module
public import RegexRel.SourceMatch.Trust.JournalStack
@[expose] public section
namespace RegexRel.SourceMatch.Trust.JournalRepeat
open Journal (Receipt Context issue)
open SiteSteps (Env)
open ParserClassTimeline (Cut)
variable {mir : String}

def box (c : Env mir) (stack : List Context) (tree : RustParserRecursive.Parsed)
    (k : RustParserRecursive.Parsed → Receipt α) : Receipt α :=
  issue c.fails stack (.parser ⟨.repeatBox,1⟩) (fun _ => k tree)

theorem stopped (c : Env mir) (stack : List Context) (tree : RustParserRecursive.Parsed)
    (k : RustParserRecursive.Parsed → Receipt α) (no : c.limits .repeatBox = 0) :
    box c stack tree k = ⟨[],.error ⟨.parser ⟨.repeatBox,1⟩,.repeat :: stack⟩⟩ := by
  simp [box,issue,Env.fails,ParserClassTimeline.denied,no,Journal.context]

theorem allowed (c : Env mir) (stack : List Context) (tree : RustParserRecursive.Parsed)
    (k : RustParserRecursive.Parsed → Receipt α) (yes : 0 < c.limits .repeatBox) :
    box c stack tree k = (k tree).prepend [.parser ⟨.repeatBox,1⟩] := by
  have safe : ¬ c.limits .repeatBox < 1 := by omega
  simp [box,issue,Env.fails,ParserClassTimeline.denied,safe]

theorem transfer_exact (c : Env mir) (stack : List Context) (tree : RustParserRecursive.Parsed)
    (k : RustParserRecursive.Parsed → Receipt α) :
    (box c stack tree k).erase =
      c.walk [⟨.transfer,55,⟨.repeatAtom,1⟩⟩] (fun _ => (k tree).erase) := by
  rw [Env.walk_exact,List.flatMap_cons,SiteAtom.atom_transfer]
  unfold box issue
  simp only [List.flatMap_nil,List.append_nil,ClassLiveReceipt.follow,ClassLiveReceipt.issue]
  split <;> rfl
end RegexRel.SourceMatch.Trust.JournalRepeat
