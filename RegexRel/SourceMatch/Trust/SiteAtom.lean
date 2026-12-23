module
public import RegexRel.SourceMatch.Trust.SiteSteps

/-! Class markers expand at their entry cursor. A repeat box has a
single payload. Dropping the atom is not another box reservation. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.SiteAtom
open MatchRelB2MirEndpoint (defaultAddress)
open SiteSteps (Env)
open ParserClassTimeline (Cut classCall classCuts)
open ClassLiveReceipt (Receipt follow)
variable {mir : String}

theorem class_marker (c : Env mir) (i : Nat) :
    c.cost (classCall i) =
      classCuts (ClassPublicationTimeline.run c.im defaultAddress c.p c.bytes c.s i) i := rfl

def reserve (c : Env mir) (i : Nat) (k : Unit → Receipt α) : Receipt α :=
  (follow c.fails (c.cost (classCall i)) (.pure ())).bind k

theorem reserve_exact (c : Env mir) (i : Nat) (k : Unit → Receipt α) :
    reserve c i k = c.walk [classCall i] k := rfl

theorem denied (c : Env mir) (i : Nat) (op : Cut)
    (found : (c.cost (classCall i)).find? c.fails = some op) (k : Unit → Receipt α) :
    reserve c i k =
      ⟨(c.cost (classCall i)).takeWhile (fun x => !c.fails x),.error op⟩ := by
  rw [reserve,ClassLiveReceipt.follow_refusal _ _ _ found]
  rfl

theorem atom_transfer (c : Env mir) :
    c.cost ⟨.transfer,55,⟨.repeatAtom,1⟩⟩ = [.parser ⟨.repeatBox,1⟩] := rfl

theorem atom_failure (c : Env mir) :
    c.cost ⟨.drop,60,⟨.repeatAtom,1⟩⟩ = [] := rfl

theorem replacement (c : Env mir) (n : Nat) :
    c.cost ⟨.transfer,67,⟨.classAccumulator,n⟩⟩ = [] ∧
    c.cost ⟨.transfer,71,⟨.classAccumulator,n⟩⟩ = [] := ⟨rfl,rfl⟩

end RegexRel.SourceMatch.Trust.SiteAtom
