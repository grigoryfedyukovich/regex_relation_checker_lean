module
public import RegexRel.SourceMatch.Trust.JournalClass
public import RegexRel.SourceMatch.Trust.JournalRepeat
public import RegexRel.SourceMatch.Trust.JournalVectors

/-! Route class markers through the class reservation context. The
ordinary branch handles a transfer and all allocation-free returns. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.JournalAtom
open Journal (Receipt Context walk)
open RecursiveCleanup (Event)
open SiteSteps (Env)
variable {mir : String}

def charge (c : Env mir) (parents : List Context) (event : RecursiveCleanup.Event) (k : Unit → Receipt α) :=
  match event with
  | ⟨.pop,16,⟨.classPublished,i⟩⟩ => JournalClass.enter c parents i k
  | e => walk c.fails parents (c.cost e) k

theorem charge_exact (c : Env mir) (parents : List Context) (event : RecursiveCleanup.Event)
    (k : Unit → Receipt α) :
    (charge c parents event k).erase = ClassLiveReceipt.follow c.fails (c.cost event) (k ()).erase := by
  unfold charge
  split
  · exact Journal.erase_walk _ _ _ _
  · exact Journal.erase_walk _ _ _ _

theorem local_error (c : Env mir) (parents : List Context) (k : Unit → Receipt α) :
    charge c parents ⟨.drop,60,⟨.repeatAtom,1⟩⟩ k = k () := rfl

theorem ignores_ownership_transfers (c : Env mir) (parents : List Context) (n : Nat)
    (k : Unit → Receipt α) :
    charge c parents ⟨.transfer,67,⟨.classAccumulator,n⟩⟩ k = k () ∧
    charge c parents ⟨.transfer,71,⟨.classAccumulator,n⟩⟩ k = k () := ⟨rfl,rfl⟩
end RegexRel.SourceMatch.Trust.JournalAtom
