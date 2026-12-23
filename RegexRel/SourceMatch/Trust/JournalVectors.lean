module
public import RegexRel.SourceMatch.Trust.JournalStack
@[expose] public section
namespace RegexRel.SourceMatch.Trust.JournalVectors
open Journal (Receipt Context issue)
open ParserClassTimeline (Cut denied)
open SiteSteps (Env)
open SiteVectors (Vector)
variable {mir : String}

def store (c : Env mir) (stack : List Context) (v : Vector)
    (xs : List α) (x : α) (k : List α → Receipt β) : Receipt β :=
  issue c.fails stack (.parser ⟨v.site,xs.length + 1⟩) fun _ => k (xs ++ [x])

theorem erased (c : Env mir) (stack : List Context) (v : Vector) (xs : List α) (x : α)
    (k : List α → Receipt β) :
    (store c stack v xs x k).erase = SiteVectors.push c v xs x (fun ys => (k ys).erase) := by
  unfold store issue SiteVectors.push ClassLiveReceipt.issue
  split <;> rfl

theorem original_prefix (c : Env mir) (stack : List Context) (v : Vector)
    (xs : List α) (x : α) (k : List α → Receipt β)
    (short : c.limits v.site ≤ xs.length) :
    let cut := Cut.parser ⟨v.site,xs.length+1⟩
    store c stack v xs x k = ⟨[],.error ⟨cut,Journal.context cut :: stack⟩⟩ := by
  have h : c.fails (.parser ⟨v.site,xs.length+1⟩) = true :=
    decide_eq_true (Nat.lt_succ_of_le short)
  rw [store,issue,if_pos h]

theorem paid (c : Env mir) (stack : List Context) (v : Vector)
    (xs : List α) (x : α) (k : List α → Receipt β)
    (fits : xs.length < c.limits v.site) :
    store c stack v xs x k = (k (xs ++ [x])).prepend [.parser ⟨v.site,xs.length+1⟩] := by
  have ok : c.fails (.parser ⟨v.site,xs.length+1⟩) = false :=
    decide_eq_false (Nat.not_lt.mpr fits)
  simp [store,issue,ok]
end RegexRel.SourceMatch.Trust.JournalVectors
