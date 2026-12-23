module
public import RegexRel.SourceMatch.Trust.SiteSteps

/-! The storage marker for each vector push carries the initialized count
after the push. Reserving this slot is the only way to reach the writer. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.SiteVectors
open ParserAllocation (Site)
open ClassLiveReceipt (Receipt issue)
open SiteSteps (Env)
open ParserClassTimeline (Cut)
open RecursiveCleanup (Event)
variable {mir : String}

inductive Vector where | sequence | branches deriving DecidableEq, Repr

def Vector.site : Vector → Site
  | .sequence => .concatPush
  | .branches => .alternatePush

def Vector.marker (v : Vector) (n : Nat) : RecursiveCleanup.Event :=
  match v with
  | .sequence => ⟨.transfer,13,⟨.catItems,n⟩⟩
  | .branches => ⟨.transfer,20,⟨.altItems,n⟩⟩

theorem marker_cost (c : Env mir) (v : Vector) (n : Nat) :
    c.cost (v.marker n) = [.parser ⟨v.site,n⟩] := by cases v <;> rfl

def push (c : Env mir) (v : Vector) (xs : List α) (x : α)
    (resume : List α → Receipt β) : Receipt β :=
  issue c.fails (.parser ⟨v.site,xs.length + 1⟩) fun _ => resume (xs ++ [x])

theorem push_exact (c : Env mir) (v : Vector) (xs : List α) (x : α)
    (k : List α → Receipt β) :
    push c v xs x k = c.walk [v.marker (xs.length+1)] (fun _ => k (xs ++ [x])) := by
  rw [Env.walk_exact,List.flatMap_cons,marker_cost]
  rfl

theorem refused (c : Env mir) (v : Vector) (xs : List α) (x : α)
    (short : c.limits v.site ≤ xs.length) (k : List α → Receipt β) :
    push c v xs x k = ⟨[],.error (.parser ⟨v.site,xs.length+1⟩)⟩ := by
  have fail : c.fails (.parser ⟨v.site,xs.length+1⟩) = true :=
    decide_eq_true (Nat.lt_succ_of_le short)
  rw [push,issue,if_pos fail]
  rfl

theorem admitted (c : Env mir) (v : Vector) (xs : List α) (x : α)
    (room : xs.length < c.limits v.site) (k : List α → Receipt β) :
    push c v xs x k =
      (k (xs ++ [x])).prepend [.parser ⟨v.site,xs.length+1⟩] := by
  have ok : c.fails (.parser ⟨v.site,xs.length+1⟩) = false :=
    decide_eq_false (Nat.not_lt.mpr room)
  rw [push,issue,ok]
  rfl

end RegexRel.SourceMatch.Trust.SiteVectors
