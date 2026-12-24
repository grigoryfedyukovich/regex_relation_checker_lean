module
public import RegexRel.SourceMatch.Trust.SizeMir10
public import RegexRel.SourceMatch.Trust.NestingScan
public import RegexRel.SourceMatch.Trust.RepeatGuard10
public import RegexRel.SourceMatch.Trust.BudgetMir10

/-! Reusable admission predicate. A successful image check alone does not
establish any of these facts. This predicate is also exercised on fresh
generated pin tables in the compiler-mutation job. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.GuardAdmission10

open PublicPin (Body)

def checks (bodies : List Body) : List (String × Bool) :=
  [("size", SizeMir10.admit bodies),
   ("nesting", NestingScan.admit bodies),
   ("remaining", BudgetMir10.admit bodies),
   ("repeat", (RepeatGuard10.decodeBodies bodies).isSome)]

def admit (bodies : List Body) : Bool := (checks bodies).all Prod.snd

/-- Common entry to the release decoder and the regenerated-body tests.
The continuation cannot run until every instruction family has passed. -/
def enter {α : Type} (bodies : List Body) (k : admit bodies = true → Option α) : Option α :=
  if h : admit bodies = true then k h else none

theorem reject {α : Type} (bodies : List Body) (k : admit bodies = true → Option α)
    (failed : admit bodies = false) : enter bodies k = none := by
  unfold enter
  exact dite_eq_right (by simp [failed])

theorem components (bodies : List Body) :
    admit bodies = true ↔
      SizeMir10.admit bodies = true ∧ NestingScan.admit bodies = true ∧
      BudgetMir10.admit bodies = true ∧ (RepeatGuard10.decodeBodies bodies).isSome = true := by
  simp [admit, checks, Bool.and_eq_true]

end RegexRel.SourceMatch.Trust.GuardAdmission10
