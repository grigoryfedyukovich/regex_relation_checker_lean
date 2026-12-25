module

public import RegexRel.SourceMatch.Trust.BudgetGate11
public import RegexRel.SourceMatch.Trust.RepeatCaller11
public import RegexRel.SourceMatch.Trust.Refusal11

/-! The same admission predicate is applied to regenerated bodies in CI
and to the actual table at the release entry. The decoder additionally
requires each selected body to be bound to the supplied rows. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.CallerAdmission11

open PublicPin (Body)

def checks (bodies : List Body) : List (String × Bool) :=
  [("analyzers", BudgetGate11.admit bodies),
   ("braces", RepeatCaller11.admit bodies),
   ("refusal", Refusal11.admit bodies)]

def admit (bodies : List Body) : Bool := (checks bodies).all Prod.snd

def enter {α : Type} (bodies : List Body) (k : Unit → Option α) : Option α :=
  if admit bodies then k () else none

theorem reject {α : Type} (bodies : List Body) (k : Unit → Option α)
    (failed : admit bodies = false) : enter bodies k = none := by
  simp [enter, failed]

structure Image (rows : List String) where
  admitted : admit Fix04.PublicPin.pinBodies = true
  analyzers : BudgetGate11.Image rows
  braces : RepeatCaller11.Program rows
  refusals : Refusal11.Image rows

def load (rows : List String) : Option (Image rows) := do
  if h : admit Fix04.PublicPin.pinBodies = true then
    return ⟨h, ← BudgetGate11.load rows, ← RepeatCaller11.decode rows, ← Refusal11.load rows⟩
  else none

end RegexRel.SourceMatch.Trust.CallerAdmission11
