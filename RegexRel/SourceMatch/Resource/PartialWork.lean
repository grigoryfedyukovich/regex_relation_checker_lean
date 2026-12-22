module

public import RegexRel.MatchRelD3MirRawInspect

/-! Up-front work reservations for the interpreted Antimirov worker.
Each charge names the next operation. Units are logical service operations. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.PartialWork

inductive Stage where
  | outerLookup
  | outerProbe
  | outerEquality
  | stateRead
  | termCall
  | memoProbe
  | memoEquality
  | rawBranch
  | rawConstructor
  | memoInsert
  | group
  | planRecord
  | flatten
  | ownerProfile
  | intern
  | internProbe
  | internEquality
  | internInsert
  | edgeInsert
  deriving DecidableEq, Repr

structure Cut where
  attempt : Nat
  stage : Stage
  needed : Nat
  deriving DecidableEq, Repr

abbrev Meter (α : Type) := Option Nat → Nat → Except Cut (α × Nat)

instance : Monad Meter where
  pure x := fun _ paid => .ok (x,paid)
  bind left right := fun limit paid => do
    let (x,newPaid) ← left limit paid
    right x limit newPaid

def Room (limit : Option Nat) (needed : Nat) : Prop :=
  match limit with
  | none => True
  | some cap => needed ≤ cap

instance (limit : Option Nat) (needed : Nat) : Decidable (Room limit needed) := by
  unfold Room
  split <;> infer_instance

def charge (attempt : Nat) (stage : Stage) : Meter Unit :=
  fun limit paid =>
    if Room limit (paid + 1) then .ok ((),paid + 1) else .error ⟨attempt,stage,paid + 1⟩

def HasCost (run : Meter α) (x : α) (cost : Nat) : Prop :=
  ∀ limit paid result, Room limit paid →
    (run limit paid = .ok result ↔ result = (x,paid + cost) ∧ Room limit (paid + cost))

theorem Room.mono {limit : Option Nat} {x y : Nat} (h : x ≤ y) :
    Room limit y → Room limit x := by
  cases limit
  · simp [Room]
  · exact h.trans

theorem HasCost.pure (x : α) : HasCost (pure x) x 0 := by
  intro limit paid result room
  change Except.ok (ε := Cut) (x,paid) = .ok result ↔ _
  simp [eq_comm,room]

theorem HasCost.charge (attempt : Nat) (stage : Stage) :
    HasCost (PartialWork.charge attempt stage) () 1 := by
  intro limit paid result _
  by_cases fits : Room limit (paid + 1) <;> simp [PartialWork.charge,fits,eq_comm]

theorem HasCost.bind {left : Meter α} {right : α → Meter β}
    {x : α} {y : β} {a b : Nat} (first : HasCost left x a) (next : HasCost (right x) y b) :
    HasCost (left >>= right) y (a + b) := by
  intro limit paid result room
  change (left limit paid >>= fun (p,n) => right p limit n) = _ ↔ _
  cases ran : left limit paid with
  | error cut =>
    have denied : ¬ Room limit (paid + a) := by
      intro h
      have ok := (first limit paid (x,paid + a) room).mpr ⟨rfl,h⟩
      rw [ran] at ok
      cases ok
    simp only [Bind.bind,Except.bind,reduceCtorEq,false_iff]
    intro h
    exact denied (Room.mono (by omega) h.2)
  | ok p =>
    obtain ⟨rfl,mid⟩ := (first limit paid p room).mp ran
    simpa only [Bind.bind,Except.bind,Nat.add_assoc] using next limit (paid + a) result mid

theorem HasCost.then {left : Meter α} {right : α → Meter β}
    {x : α} {y : β} (first : ∃ a, HasCost left x a)
    (next : ∃ b, HasCost (right x) y b) :
    ∃ cost, HasCost (left >>= right) y cost := by
  obtain ⟨a,ha⟩ := first
  obtain ⟨b,hb⟩ := next
  exact ⟨a + b,ha.bind hb⟩

theorem HasCost.run_iff {run : Meter α} {x : α} {cost : Nat} (priced : HasCost run x cost)
    (limit : Option Nat) (result : α × Nat) :
    run limit 0 = .ok result ↔ result = (x,cost) ∧ Room limit cost := by
  have zero : Room limit 0 := by cases limit <;> simp [Room]
  simpa using priced limit 0 result zero

end RegexRel.SourceMatch.Resource.PartialWork
