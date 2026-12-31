import RegexRel.OneReader.ClosedDirectoryReplay

/-! Embed a checked, strictly ranked subinterpreter in the recursive
public machine. The embedding carries code and transitions, without
using the subinterpreter as an oracle for first-party calls. -/
namespace RegexRel.OneReader.ClosedRegistry
open ValueMemory ClosedCallbacks
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

variable {C : Type}

def Layout.attach (a : Layout) (site : Nat → C) (i : Nat) (n : String) (vs : List Val)
    (s : Store) : Option (Frame × C) :=
  (a.selected i n vs s).map fun f => (f,site f.callee)

def Layout.programAt (a : Layout) (i : Nat) : Library :=
  if 0 < a.rank i then a.library i else fun _ _ _ => .refuse

structure Embedded (a : Layout) (m : Machine C) (site : Nat → C) : Prop where
  base : ∀ i, m.base (site i) = a.base i
  policy : ∀ i, m.policy (site i) = a.policy i
  child : ∀ i, m.pick (site i) = a.attach site i
  program : ∀ i, m.library (site i) = a.programAt i

namespace Embedded
variable {a : Layout} {m : Machine C} {site : Nat → C} (h : Embedded a m site)
include h

theorem select (i : Nat) (n : String) (vs : List Val) (s : Store) :
    m.select (site i) n vs s = a.attach site i n vs s := by
  unfold Machine.select
  rw [h.policy,h.child]
  by_cases direct : (a.policy i).child n = true
  · rw [if_pos direct]
  · simp [Layout.attach,Layout.selected,direct]

theorem invoke {i d : Nat}
    (prior : ∀ k, a.rank k < a.rank i → m.eval d (site k) = a.world k) :
    m.invoke (m.eval d) (site i) = a.invoke i a.world := by
  funext n vs s
  unfold Machine.invoke Layout.invoke
  rw [h.select]
  unfold Layout.attach
  cases chosen : a.selected i n vs s with
  | none => rfl
  | some f =>
    simp only [Option.map_some,Option.bind_some,Frame.invoke,prior _ (a.selected_spec chosen).2.2]

omit h in
theorem inactive (a : Layout) (i : Nat) (zero : a.rank i = 0) (n : String) (vs : List Val) (s : Store) :
    a.invoke i a.world n vs s = none := by
  unfold Layout.invoke
  cases chosen : a.selected i n vs s with
  | none => rfl
  | some f =>
    have lt := (a.selected_spec chosen).2.2
    rw [zero] at lt
    exact absurd lt (Nat.not_lt_zero _)

/-- Depth is an upper bound on the selected rank. Extra depth cannot
create an additional successful callback at rank zero. -/
theorem eval (d i : Nat) (enough : a.rank i ≤ d) : m.eval d (site i) = a.world i := by
  rw [a.world_unfold i]
  induction d generalizing i with
  | zero =>
    have zero : a.rank i = 0 := Nat.eq_zero_of_le_zero enough
    rw [Machine.eval,h.base,h.policy]
    simp only [Layout.step, Layout.permits,zero, Nat.lt_irrefl,decide_false,Bool.and_false,
      Bool.false_eq_true, ↓reduceIte,inactive a i zero]
  | succ d ih =>
    have inv := h.invoke (i := i) (d := d) (by
      intro k lt
      rw [a.world_unfold k]
      exact ih k (by omega))
    rw [Machine.eval,h.base,h.policy,inv]
    unfold Layout.step
    apply congrArg (fun c => World.mk (a.base i).tagNumber (a.base i).const c)
    funext n vs s
    unfold Machine.wrap Layout.permits Layout.protocol
    rw [h.program,h.policy]
    by_cases pos : 0 < a.rank i
    · simp only [Layout.programAt,if_pos pos,decide_eq_true pos,Bool.and_true]
      rw [scope_answer _ 0 i]
    · have zero : a.rank i = 0 := by omega
      simp only [Layout.programAt,if_neg pos,decide_eq_false pos,Bool.and_false,
        Bool.false_eq_true,↓reduceIte]
      cases wrap : (a.policy i).wrapper n with
      | false => rfl
      | true =>
        have off : (a.policy i).outside n = false := by simp [Policy.outside,Policy.first,wrap]
        simp only [off,Bool.false_eq_true,↓reduceIte,inactive a i zero]
        rfl

end Embedded
end RegexRel.OneReader.ClosedRegistry
