module

public import RegexRel.MatchRelD2MirRepeatCaptured

@[expose] public section
namespace RegexRel.MatchRelD2MirRepeat

open RustResidualAlgebra (Reg)
open MatchRelD2MirRepeatCaptured (captured captured_reservation captured_shape reserveChanged
  requiredChanged optionalChanged tailChanged)

theorem captured_repeat_exact (ops : ConstructorCalls) (correct : ConstructorExact ops)
    (reserve : Nat → Bool) (wordMax : Nat) (body : Reg) (normal : body.Normal)
    (lower : Nat) (upper : Option Nat) :
    captured.run ops reserve wordMax body lower upper =
      if reserve (min wordMax (lower + 1)) then some (Reg.expandRepeat body lower upper) else none := by
  rw [repeat_run_exact captured captured_shape.1 captured_shape.2.1 captured_shape.2.2
    ops correct reserve wordMax body normal lower upper, captured_reservation]

theorem reservation_at_word_max (wordMax : Nat) :
    captured.reservation wordMax wordMax = wordMax := by
  rw [captured_reservation, Nat.min_eq_left (by omega)]

theorem captured_reversed_bounds (ops : ConstructorCalls) (correct : ConstructorExact ops)
    (wordMax : Nat) (body : Reg) (normal : body.Normal) (lower upper : Nat)
    (reversed : upper ≤ lower) :
    captured.run ops (fun _ => true) wordMax body lower (some upper) =
      some (Reg.mkConcat (List.replicate lower body)) := by
  rw [captured_repeat_exact ops correct _ wordMax body normal]
  simp [Reg.expandRepeat, Nat.sub_eq_zero_of_le reversed]

/-- Each admitted edit changes an allocation request, concrete vector
    length or the unbounded continuation. -/
theorem captured_repeat_mutations :
    let body : Reg := .atom [⟨97, 97⟩]
    let reserve := fun count => decide (count ≤ 2)
    captured.run modelConstructors reserve 64 body 2 (some 2) = none ∧
      (reserveChanged.run modelConstructors reserve 64 body 2 (some 2)).isSome = true ∧
      (captured.parts modelConstructors body 2 (some 3)).length = 3 ∧
      (requiredChanged.parts modelConstructors body 2 (some 3)).length = 2 ∧
      (optionalChanged.parts modelConstructors body 2 (some 3)).length = 5 ∧
      captured.run modelConstructors reserve 64 body 0 none = some (.star body) ∧
      tailChanged.run modelConstructors reserve 64 body 0 none = some body := by
  decide +kernel

end RegexRel.MatchRelD2MirRepeat
