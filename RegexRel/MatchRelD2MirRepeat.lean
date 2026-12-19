module

public import RegexRel.MatchRelD2MirRegLeavesRefinement

@[expose] public section
namespace RegexRel.MatchRelD2MirRepeat

open RustResidualAlgebra (Reg)
open MatchRelD2MirRegLeaves (capturedStar capturedAtom captured_star_exact captured_atom_exact)

structure ConstructorCalls where
  concat : List Reg → Reg
  alternate : List Reg → Reg
  star : Reg → Reg
  atom : List Interval → Reg
  cloneReg : Reg → Reg
  epsilon : Reg
  nullValue : Reg

/-- The two list constructors only receive normalized operands. Atom,
    star and value cloning are the remaining residual constructor calls. -/
structure ConstructorExact (ops : ConstructorCalls) : Prop where
  concat : ∀ parts, (∀ key ∈ parts, key.Normal) → ops.concat parts = Reg.mkConcat parts
  alternate : ∀ parts, (∀ key ∈ parts, key.Normal) → ops.alternate parts = Reg.mkAlt parts
  star : ∀ body, body.Normal → ops.star body = Reg.mkStar body
  atom : ∀ intervals, ops.atom intervals = Reg.mkAtom intervals
  cloneReg : ∀ body, ops.cloneReg body = body
  epsilon : ops.epsilon = .eps
  nullValue : ops.nullValue = .null

def modelConstructors : ConstructorCalls :=
  ⟨Reg.mkConcat, Reg.mkAlt, capturedStar, capturedAtom, id, .eps, .null⟩

theorem model_constructors_exact : ConstructorExact modelConstructors :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun body _ => captured_star_exact body,
    captured_atom_exact, fun _ => rfl, rfl, rfl⟩

structure Control where
  reserveExtra : Nat
  requiredStart : Nat
  optionalFromMinimum : Bool
  starWhenUnbounded : Bool
  deriving DecidableEq

/-- The reserve arithmetic models saturating usize addition on a platform
    with the supplied maximum. The two iterators are half-open. -/
def Control.reservation (control : Control) (wordMax lower : Nat) : Nat :=
  min wordMax (lower + control.reserveExtra)

def Control.parts (control : Control) (ops : ConstructorCalls)
    (body : Reg) (lower : Nat) (upper : Option Nat) : List Reg :=
  List.replicate (lower - control.requiredStart) (ops.cloneReg body) ++
    match upper with
    | none => [if control.starWhenUnbounded then ops.star body else body]
    | some limit =>
      List.replicate (limit - (if control.optionalFromMinimum then lower else 0))
        (ops.alternate [ops.epsilon, ops.cloneReg body])

/-- Capacity only selects successful allocation in this executable model.
    The call to the normalized concat sees the exact vector pushed by
    the two source loops. -/
def Control.run (control : Control) (ops : ConstructorCalls) (reserve : Nat → Bool)
    (wordMax : Nat) (body : Reg) (lower : Nat) (upper : Option Nat) : Option Reg :=
  if reserve (control.reservation wordMax lower) then some (ops.concat (control.parts ops body lower upper))
  else none

theorem repeat_parts_exact (control : Control) (start : control.requiredStart = 0)
    (optional : control.optionalFromMinimum = true) (star : control.starWhenUnbounded = true)
    (ops : ConstructorCalls) (correct : ConstructorExact ops) (body : Reg) (normal : body.Normal)
    (lower : Nat) (upper : Option Nat) :
    control.parts ops body lower upper =
      List.replicate lower body ++
        match upper with
        | none => [Reg.mkStar body]
        | some limit => List.replicate (limit - lower) (Reg.mkAlt [.eps, body]) := by
  have alternative : ops.alternate [.eps, body] = Reg.mkAlt [.eps, body] :=
    correct.alternate _ (by simp [normal, Reg.Normal.eps])
  cases upper <;> simp [Control.parts, start, optional, star, correct.cloneReg, correct.epsilon,
    correct.star _ normal, alternative]

theorem repeat_run_exact (control : Control) (start : control.requiredStart = 0)
    (optional : control.optionalFromMinimum = true) (star : control.starWhenUnbounded = true)
    (ops : ConstructorCalls) (correct : ConstructorExact ops) (reserve : Nat → Bool)
    (wordMax : Nat) (body : Reg) (normal : body.Normal) (lower : Nat) (upper : Option Nat) :
    control.run ops reserve wordMax body lower upper =
      if reserve (control.reservation wordMax lower) then some (Reg.expandRepeat body lower upper) else none := by
  have parts := repeat_parts_exact control start optional star ops correct body normal lower upper
  have normalized (key : Reg) (member : key ∈ control.parts ops body lower upper) : key.Normal := by
    rw [parts] at member
    rcases List.mem_append.mp member with before | after
    · exact (List.eq_of_mem_replicate before).symm ▸ normal
    · cases upper with
      | none => exact (List.mem_singleton.mp after).symm ▸ Reg.mkStar_normal normal
      | some maximum => exact (List.eq_of_mem_replicate after).symm ▸
          Reg.mkAlt_normal _ (by simp [Reg.Normal.eps, normal])
  unfold Control.run Reg.expandRepeat
  rw [correct.concat _ normalized, parts]
  cases upper <;> rfl

end RegexRel.MatchRelD2MirRepeat
