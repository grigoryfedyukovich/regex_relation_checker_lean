module

public import RegexRel.SourceMatch.Trust.MirEffect14

/-! A common relational semantics for the typed source-call transfers already
executed by the Stage 14 MIR regions. Operands are evaluated left-to-right;
copies require the type's Copy predicate, moves consume the source slot.
The callee sees only its numbered arguments, together with logical memory.
The sole returned value is installed in a vacant destination. The rules
do not identify logical memory with physical native memory (E9). -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirSourceCall14

open MirFrame14

variable {α : Type} {μ : Type}

inductive OperandRun (copyable : α → Bool) :
    Frame α → Operand → α → Frame α → Prop where
  | copy {f k value} (read : f k = some value) (legal : copyable value = true) :
      OperandRun copyable f (.copy k) value f
  | move {f k value} (read : f k = some value) :
      OperandRun copyable f (.move k) value (put f k none)

theorem fetch_iff (copyable : α → Bool) (f g : Frame α) (operand : Operand) (value : α) :
    fetch copyable f operand = some (value,g) ↔ OperandRun copyable f operand value g := by
  constructor
  · intro done
    cases operand with
    | copy k =>
      obtain ⟨rfl,read,legal⟩ := MirFrame14.copy_preserves done
      exact .copy read legal
    | move k =>
      cases read : f k with
      | none => simp [fetch,read] at done
      | some v =>
        simp [fetch,read] at done
        rcases done with ⟨rfl,rfl⟩
        exact .move read
  · intro ran
    cases ran with
    | copy read legal => simp [fetch,read,legal]
    | move read => simp [fetch,read]

inductive OperandRuns (copyable : α → Bool) :
    Frame α → List Operand → List α → Frame α → Prop where
  | nil (f : Frame α) : OperandRuns copyable f [] [] f
  | cons {f middle after op ops value values}
      (head : OperandRun copyable f op value middle)
      (tail : OperandRuns copyable middle ops values after) :
      OperandRuns copyable f (op::ops) (value::values) after

theorem collect_iff (copyable : α → Bool) (f g : Frame α) (operands : List Operand) (values : List α) :
    collect copyable f operands = some (values,g) ↔
      OperandRuns copyable f operands values g := by
  constructor
  · intro done
    induction operands generalizing f g values with
    | nil =>
      simp [collect] at done
      rcases done with ⟨rfl,rfl⟩
      exact .nil _
    | cons op ops ih =>
      unfold collect at done
      obtain ⟨⟨v,middle⟩,read,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨⟨vs,after⟩,rest,done⟩ := Option.bind_eq_some_iff.mp done
      simp at done
      rcases done with ⟨rfl,rfl⟩
      exact .cons ((fetch_iff _ _ _ _ _).mp read) (ih _ _ _ rest)
  · intro ran
    induction ran with
    | nil => rfl
    | cons head tail ih =>
      simp [collect,(fetch_iff _ _ _ _ _).mpr head,ih]

/-- Calls include logical memory as a parameter. Pure MIR functions are the
unit-memory specialization, not a separate incompatible notion of call. -/
inductive Call (copyable : α → Bool) (callee : μ → Frame α → μ → α → Prop) :
    μ → Frame α → List Operand → Nat → μ → Frame α → Prop where
  | returned {before after f middle ops values dest ret}
      (arguments : OperandRuns copyable f ops values middle)
      (body : callee before (args values) after ret)
      (vacant : middle dest = none) :
      Call copyable callee before f ops dest after (put middle dest (some ret))

abbrev PureCall (copyable : α → Bool) (callee : Frame α → α → Prop)
    (f : Frame α) (ops : List Operand) (dest : Nat) (g : Frame α) : Prop :=
  Call copyable (fun (_ : Unit) f _ v => callee f v) () f ops dest () g

theorem effect_iff (copyable : α → Bool) (exec : μ → Frame α → Option (μ × α))
    (callee : μ → Frame α → μ → α → Prop)
    (realizes : ∀ before f after ret, exec before f = some (after,ret) ↔ callee before f after ret)
    (before after : μ) (f g : Frame α) (ops : List Operand) (dest : Nat) :
    MirEffect14.call copyable exec before f ops dest = some (after,g) ↔
      Call copyable callee before f ops dest after g := by
  constructor
  · intro done
    obtain ⟨values,middle,ret,read,returned,vacant,written,rest⟩ :=
      MirEffect14.call_provenance done
    have eq : g = put middle dest (some ret) := by
      funext j
      by_cases same : j = dest
      · subst j
        simpa using written
      · simpa [put,same] using rest j same
    rw [eq]
    exact .returned ((collect_iff _ _ _ _ _).mp read) ((realizes _ _ _ _).mp returned) vacant
  · intro ran
    cases ran with
    | returned arguments body vacant =>
      simp [MirEffect14.call,(collect_iff _ _ _ _ _).mpr arguments,(realizes _ _ _ _).mpr body,MirFrame14.init,vacant]

theorem pure_iff (copyable : α → Bool) (exec : Frame α → Option α)
    (callee : Frame α → α → Prop)
    (realizes : ∀ f ret, exec f = some ret ↔ callee f ret)
    (f g : Frame α) (ops : List Operand) (dest : Nat) :
    MirFrame14.call copyable exec f ops dest = some g ↔
      PureCall copyable callee f ops dest g := by
  constructor
  · intro done
    obtain ⟨values,middle,ret,read,returned,vacant,written,rest⟩ :=
      MirFrame14.call_provenance done
    have eq : g = put middle dest (some ret) := by
      funext j
      by_cases same : j = dest
      · subst j
        simpa using written
      · simpa [put,same] using rest j same
    rw [eq]
    exact .returned ((collect_iff _ _ _ _ _).mp read) ((realizes _ _).mp returned) vacant
  · intro ran
    cases ran with
    | returned arguments body vacant =>
      simp [MirFrame14.call,(collect_iff _ _ _ _ _).mpr arguments,(realizes _ _).mpr body,MirFrame14.init,vacant]

/-- Scoped source rules can be sound without describing every arbitrary
callee frame. Successful derivations still realize the executable call. -/
theorem effect_sound (copyable : α → Bool) (exec : μ → Frame α → Option (μ × α))
    (callee : μ → Frame α → μ → α → Prop)
    (sound : ∀ before f after ret, callee before f after ret → exec before f = some (after,ret))
    {before after : μ} {f g : Frame α} {ops : List Operand} {dest : Nat}
    (ran : Call copyable callee before f ops dest after g) :
    MirEffect14.call copyable exec before f ops dest = some (after,g) := by
  cases ran with
  | returned arguments body vacant =>
    simp [MirEffect14.call,(collect_iff _ _ _ _ _).mpr arguments,sound _ _ _ _ body,MirFrame14.init,vacant]

theorem pure_sound (copyable : α → Bool) (exec : Frame α → Option α)
    (callee : Frame α → α → Prop)
    (sound : ∀ f ret, callee f ret → exec f = some ret)
    {f g : Frame α} {ops : List Operand} {dest : Nat}
    (ran : PureCall copyable callee f ops dest g) :
    MirFrame14.call copyable exec f ops dest = some g := by
  cases ran with
  | returned arguments body vacant =>
    simp [MirFrame14.call,(collect_iff _ _ _ _ _).mpr arguments,sound _ _ body,MirFrame14.init,vacant]

theorem call_provenance {copyable : α → Bool} {callee : μ → Frame α → μ → α → Prop}
    {before after : μ} {f g : Frame α} {ops : List Operand} {dest : Nat}
    (ran : Call copyable callee before f ops dest after g) :
    ∃ values middle ret, OperandRuns copyable f ops values middle ∧
      callee before (args values) after ret ∧ middle dest = none ∧ g dest = some ret ∧
      (args values) 0 = none ∧
      (∀ j, values.length < j → (args values) j = none) ∧
      ∀ j, j ≠ dest → g j = middle j := by
  cases ran with
  | returned arguments body vacant =>
    exact ⟨_,_,_,arguments,body,vacant,put_same _ _ _,args_return_empty _,
      fun j h => args_scratch_empty _ _ h,fun j h => put_other _ _ _ _ h⟩

theorem effect_deterministic (copyable : α → Bool) (exec : μ → Frame α → Option (μ × α))
    (callee : μ → Frame α → μ → α → Prop)
    (realizes : ∀ before f after ret, exec before f = some (after,ret) ↔ callee before f after ret)
    {before a b : μ} {f g h : Frame α} {ops : List Operand} {dest : Nat}
    (one : Call copyable callee before f ops dest a g)
    (two : Call copyable callee before f ops dest b h) :
    a = b ∧ g = h := by
  have left := (effect_iff copyable exec callee realizes before a f g ops dest).mpr one
  have right := (effect_iff copyable exec callee realizes before b f h ops dest).mpr two
  rw [left] at right
  exact Prod.mk.inj (Option.some.inj right)

theorem effect_refusal_iff (copyable : α → Bool) (exec : μ → Frame α → Option (μ × α))
    (callee : μ → Frame α → μ → α → Prop)
    (realizes : ∀ before f after ret, exec before f = some (after,ret) ↔ callee before f after ret)
    (before : μ) (f : Frame α) (ops : List Operand) (dest : Nat) :
    MirEffect14.call copyable exec before f ops dest = none ↔
      ¬ ∃ after g, Call copyable callee before f ops dest after g := by
  constructor
  · rintro rejected ⟨after,g,ran⟩
    have e := (effect_iff copyable exec callee realizes before after f g ops dest).mpr ran
    simp [rejected] at e
  · intro rejected
    cases e : MirEffect14.call copyable exec before f ops dest with
    | none => rfl
    | some pair =>
      rcases pair with ⟨after,g⟩
      exact False.elim (rejected ⟨after,g,(effect_iff copyable exec callee realizes before after f g ops dest).mp e⟩)

theorem repeated_move_refused (copyable : α → Bool) (f g : Frame α) (slot : Nat) (values : List α) :
    ¬ OperandRuns copyable f [.move slot,.move slot] values g := by
  intro ran
  cases ran with
  | cons first rest =>
    cases first with
    | move read =>
      cases rest with
      | cons second _ =>
        cases second with
        | move readAgain => simp at readAgain

end RegexRel.SourceMatch.Trust.MirSourceCall14
