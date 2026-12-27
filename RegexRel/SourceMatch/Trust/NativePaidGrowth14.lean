module

public import RegexRel.SourceMatch.Trust.NativeGrow14

/-! Budgeted execution of the native interval-vector push service. The policy
charges eight bytes per slot of each accepted new allocation, including spare
slots in that allocation. The budget is cumulative, with no credit for release.
The quote validates the same allocator response as the native push before the
budget check. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativePaidGrowth14

open MirNormalization14 (WordInterval)
open NativeDomain14 (Slot fetch)
open NativeGrow14 (Allocation State)

def allocationBytes (a : Allocation) : Nat := 8 * a.capacity

/-- A successful native push changes capacity exactly when it relocates. -/
def charge (s next : State) : Nat :=
  if next.slot.region.capacity = s.slot.region.capacity then 0
  else 8 * next.slot.region.capacity

/-- Validate the push's read, plan step and target vacancy before offering a price.
This check reads the heap without transplanting or appending bytes. -/
def quote (operands : List Slot) (s : State) : Option Nat := do
  let xs ← fetch s.bytes s.slot
  let _ ← NativeGrow14.planStep operands s.slot s.plan xs.length
  if xs.length < s.slot.region.capacity then return 0
  else
    match s.plan with
    | [] => none
    | a :: _ =>
      if VecPayload14.vacant s.bytes a.data a.capacity then return allocationBytes a
      else none

theorem charge_spare {operands s xs x next}
    (read : fetch s.bytes s.slot = some xs)
    (room : xs.length < s.slot.region.capacity)
    (ran : NativeGrow14.push operands s x = some next) : charge s next = 0 := by
  cases NativeGrow14.push_cases read ran with
  | spare => simp [charge]
  | grow _ _ _ full => omega

theorem charge_grow {operands s xs x next a rest}
    (read : fetch s.bytes s.slot = some xs)
    (full : xs.length = s.slot.region.capacity)
    (plan : s.plan = a :: rest)
    (ran : NativeGrow14.push operands s x = some next) : charge s next = allocationBytes a := by
  cases NativeGrow14.push_cases read ran with
  | spare _ room => omega
  | grow b tail _ _ response valid =>
    obtain ⟨rfl, _⟩ := List.cons.inj (plan.symm.trans response)
    have lt := NativeGrow14.growthCapacity_room s.slot.region.capacity
    have diff : a.capacity ≠ s.slot.region.capacity := by rw [valid.1]; omega
    simp [charge, NativeGrow14.moved, diff, allocationBytes]

/-- Preflight returns a price precisely when the underlying push can execute. -/
theorem quote_eq (operands : List Slot) (s : State) (x : WordInterval) :
    quote operands s = (NativeGrow14.push operands s x).map (charge s) := by
  cases read : fetch s.bytes s.slot with
  | none => simp [quote, NativeGrow14.push, read]
  | some xs =>
    cases scheduled : NativeGrow14.planStep operands s.slot s.plan xs.length with
    | none => simp [quote, NativeGrow14.push, read, scheduled]
    | some target =>
      rcases target with ⟨next, rest⟩
      by_cases room : xs.length < s.slot.region.capacity
      · have ran : NativeGrow14.push operands s x =
            some ⟨NativeMerge14.putEnd s.bytes next.region next.place xs.length x, next, rest⟩ := by
          simp [NativeGrow14.push, read, scheduled, room]
        simp [quote, read, scheduled, room, ran, charge_spare read room ran]
      · have le : xs.length ≤ s.slot.region.capacity := (NativeSet14.read_spec read).2.2.1.1
        have full : xs.length = s.slot.region.capacity := by omega
        cases plan : s.plan with
        | nil => simp [quote, NativeGrow14.push, read, room, plan]
        | cons a tail =>
          cases hole : VecPayload14.vacant s.bytes a.data a.capacity with
          | false => simp [quote, NativeGrow14.push, read, room, plan, hole]
          | true =>
            rw [plan] at scheduled
            have ran : NativeGrow14.push operands s x =
                some ⟨NativeMerge14.putEnd (NativeGrow14.transplant s.bytes s.slot a)
                  next.region next.place xs.length x, next, rest⟩ := by
              simp [NativeGrow14.push, read, scheduled, room, plan, hole]
            simp [quote, read, scheduled, room, plan, hole, ran, charge_grow read full plan ran]

theorem charge_plan {operands s x next}
    (ran : NativeGrow14.push operands s x = some next) :
    ∃ used, s.plan = used ++ next.plan ∧ charge s next = (used.map allocationBytes).sum := by
  obtain ⟨xs, read⟩ := NativeGrow14.push_loaded ran
  cases NativeGrow14.push_cases read ran with
  | spare guard room =>
    exact ⟨[], rfl, by simp [charge]⟩
  | grow a rest guard full response valid _ _ =>
    have lt := NativeGrow14.growthCapacity_room s.slot.region.capacity
    have diff : a.capacity ≠ s.slot.region.capacity := by rw [valid.1]; omega
    exact ⟨[a], response, by simp [charge, NativeGrow14.moved, diff, allocationBytes]⟩

inductive Stop where
  | invalid
  | denied (required : Nat)
  deriving DecidableEq, Repr

/-- The budget check precedes the native push. A rejected step returns no
replacement state and spends no funds. -/
def step (operands : List Slot) (s : State) (funds : Nat) (x : WordInterval) :
    Except Stop (State × Nat) :=
  match quote operands s with
  | none => .error .invalid
  | some cost =>
    if cost ≤ funds then
      match NativeGrow14.push operands s x with
      | some next => .ok (next, funds - cost)
      | none => .error .invalid
    else .error (.denied cost)

theorem step_ok_iff {operands s funds x next left} :
    step operands s funds x = .ok (next, left) ↔
      NativeGrow14.push operands s x = some next ∧
      charge s next ≤ funds ∧ left = funds - charge s next := by
  rw [step, quote_eq operands s x]
  cases ran : NativeGrow14.push operands s x with
  | none => simp
  | some out =>
    by_cases fit : charge s out ≤ funds
    · constructor
      · simp only [Option.map_some, fit, ite_true, Except.ok.injEq, Prod.mk.injEq]
        rintro ⟨rfl, rfl⟩
        exact ⟨rfl, fit, rfl⟩
      · rintro ⟨same, _, leftEq⟩
        cases same
        simp [fit, leftEq]
    · constructor
      · simp [fit]
      · rintro ⟨same, funded, _⟩
        cases same
        exact (fit funded).elim

theorem step_spare {operands s funds xs x next}
    (read : fetch s.bytes s.slot = some xs) (room : xs.length < s.slot.region.capacity)
    (ran : NativeGrow14.push operands s x = some next) :
    step operands s funds x = .ok (next, funds) := by
  apply step_ok_iff.mpr
  simp [ran, charge_spare read room ran]

theorem step_invalid_iff {operands s funds x} :
    step operands s funds x = .error .invalid ↔ NativeGrow14.push operands s x = none := by
  rw [step, quote_eq operands s x]
  cases NativeGrow14.push operands s x with
  | none => simp
  | some out => by_cases fit : charge s out ≤ funds <;> simp [fit]

theorem step_denied_iff {operands s funds x cost} :
    step operands s funds x = .error (.denied cost) ↔
      ∃ next, NativeGrow14.push operands s x = some next ∧
        charge s next = cost ∧ funds < cost := by
  rw [step, quote_eq operands s x]
  cases NativeGrow14.push operands s x with
  | none => simp
  | some out =>
    by_cases fit : charge s out ≤ funds
    · simp [fit]
      omega
    · simp only [Option.map_some, fit, ite_false, Except.error.injEq, Stop.denied.injEq,
        Option.some.injEq]
      constructor
      · intro eq
        exact ⟨out, rfl, eq, by omega⟩
      · rintro ⟨next, rfl, rfl, _⟩
        rfl

/-- An unaffordable step is a valid full-buffer relocation with the indicated
response as the head of the current allocation plan. -/
theorem denied_growth {operands s funds x cost}
    (refused : step operands s funds x = .error (.denied cost)) :
    ∃ xs a rest, fetch s.bytes s.slot = some xs ∧ xs.length = s.slot.region.capacity ∧
      s.plan = a :: rest ∧ cost = allocationBytes a ∧ funds < cost := by
  obtain ⟨next, ran, eq, short⟩ := step_denied_iff.mp refused
  obtain ⟨xs, read⟩ := NativeGrow14.push_loaded ran
  cases NativeGrow14.push_cases read ran with
  | spare guard room =>
    have free := charge_spare read room ran
    omega
  | grow a rest guard full response valid keep hole =>
    exact ⟨xs, a, rest, read, full, response, eq.symm.trans (charge_grow read full response ran), short⟩

/-- A prefix of native pushes whose individual charges all fit at the time
they are incurred. -/
inductive Accounted (operands : List Slot) :
    State → Nat → List WordInterval → State → Nat → Prop
  | nil (s : State) (funds : Nat) : Accounted operands s funds [] s funds
  | cons {s mid out : State} {funds left : Nat} {x : WordInterval} {xs : List WordInterval}
      (ran : NativeGrow14.push operands s x = some mid)
      (fits : charge s mid ≤ funds)
      (tail : Accounted operands mid (funds - charge s mid) xs out left) :
      Accounted operands s funds (x :: xs) out left

theorem Accounted.native {operands s funds xs out left}
    (paid : Accounted operands s funds xs out left) :
    NativeGrow14.fold operands s xs = some out := by
  induction paid with
  | nil => rfl
  | cons ran _ _ ih => simp [NativeGrow14.fold, ran, ih]

theorem Accounted.charges {operands s funds xs out left}
    (paid : Accounted operands s funds xs out left) :
    ∃ used, s.plan = used ++ out.plan ∧ funds = left + (used.map allocationBytes).sum := by
  induction paid with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons ran fits _ ih =>
    obtain ⟨first, one, price⟩ := charge_plan ran
    obtain ⟨later, rest, balance⟩ := ih
    refine ⟨first ++ later, ?_, ?_⟩
    · rw [one, rest, List.append_assoc]
    · simp only [List.map_append, List.sum_append]
      omega

theorem Accounted.valid {operands s funds xs out left initial}
    (paid : Accounted operands s funds xs out left)
    (read : fetch s.bytes s.slot = some initial) (fresh : NativeGrow14.Fresh s) :
    fetch out.bytes out.slot = some (initial ++ xs) ∧ NativeGrow14.Fresh out := by
  refine ⟨NativeGrow14.fold_exact read paid.native, ?_⟩
  induction paid generalizing initial with
  | nil => exact fresh
  | cons ran _ _ ih => exact ih (NativeGrow14.push_exact read ran) (NativeGrow14.push_fresh ran fresh)

structure Result where
  state : State
  remaining : Nat
  accepted : Nat
  stop : Option Stop

/-- The result keeps the state and funds after the accepted prefix, and gives
the reason for stopping at the next input if a push failed. -/
def fold (operands : List Slot) (s : State) (funds : Nat) : List WordInterval → Result
  | [] => ⟨s, funds, 0, none⟩
  | x :: xs =>
    match step operands s funds x with
    | .error stop => ⟨s, funds, 0, some stop⟩
    | .ok (next, left) =>
      let result := fold operands next left xs
      { result with accepted := result.accepted + 1 }

theorem fold_spec (operands : List Slot) (s : State) (funds : Nat) (xs : List WordInterval) :
    let result := fold operands s funds xs
    Accounted operands s funds (xs.take result.accepted) result.state result.remaining ∧
      match result.stop with
      | none => result.accepted = xs.length
      | some stop => ∃ x, xs[result.accepted]? = some x ∧
          step operands result.state result.remaining x = .error stop := by
  induction xs generalizing s funds with
  | nil => exact ⟨.nil _ _, rfl⟩
  | cons x xs ih =>
    cases stepped : step operands s funds x with
    | error stop =>
      exact ⟨by simpa [fold, stepped] using Accounted.nil (operands := operands) s funds,
        by simp [fold, stepped]⟩
    | ok output =>
      rcases output with ⟨next, left⟩
      obtain ⟨ran, fits, rfl⟩ := step_ok_iff.mp stepped
      obtain ⟨account, ending⟩ := ih next (funds - charge s next)
      constructor
      · simpa [fold, stepped] using Accounted.cons ran fits account
      · simp only [fold, stepped]
        cases h : (fold operands next (funds - charge s next) xs).stop with
        | none =>
          simpa [h, List.length_cons] using ending
        | some reason =>
          simpa [h] using ending

theorem fold_success {operands s funds xs}
    (complete : (fold operands s funds xs).stop = none) :
    NativeGrow14.fold operands s xs = some (fold operands s funds xs).state := by
  obtain ⟨paid, ending⟩ := fold_spec operands s funds xs
  have count : (fold operands s funds xs).accepted = xs.length := by simpa [complete] using ending
  simpa [count] using paid.native

theorem fold_preserves (operands : List Slot) (s : State) (funds : Nat) (xs initial : List WordInterval)
    (read : fetch s.bytes s.slot = some initial) (fresh : NativeGrow14.Fresh s) :
    let result := fold operands s funds xs
    fetch result.state.bytes result.state.slot = some (initial ++ xs.take result.accepted) ∧
      NativeGrow14.Fresh result.state ∧ result.remaining ≤ funds := by
  have paid := (fold_spec operands s funds xs).1
  obtain ⟨contents, reserved⟩ := paid.valid read fresh
  obtain ⟨used, _, balance⟩ := paid.charges
  exact ⟨contents, reserved, by omega⟩

theorem fold_denied {operands s funds xs cost}
    (refused : (fold operands s funds xs).stop = some (.denied cost)) :
    let result := fold operands s funds xs
    ∃ x loaded a rest, xs[result.accepted]? = some x ∧
      fetch result.state.bytes result.state.slot = some loaded ∧
      loaded.length = result.state.slot.region.capacity ∧
      result.state.plan = a :: rest ∧ cost = allocationBytes a ∧ result.remaining < cost := by
  have ending := (fold_spec operands s funds xs).2
  rw [refused] at ending
  obtain ⟨x, item, stopped⟩ := ending
  obtain ⟨loaded, a, rest, read, full, response, eq, short⟩ := denied_growth stopped
  exact ⟨x, loaded, a, rest, item, read, full, response, eq, short⟩

end RegexRel.SourceMatch.Trust.NativePaidGrowth14
