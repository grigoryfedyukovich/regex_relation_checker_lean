module

public import RegexRel.AnalysisPoll

@[expose] public section
namespace RegexRel.AnalysisAttempt

open AnalysisPoll

inductive Event where
  | poll | chargeMove | step | contains | size | insert | advance
  deriving DecidableEq

inductive Outcome where
  | timedOut | atCapacity | proceed
  deriving DecidableEq

structure Attempt where
  outcome : Outcome
  generated : Nat
  events : List Event
  deriving DecidableEq

/-- The observation argument describes the result of the membership lookup
if reached. The event list records which operations were actually requested. -/
def attempt (p : Controls) (now d n cap generated : Nat) (known : Bool) : Attempt :=
  if late p now d then ⟨.timedOut,generated,[.poll]⟩
  else
    let cost := charge p generated
    let log : List Event := [.poll,.chargeMove,.step,.contains]
    if enter p known then
      if full p n cap then ⟨.atCapacity,cost,log ++ [.size]⟩
      else ⟨.proceed,cost,log ++ [.size,.insert,.advance]⟩
    else ⟨.proceed,cost,log ++ [.advance]⟩

theorem timeout (now d n cap g : Nat) (known : Bool) (h : d ≤ now) :
    attempt original now d n cap g known = ⟨.timedOut,g,[.poll]⟩ := by
  simp [attempt, late, original, h, ge_iff_le]

theorem repeated (now d n cap g : Nat) (live : now < d) :
    attempt original now d n cap g true =
      ⟨.proceed,g+1,[.poll,.chargeMove,.step,.contains,.advance]⟩ := by
  simp [attempt, late, enter, charge, original, ge_iff_le, Nat.not_le.mpr live]

theorem limit (now d n cap g : Nat) (live : now < d) (over : cap ≤ n) :
    attempt original now d n cap g false =
      ⟨.atCapacity,g+1,[.poll,.chargeMove,.step,.contains,.size]⟩ := by
  simp [attempt, late, enter, full, charge, original, ge_iff_le, Nat.not_le.mpr live, over]

theorem fresh (now d n cap g : Nat) (live : now < d) (room : n < cap) :
    attempt original now d n cap g false =
      ⟨.proceed,g+1,[.poll,.chargeMove,.step,.contains,.size,.insert,.advance]⟩ := by
  simp [attempt, late, enter, full, charge, original, ge_iff_le, Nat.not_le.mpr live,
    Nat.not_le.mpr room]

theorem stop_iff (now d n cap g : Nat) (known : Bool) :
    let a := attempt original now d n cap g known
    (a.outcome = .timedOut ↔ d ≤ now) ∧
    (a.outcome = .atCapacity ↔ now < d ∧ known = false ∧ cap ≤ n) ∧
    (a.outcome = .proceed ↔ now < d ∧ (known = true ∨ n < cap)) ∧
    (a.generated = g + a.events.count .chargeMove) := by
  by_cases h : d ≤ now
  · simp [timeout _ _ _ _ _ _ h, h, Nat.not_lt.mpr h]
  have live := Nat.lt_of_not_ge h
  cases known with
  | true => simp [repeated _ _ _ _ _ live, live, h]
  | false =>
    by_cases over : cap ≤ n
    · simp [limit _ _ _ _ _ live over, live, h, over, Nat.not_lt.mpr over]
    · have room := Nat.lt_of_not_ge over
      simp [fresh _ _ _ _ _ live room, live, h, over, room]

end RegexRel.AnalysisAttempt
