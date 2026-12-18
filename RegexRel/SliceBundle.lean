module

public import RegexRel.SliceReplay

@[expose] public section
namespace RegexRel.SliceBundle

open SliceGrammar SliceReplay

structure Input where
  test : String
  close : String
  step : String
  start : String
  accept : String
  replay : String
  deriving DecidableEq

/-- Require the final newline as well as the body. Line numbers are one-based. -/
def segment (lines : List String) (first last : Nat) : String :=
  if last < lines.length then
    String.intercalate "\n" ((lines.drop (first-1)).take (last+1-first)) ++ "\n"
  else ""

def extract (charset nfa : String) : Input :=
  let cs := charset.splitOn "\n"
  let ns := nfa.splitOn "\n"
  ⟨segment cs 100 106, segment ns 118 143, segment ns 73 85,
    segment ns 69 71, segment ns 90 96, segment ns 107 116⟩

def emit (p : Code) : Input :=
  ⟨printCode SliceInterval.grammar p.test, printCode SliceClosure.grammar p.close,
    printCode SliceTransition.grammar p.step, printCode SliceBoundary.startGrammar p.start,
    printCode SliceBoundary.acceptGrammar p.accept, printCode grammar p.replay⟩

def parse (x : Input) : Option Code := do
  let t ← decode SliceInterval.grammar x.test
  let c ← decode SliceClosure.grammar x.close
  let m ← decode SliceTransition.grammar x.step
  let i ← decode SliceBoundary.startGrammar x.start
  let a ← decode SliceBoundary.acceptGrammar x.accept
  let r ← decode grammar x.replay
  return ⟨t,c,m,i,a,r⟩

theorem parse_iff (x : Input) (p : Code) : parse x = some p ↔ x = emit p := by
  constructor
  · intro success
    simp only [parse, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at success
    obtain ⟨t,ht,c,hc,m,hm,i,hi,a,ha,r,hr,rfl⟩ := success
    rw [decode_iff] at ht hc hm hi ha hr
    cases x
    simp_all only [emit]
  · rintro rfl
    simp only [parse, emit, roundtrip, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

def pinned : Input := emit original

/-- A recognized variant is still refused unless every control matches. -/
def load (x : Input) : Option Code := do
  let p ← parse x
  if p = original then some p else none

theorem load_iff (x : Input) (p : Code) :
    load x = some p ↔ x = pinned ∧ p = original := by
  constructor
  · intro h
    simp only [load, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨q,parsed,hq⟩ := h
    split at hq
    · rename_i eq
      subst q
      cases hq
      rw [parse_iff] at parsed
      exact ⟨parsed,rfl⟩
    · cases hq
  · rintro ⟨rfl,rfl⟩
    have h : parse pinned = some original := (parse_iff pinned original).mpr rfl
    simp [load,h]

theorem refused {x : Input} (changed : x ≠ pinned) : load x = none := by
  cases h : load x with
  | none => rfl
  | some p => exact (changed ((load_iff x p).mp h).1).elim

def mutant : Code := { original with replay := (true,true) }

open RustNfaStep.Controls in
theorem flipped_early_return :
    parse (emit mutant) = some mutant ∧ load (emit mutant) = none ∧
    walk original true graph 3 [ascii,snow] [0] = some (false,1) ∧
    walk mutant true graph 3 [ascii,snow] [0] = some (true,1) := by
  have h := (parse_iff (emit mutant) mutant).mpr rfl
  refine ⟨h,?_,?_⟩
  · have diff : mutant ≠ original := by decide
    simp [load,h,diff]
  · decide +kernel

end RegexRel.SliceBundle
