module

public import RegexRel.SliceInterval
public import RegexRel.MatchTransitionScan

@[expose] public section
namespace RegexRel.SliceMark

open SliceGrammar MatchTransitionScan

abbrev Program := Bool × Bool

/-- A checked read of the bit for the target, a conditional store and a push.
The two bits encode the negation of the guard and the stored literal. -/
def grammar (cell vec idx pad : String) : Codec Program :=
  pair (frame "" (branch '!' '(' cell (cell ++ ")"))
    (" {\n" ++ pad ++ "    " ++ cell ++ " = "))
    (frame "" boolean (";\n" ++ pad ++ "    " ++ vec ++ ".push(" ++ idx ++ ");\n" ++ pad ++ "}"))

def original : Program := (true,true)

def execute (p : Program) (slots i : Nat) (s : Scan) : Option Scan := do
  let marks := s.seen.toArray
  let stack := s.hits.toArray
  let old ← marks[i]?
  if (if p.1 then !old else old) then
    if stack.size < slots then
      let updated := marks.setIfInBounds i p.2
      return ⟨updated.toList, (stack.push i).toList⟩
    else none
  else return s

theorem refines (slots i : Nat) (s : Scan) :
    execute original slots i s = pushFresh slots i s := by
  simp only [execute, original, List.getElem?_toArray, pushFresh]
  cases s.seen[i]? with
  | none => rfl
  | some b => cases b <;> simp

theorem postcondition {slots i s t} (ran : execute original slots i s = some t) :
    t.seen[i]? = some true ∧ t.seen.length = s.seen.length ∧
    (∀ j, i ≠ j → t.seen[j]? = s.seen[j]?) ∧
    ((s.seen[i]? = some true ∧ t.hits = s.hits) ∨
      (s.seen[i]? = some false ∧ s.hits.length < slots ∧ t.hits = s.hits ++ [i])) := by
  rw [refines, pushFresh] at ran
  obtain ⟨old,read,after⟩ := Option.bind_eq_some_iff.mp ran
  have bound := (List.getElem?_eq_some_iff.mp read).choose
  cases old with
  | true =>
    simp only [↓reduceIte, Option.some.injEq] at after
    subst t
    simp [read]
  | false =>
    by_cases fits : s.hits.length < slots
    · simp [fits] at after
      subst t
      simp [List.getElem?_set, bound, fits]
      grind
    · simp [fits] at after

theorem repeated {slots i s t} (ran : execute original slots i s = some t) :
    execute original 0 i t = some t := by
  rw [refines, pushFresh, (postcondition ran).1]
  rfl

theorem missing {slots i s} (absent : s.seen.length ≤ i) :
    execute original slots i s = none := by
  rw [refines, pushFresh, List.getElem?_eq_none absent]
  rfl

end RegexRel.SliceMark
