module

public import RegexRel.MatchGuardedLookup

@[expose] public section
namespace RegexRel.SliceGrammar

abbrev Text := List Char

/-- Every successful parse accounts for the entire consumed prefix, including
whitespace, and every printing parses in front of any continuation. -/
structure Codec (α : Type) where
  emit : α → Text
  read : Text → Option (α × Text)
  law : ∀ input a tail, read input = some (a, tail) ↔ input = emit a ++ tail

def cut (p xs : Text) : Option Text :=
  if xs.take p.length = p then some (xs.drop p.length) else none

theorem cut_iff (p xs rest : Text) : cut p xs = some rest ↔ xs = p ++ rest := by
  constructor
  · unfold cut
    split
    · rename_i h
      intro e
      rw [← Option.some.inj e]
      simpa only [h] using (List.take_append_drop p.length xs).symm
    · simp
  · rintro rfl
    simp [cut]

def frame {α} (pre : String) (c : Codec α) (post : String) : Codec α where
  emit a := pre.toList ++ c.emit a ++ post.toList
  read xs := do
    let ys ← cut pre.toList xs
    let (a,zs) ← c.read ys
    let tail ← cut post.toList zs
    return (a,tail)
  law xs a tail := by
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq, Prod.exists, cut_iff, c.law]
    simp [List.append_assoc]

def pair {α β} (x : Codec α) (y : Codec β) : Codec (α × β) where
  emit a := x.emit a.1 ++ y.emit a.2
  read xs := do
    let (a,ys) ← x.read xs
    let (b,zs) ← y.read ys
    return ((a,b),zs)
  law xs a tail := by
    rcases a with ⟨a,b⟩
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq, Prod.exists, x.law, y.law]
    simp [List.append_assoc]

/-- Two terminal words distinguished by their first character. -/
def branch (a b : Char) (yes no : String) (diff : a ≠ b := by decide) : Codec Bool where
  emit v := if v then a :: yes.toList else b :: no.toList
  read
    | [] => none
    | c :: xs =>
      if c = a then (cut yes.toList xs).map (true, ·)
      else if c = b then (cut no.toList xs).map (false, ·)
      else none
  law xs v tail := by
    cases xs with
    | nil => cases v <;> simp
    | cons c cs =>
      by_cases h : c = a
      · subst c
        cases v <;> simp [diff, Option.map_eq_some_iff, cut_iff]
      · by_cases k : c = b <;> cases v <;>
          simp [h, k, Ne.symm diff, Option.map_eq_some_iff, cut_iff]

def boolean := branch 't' 'f' "rue" "alse"

def printCode {α} (c : Codec α) (a : α) := String.ofList (c.emit a)

def decode {α} (c : Codec α) (s : String) : Option α := do
  let (a,rest) ← c.read s.toList
  if rest.isEmpty then some a else none

theorem decode_iff {α} (c : Codec α) (s : String) (a : α) :
    decode c s = some a ↔ s = printCode c a := by
  simp only [decode, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, c.law]
  constructor
  · rintro ⟨b,r,h,hr⟩
    split at hr
    · rename_i emp
      have nil := List.isEmpty_iff.mp emp
      cases hr
      simpa [printCode, nil] using congrArg String.ofList h
    · contradiction
  · rintro rfl
    exact ⟨a,[],by simp [printCode],rfl⟩

theorem roundtrip {α} (c : Codec α) (a : α) :
    decode c (printCode c a) = some a := (decode_iff _ _ _).mpr rfl

theorem unique {α} (c : Codec α) : Function.Injective (printCode c) := by
  intro x y e
  exact Option.some.inj ((roundtrip c x).symm.trans (e ▸ roundtrip c y))

end RegexRel.SliceGrammar
