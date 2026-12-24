module

public import RegexRel.SourceMatch.Trust.GuardMir

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NestMir10

open RegexRel.SourceMatch.PublicPin (Block Body Bound)

def pinned (first : Nat) : Option Body :=
  Fix04.PublicPin.pinBodies.find? (·.first == first)

theorem pinned_bound {rows : List String} {starts : List Nat} {first : Nat} {b : Body}
    (admitted : GuardMir.check rows starts = true) (mem : first ∈ starts)
    (found : pinned first = some b) : Bound b rows := by
  obtain ⟨other, lookup, bound⟩ := GuardMir.selected admitted mem
  have eq : other = b := Option.some.inj (lookup.symm.trans found)
  exact eq ▸ bound

def readCode (bodies : List Body) (decode : Block → Option α) (first : Nat)
    (signature : String) : Option (List α) := do
  let b ← bodies.find? (·.first == first)
  if b.signature == signature then b.blocks.mapM decode else none

def lookupCode (decode : Block → Option α) (first : Nat) (signature : String) :
    Option (List α) :=
  readCode Fix04.PublicPin.pinBodies decode first signature

theorem selected_code {rows : List String} {starts : List Nat} {first : Nat}
    {decode : Block → Option α} {ops : List α} {signature : String}
    (admitted : GuardMir.check rows starts = true) (mem : first ∈ starts)
    (decoded : lookupCode decode first signature = some ops) :
    ∃ b, pinned first = some b ∧ Bound b rows ∧
      b.signature = signature ∧ b.blocks.mapM decode = some ops := by
  unfold lookupCode readCode at decoded
  change (pinned first >>= fun b =>
    if b.signature == signature then b.blocks.mapM decode else none) = some ops at decoded
  cases lookup : pinned first with
  | none => simp [lookup] at decoded
  | some b =>
    rw [lookup] at decoded
    change (if b.signature == signature then b.blocks.mapM decode else none) = some ops at decoded
    split at decoded
    · rename_i header
      exact ⟨b, rfl, pinned_bound admitted mem lookup, beq_iff_eq.mp header, decoded⟩
    · contradiction

def strip (s head tail : String) : Option String := do
  let ["", rest] := s.splitOn head | none
  let [middle, ""] := rest.splitOn tail | none
  return middle

def jumpLabel (s : String) : Option Nat := do
  let ["", label] := s.splitOn "bb" | none
  label.toNat?

def target (term head tail : String) : Option Nat :=
  (strip term head tail).bind jumpLabel

def go (term : String) : Option Nat := target term "goto -> " ";"

def invoke (term call : String) : Option Nat :=
  target term (call ++ " -> [return: ") ", unwind unreachable];"

def assertSuccess (term test : String) : Option Nat :=
  target term (test ++ " -> [success: ") ", unwind unreachable];"

structure Arms where
  values : List (Nat × Nat)
  other : Nat
  deriving DecidableEq, Repr

def Arms.dest (a : Arms) (value : Nat) : Nat :=
  ((a.values.find? (·.1 == value)).map (·.2)).getD a.other

def switch (term reg : String) : Option Arms := do
  let entries ← strip term ("switchInt(move " ++ reg ++ ") -> [") "];"
  let some other := (entries.splitOn ", ").getLast? | none
  let ["", target] := other.splitOn "otherwise: " | none
  let values ← ((entries.splitOn ", ").dropLast).mapM fun arm => do
    let [value, label] := arm.splitOn ": " | none
    return (← value.toNat?, ← jumpLabel label)
  return ⟨values, ← jumpLabel target⟩

def bit (b : Bool) : Nat := if b then 1 else 0

end RegexRel.SourceMatch.Trust.NestMir10
