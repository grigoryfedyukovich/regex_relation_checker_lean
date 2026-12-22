module

public import RegexRel.SourceMatch.ArgvSyntax

/-! Decimal readers for the pinned 64-bit CLI. The signed option is read
as i64 before Clap applies its i32 range. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.ClapNumber

inductive Reader where
  | unsigned64
  | signed32
  deriving DecidableEq, Repr

inductive Error where
  | empty
  | digit
  | above
  | below
  | range (value : Int)
  deriving DecidableEq, Repr

def Error.message : Error → String
  | .empty => "cannot parse integer from empty string"
  | .digit => "invalid digit found in string"
  | .above => "number too large to fit in target type"
  | .below => "number too small to fit in target type"
  | .range value => toString value ++ " is not in -2147483648..=2147483647"

def magnitude (limit : Nat) (overflow : Error) (value : Nat) :
    List Char → Except Error Nat
  | [] => .ok value
  | c :: rest =>
    if '0' ≤ c && c ≤ '9' then
      let next := 10 * value + (c.toNat - '0'.toNat)
      if next ≤ limit then magnitude limit overflow next rest else .error overflow
    else .error .digit

theorem magnitude_bounded {limit value final : Nat} {overflow : Error} {digits : List Char}
    (start : value ≤ limit) (read : magnitude limit overflow value digits = .ok final) :
    final ≤ limit := by
  induction digits generalizing value with
  | nil =>
    have eq := Except.ok.inj read
    exact eq ▸ start
  | cons c rest ih =>
    unfold magnitude at read
    split at read
    · dsimp only at read
      split at read
      · exact ih (by assumption) read
      · contradiction
    · contradiction

def digitValue (limit : Nat) (overflow : Error) (digits : List Char) : Except Error Nat :=
  if digits.isEmpty then .error .digit else magnitude limit overflow 0 digits

def read (reader : Reader) (text : String) : Except Error Int :=
  let chars := text.toList
  if chars.isEmpty then .error .empty else
    let signed := reader == .signed32
    let negative := signed && chars.head? == some '-'
    let digits := if negative || chars.head? == some '+' then chars.drop 1 else chars
    let limit := if negative then 9223372036854775808
      else if signed then 9223372036854775807 else 18446744073709551615
    match digitValue limit (if negative then .below else .above) digits with
    | .error error => .error error
    | .ok n =>
      let value := if negative then -(Int.ofNat n) else Int.ofNat n
      if signed then
        if -2147483648 ≤ value ∧ value ≤ 2147483647 then .ok value else .error (.range value)
      else .ok value

theorem signed_bounded {text : String} {value : Int} (h : read .signed32 text = .ok value) :
    -2147483648 ≤ value ∧ value ≤ 2147483647 := by
  unfold read at h
  dsimp only at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · simp only [show (Reader.signed32 == Reader.signed32) = true from rfl, ite_true] at h
      split at h <;> split at h
      all_goals first | contradiction | exact Except.ok.inj h ▸ (by assumption)

end RegexRel.SourceRelation.Checked.ClapNumber
