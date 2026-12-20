module

public import RegexRel.SourceMatch.ParseMachine

/-!
# Character classes and decimal repetition loops

A class iteration advances past a complete item. Decimal scanning performs
two distinct checked operations and consumes no overflowing digit.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Parse

open MatchRelB2MirClassCaptured (captured)
open MatchRelB2MirSafety (wordLimit)
open RustParserStream (peek peekN sourceSpan)
open RustParserClass (ClassWalk readItem item_progress)
open RegexSourceLanguage (Policy)
open ParserSites (Result bad itemAt incomplete)

def rangeTest (s : String) (pos : BitVec 64) : Bool :=
  match atWord s pos with
  | none => false
  | some first =>
    if first.character = '-' then
      match atWord s (pos + 1) with
      | none => false
      | some next => next.character != ']'
    else false

theorem range_test {s : String} {i : Nat} (h : Ready s) (pos : i ≤ s.toList.length) :
    rangeTest s (.ofNat 64 i) = captured.rangeLook s i := by
  rw [rangeTest, lookup _ _ (position s i h.index pos).1, peek_n_one s i h.index pos,
    MatchRelB2MirClass.ClassPlan.rangeLook]
  cases peek s i with
  | none => rfl
  | some first =>
    have dash : captured.rangeMark = '-' := rfl
    rw [dash]
    cases peekN s i 1 <;> by_cases hit : first.character = '-' <;> simp [hit]

theorem hyphen_guard {s : String} {i : Nat} (test : captured.rangeLook s i = true) :
    RustParserRecursive.nextChar s i = some '-' ∧ i + 2 ≤ s.toList.length := by
  rw [MatchRelB2MirClass.ClassPlan.rangeLook] at test
  cases first : peek s i with
  | none => simp [first] at test
  | some entry =>
    cases next : peekN s i 1 with
    | none => simp [first, next] at test
    | some other =>
      simp [first, next] at test
      have dash : captured.rangeMark = '-' := rfl
      exact ⟨by rw [RustParserRecursive.nextChar, first]; exact congrArg some (test.1.trans dash),
        (RustParserStream.bump_success s (i + 1) other next).2.1⟩

def classLoop (empty : Bool → Nat → Result ClassWalk) (p : Policy) (s : String) (start : Nat) :
    Nat → Bool → Nat → Result ClassWalk
  | 0, seen, cursor => empty seen cursor
  | fuel + 1, seen, cursor =>
    match peek s cursor with
    | none => .error (bad .unterminatedClass (sourceSpan s start cursor) "unterminated character class")
    | some c =>
      if seen && c.character == ']' then .ok ⟨[], cursor + 1⟩
      else
        match captured.item s cursor with
        | none => .error (incomplete p s (!seen) cursor)
        | some (item, next) =>
          match itemAt p s (!seen) cursor next item with
          | .error hit => .error ⟨⟨hit.why, sourceSpan s cursor next⟩, hit.output⟩
          | .ok v => (classLoop empty p s start fuel true next).map
              fun tail => ⟨(item, v) :: tail.entries, tail.stop⟩

theorem class_loop_safe (empty : Bool → Nat → Result ClassWalk) (p : Policy)
    (s : String) (start fuel : Nat) (seen : Bool) (i : Nat)
    (enough : s.toList.length - i < fuel) :
    classLoop empty p s start fuel seen i = captured.walk p s start fuel seen i := by
  induction fuel generalizing seen i with
  | zero => omega
  | succ fuel ih =>
    rw [classLoop, MatchRelB2MirClass.ClassPlan.walk]
    cases peek s i with
    | none => rfl
    | some entry =>
      dsimp only
      split
      · rfl
      · rw [MatchRelB2MirClassRefine.item_exact]
        cases parsed : readItem s i with
        | none => rfl
        | some pair =>
          obtain ⟨item, next⟩ := pair
          have progress := item_progress s i next item parsed
          dsimp only
          rw [ih true next (by omega)]
          cases itemAt p s (!seen) i next item <;> rfl

theorem class_fuel (empty : Bool → Nat → Result ClassWalk) (p : Policy)
    (s : String) (start : Nat) (seen : Bool) (i : Nat) :
    classLoop empty p s start (s.toList.length + 1) seen i =
    ParserSites.walkAt p s start (s.toList.length + 1) seen i := by
  rw [class_loop_safe _ _ _ _ _ _ _ (by omega), MatchRelB2MirClassRefine.walk_exact]

/-- First multiply by the radix. Only the successful product reaches
the checked addition. The second check detects unsigned wraparound. -/
def decimalStep (acc : BitVec 64) (digit : Nat) : Option (BitVec 64) :=
  if acc.toNat > wordLimit / 10 then none
  else
    let shifted := acc * BitVec.ofNat 64 10
    let value := shifted + BitVec.ofNat 64 digit
    if value.toNat < shifted.toNat then none else some value

theorem decimal_step (a d : Nat) (fit : a ≤ wordLimit) (digit : d < 10) :
    decimalStep (.ofNat 64 a) d =
      (MatchRelB2MirCountCaptured.captured.checked wordLimit a d).map (BitVec.ofNat 64) := by
  have representable : a < 2^64 := by unfold wordLimit at fit; omega
  unfold decimalStep
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt representable, MatchRelB2MirCountCaptured.captured_count,
    MatchRelB2MirCount.checked_exact, RustParserNumber.checked_step]
  by_cases tooBig : a > wordLimit / 10
  · rw [ite_eq_left tooBig, ite_eq_right (by omega)]
    rfl
  · rw [ite_eq_right tooBig]
    dsimp only
    have shifted : a * 10 < 2^64 := by unfold wordLimit at tooBig; omega
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt shifted]
    unfold wordLimit
    split <;> split <;> first | rfl | omega

theorem decimal_digit {c : Char} {d : Nat} (got : RustParserNumber.digit c = some d) :
    d < 10 := by
  unfold RustParserNumber.digit at got
  split at got
  · rename_i h
    have upper := Char.le_def.mp h.2
    rw [Option.some.inj got |>.symm]
    change c.toNat ≤ 57 at upper
    change c.toNat - 48 < 10
    omega
  · contradiction

def decimalScan (i : Nat) (a : BitVec 64) (chars : List Char) : Except Nat (Nat × Nat) :=
  match chars with
  | [] => .ok (i, a.toNat)
  | c :: tail =>
    match RustParserNumber.digit c with
    | none => .ok (i, a.toNat)
    | some d =>
      match decimalStep a d with
      | none => .error i
      | some value => decimalScan (i + 1) value tail

theorem decimal_scan (i a : Nat) (chars : List Char) (fit : a ≤ wordLimit) :
    decimalScan i (.ofNat 64 a) chars =
      MatchRelB2MirCountCaptured.captured.scan wordLimit i a chars := by
  induction chars generalizing i a with
  | nil =>
    have representable : a < 2^64 := by unfold wordLimit at fit; omega
    rw [decimalScan, MatchRelB2MirCount.CountPlan.scan, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt representable]
  | cons c tail ih =>
    rw [decimalScan, MatchRelB2MirCount.CountPlan.scan]
    cases read : RustParserNumber.digit c with
    | none =>
      have representable : a < 2^64 := by unfold wordLimit at fit; omega
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt representable]
    | some d =>
      dsimp only
      rw [decimal_step _ _ fit (decimal_digit read)]
      cases step : MatchRelB2MirCountCaptured.captured.checked wordLimit a d with
      | none => rfl
      | some updated =>
        have bound : updated ≤ wordLimit := by
          rw [MatchRelB2MirCountCaptured.captured_count, MatchRelB2MirCount.checked_exact,
            RustParserNumber.checked_step] at step
          split at step
          · cases step
            assumption
          · contradiction
        exact ih _ _ bound

theorem overflow_by_add :
    decimalStep (.ofNat 64 1844674407370955161) 6 = none := by decide +kernel

theorem overflow_by_product :
    decimalStep (.ofNat 64 1844674407370955162) 0 = none := by decide +kernel

theorem last_decimal_word :
    decimalStep (.ofNat 64 1844674407370955161) 5 = some (.ofNat 64 wordLimit) := by decide +kernel

end RegexRel.SourceMatch.Parse
