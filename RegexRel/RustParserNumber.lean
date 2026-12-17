module

import all Batteries.Data.Except
public import RegexRel.RustParserStream
public import RegexRel.RegexConfig

@[expose] public section

namespace RegexRel.RustParserNumber

open RustAstAdapter (Span)

def digit (ch : Char) : Option Nat :=
  if '0' ≤ ch ∧ ch ≤ '9' then some (ch.toNat - '0'.toNat) else none

def digits (chars : List Char) : List Char := chars.takeWhile (fun ch => (digit ch).isSome)

def appendDigit (accumulator : Nat) (ch : Char) : Nat :=
  accumulator * 10 + (ch.toNat - '0'.toNat)

def numeral (start : Nat) (chars : List Char) : Nat :=
  chars.foldl appendDigit start

/-- The two checked operations from the Rust loop. Since addition is
nonnegative, a single mathematical upper bound is sufficient for both. -/
def checkedStep (maximum accumulator next : Nat) : Option Nat :=
  if accumulator * 10 ≤ maximum then
    if accumulator * 10 + next ≤ maximum then some (accumulator * 10 + next) else none
  else none

theorem checked_step (maximum accumulator next : Nat) :
    checkedStep maximum accumulator next =
      if accumulator * 10 + next ≤ maximum then some (accumulator * 10 + next) else none := by
  unfold checkedStep
  split
  · rfl
  · rw [ite_eq_right (by omega)]

/-- A success returns the number of consumed scalars and the natural value.
An error records the zero-based offset of the first overflowing digit. -/
def scan (maximum accumulator : Nat) : List Char → Except Nat (Nat × Nat)
  | [] => .ok (0, accumulator)
  | ch :: rest =>
    match digit ch with
    | none => .ok (0, accumulator)
    | some value =>
      match checkedStep maximum accumulator value with
      | none => .error 0
      | some next =>
        match scan maximum next rest with
        | .error offset => .error (offset + 1)
        | .ok (count, result) => .ok (count + 1, result)

theorem scan_exact (maximum accumulator : Nat) (chars : List Char) (initial : accumulator ≤ maximum) :
    match scan maximum accumulator chars with
    | .ok (count, value) =>
      count = (digits chars).length ∧ value = numeral accumulator (digits chars) ∧ value ≤ maximum
    | .error n =>
      n < (digits chars).length ∧ numeral accumulator ((digits chars).take n) ≤ maximum ∧
        maximum < numeral accumulator ((digits chars).take (n + 1)) := by
  induction chars generalizing accumulator with
  | nil => exact ⟨rfl, rfl, initial⟩
  | cons ch rest ih =>
    rw [scan]
    cases dig : digit ch with
    | none => simp [digits, dig, numeral, initial]
    | some d =>
      have numeric : d = ch.toNat - '0'.toNat := by
        unfold digit at dig
        split at dig
        · exact (Option.some.inj dig).symm
        · contradiction
      subst d
      dsimp only
      have append : accumulator * 10 + (ch.toNat - '0'.toNat) = appendDigit accumulator ch := rfl
      rw [checked_step, append]
      by_cases room : appendDigit accumulator ch ≤ maximum
      · rw [ite_eq_left room]
        have carried := ih (appendDigit accumulator ch) room
        cases classified : scan maximum (appendDigit accumulator ch) rest with
        | error n =>
          rw [classified] at carried
          simpa [classified, digits, dig, numeral, Nat.add_assoc] using carried
        | ok data =>
          obtain ⟨count, value⟩ := data
          rw [classified] at carried
          simpa [classified, digits, dig, numeral] using carried
      · rw [ite_eq_right room]
        simp [digits, dig, numeral, initial, Nat.lt_of_not_ge room]

theorem digits_keep_first_nondigit (chars : List Char) :
    ((chars.drop (digits chars).length).head?).map (fun ch => (digit ch).isSome) ≠ some true := by
  induction chars with
  | nil => simp [digits]
  | cons ch rest ih =>
    cases classified : digit ch <;> simp [digits, classified] at ih ⊢
    exact ih

structure Overflow where
  offendingCursor : Nat
  span : Span
  deriving DecidableEq

def parseNumber (input : String) (wordMax start : Nat) : Except Overflow (Option Nat × Nat) :=
  match scan wordMax 0 (input.toList.drop start) with
  | .ok (count, value) => .ok (if count = 0 then none else some value, start + count)
  | .error n =>
    .error ⟨start + n, RustParserStream.sourceSpan input start (start + n + 1)⟩

theorem parse_number_contract (input : String) (wordMax start : Nat) (bounded : start ≤ input.toList.length) :
    let pending := input.toList.drop start
    let digitRun := digits pending
    match parseNumber input wordMax start with
    | .ok (value, next) =>
      next = start + digitRun.length ∧ next ≤ input.toList.length ∧
      value = (if digitRun.isEmpty then none else some (numeral 0 digitRun)) ∧ numeral 0 digitRun ≤ wordMax ∧
      (((input.toList.drop next).head?).map (fun ch => (digit ch).isSome) ≠ some true)
    | .error overflow =>
      start ≤ overflow.offendingCursor ∧ overflow.offendingCursor < input.toList.length ∧
      let n := overflow.offendingCursor - start
      n < digitRun.length ∧ numeral 0 (digitRun.take n) ≤ wordMax ∧
        wordMax < numeral 0 (digitRun.take (n + 1)) ∧
        overflow.span = RustParserStream.sourceSpan input start (overflow.offendingCursor + 1) := by
  let pending := input.toList.drop start
  let digitRun := digits pending
  have digitsFit (chars : List Char) : (digits chars).length ≤ chars.length := by
    induction chars with
    | nil => simp [digits]
    | cons ch rest ih =>
      cases classified : digit ch <;> simp [digits, classified] at ih ⊢
      exact ih
  have prefixFits : digitRun.length ≤ input.toList.length - start :=
    (digitsFit pending).trans_eq (List.length_drop ..)
  have scanned := scan_exact wordMax 0 pending (Nat.zero_le _)
  change match parseNumber input wordMax start with
    | .ok (value, next) => next = start + digitRun.length ∧ next ≤ input.toList.length ∧
        value = (if digitRun.isEmpty then none else some (numeral 0 digitRun)) ∧ numeral 0 digitRun ≤ wordMax ∧
        (((input.toList.drop next).head?).map (fun ch => (digit ch).isSome) ≠ some true)
    | .error overflow => start ≤ overflow.offendingCursor ∧ overflow.offendingCursor < input.toList.length ∧
        let n := overflow.offendingCursor - start
        n < digitRun.length ∧ numeral 0 (digitRun.take n) ≤ wordMax ∧
          wordMax < numeral 0 (digitRun.take (n + 1)) ∧
          overflow.span = RustParserStream.sourceSpan input start (overflow.offendingCursor + 1)
  cases outcome : scan wordMax 0 pending with
  | ok packet =>
    obtain ⟨count, value⟩ := packet
    rw [outcome] at scanned
    obtain ⟨exactCount, exactValue, fits⟩ := scanned
    have ran : parseNumber input wordMax start = .ok (if count = 0 then none else some value, start + count) := by
      have raw : scan wordMax 0 (input.toList.drop start) = .ok (count, value) := outcome
      simp [parseNumber, raw]
    rw [ran]
    change start + count = start + digitRun.length ∧
      start + count ≤ input.toList.length ∧ _ ∧ _ ∧ _
    change count = digitRun.length at exactCount
    change value = numeral 0 digitRun at exactValue
    subst count
    subst value
    have future := digits_keep_first_nondigit pending
    refine ⟨rfl, by omega, ?_, fits, ?_⟩
    · cases digitRun <;> simp
    · simpa [pending, digitRun, List.drop_drop, Nat.add_comm] using future
  | error n =>
    rw [outcome] at scanned
    obtain ⟨inside, prior, over⟩ := scanned
    have ran : parseNumber input wordMax start = .error ⟨start + n,
        RustParserStream.sourceSpan input start (start + n + 1)⟩ := by
      have raw : scan wordMax 0 (input.toList.drop start) = .error n := outcome
      simp [parseNumber, raw]
    rw [ran]
    dsimp only
    have exactInside : n < digitRun.length := inside
    have cancel : start + n - start = n := by omega
    rw [cancel]
    exact ⟨by omega, by omega, exactInside, prior, over, rfl⟩

namespace Controls

theorem stops_before_first_nondigit :
    parseNumber "007,é" 10 0 = .ok (some 7, 3) := by decide +kernel

theorem overflow_is_first_bad_digit :
    (scan 255 0 ['2', '5', '6', '}']) = .error 2 := by decide +kernel

theorem arithmetic_controls :
    scan 255 0 ['2', '5', '5'] = .ok (3, 255) ∧
    scan 255 0 ['2', '6', '0'] = .error 2 ∧ scan 255 0 [] = .ok (0, 0) := by decide +kernel

theorem unicode_decimal_is_not_ascii :
    parseNumber "٢" 10 0 = .ok (none, 0) := by decide +kernel

end Controls

end RegexRel.RustParserNumber
