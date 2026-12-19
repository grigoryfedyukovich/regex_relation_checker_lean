module

public import RegexRel.RustParserRepeat

@[expose] public section
namespace RegexRel.MatchRelB2

open RegexSourceLanguage (Policy)
open RustParserStream (Entry peek sourceSpan)
open RustParserNumber (Overflow parseNumber digits numeral)
open RustParserRepeat (localNumber closeBraces)

/-- A machine-width overflow names exactly the digit that first crossed the
    bound, and the count parser preserves its consumed-prefix byte span. -/
theorem count_overflow_exact (policy : Policy) (pattern : String) (start : Nat)
    (room : start ≤ pattern.length) (overflow : Overflow)
    (failed : parseNumber pattern policy.wordMax start = .error overflow) :
    let run := digits (pattern.toList.drop start)
    let crossed := overflow.offendingCursor - start
    start ≤ overflow.offendingCursor ∧ overflow.offendingCursor < pattern.length ∧
      crossed < run.length ∧ numeral 0 (run.take crossed) ≤ policy.wordMax ∧
      policy.wordMax < numeral 0 (run.take (crossed + 1)) ∧
      localNumber policy pattern start =
        .error ⟨.countOverflow, sourceSpan pattern start (overflow.offendingCursor + 1)⟩ := by
  have exactNumber := RustParserNumber.parse_number_contract pattern policy.wordMax start room
  rw [failed] at exactNumber
  obtain ⟨earlier, later, digit, fits, wrong, span⟩ := exactNumber
  exact ⟨earlier, later, digit, fits, wrong, by simp [localNumber, failed, Except.mapError, span]⟩

theorem count_limit_closing_span (policy : Policy) (pattern : String) (start close lower : Nat)
    (upper : Option Nat) (ordered : RustParserRepeat.OrderedBounds lower upper)
    (ending : (peek pattern close).map Entry.character = some '}')
    (exceeds : policy.maxRepeat < upper.getD lower) :
    closeBraces policy pattern start close lower upper =
      .error ⟨.repeatLimit, sourceSpan pattern start (close + 1)⟩ := by
  cases upper with
  | none =>
    change policy.maxRepeat < lower at exceeds
    simp [closeBraces, ending, RegexSourceLanguage.enforceRepeat, Nat.not_le.mpr exceeds]
  | some maximum =>
    change policy.maxRepeat < maximum at exceeds
    have noReverse := Nat.not_lt.mpr (ordered maximum rfl)
    simp [closeBraces, ending, RegexSourceLanguage.enforceRepeat, noReverse, Nat.not_le.mpr exceeds]

theorem counted_rejection_kinds :
    RegexSourceLanguage.Diagnostic.countOverflow.category = .syntax ∧
      RegexSourceLanguage.Diagnostic.repeatLimit.category = .unsupported :=
  ⟨rfl, rfl⟩

end RegexRel.MatchRelB2
