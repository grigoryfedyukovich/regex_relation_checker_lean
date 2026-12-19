module

public import RegexRel.RustParserRepeat
public import RegexRel.RustParserRecursive

@[expose] public section
namespace RegexRel.MatchRelB2

open RegexSourceLanguage (Policy)
open RustParserRepeat (Bounds localNumber parseBraces closeBraces)
open RustParserRecursive (nextChar)
open RustParserNumber (digits numeral)

private theorem scanned_decimal (policy : Policy) (text : String) (start ending : Nat)
    (count : Option Nat) (room : start ≤ text.toList.length)
    (scanned : localNumber policy text start = .ok (count, ending)) :
    let run := digits (text.toList.drop start)
    ending = start + run.length ∧ ending ≤ text.toList.length ∧
      count = (if run.isEmpty then none else some (numeral 0 run)) ∧
      numeral 0 run ≤ policy.wordMax := by
  have exactScan := RustParserNumber.parse_number_contract text policy.wordMax start room
  unfold localNumber at scanned
  cases actual : RustParserNumber.parseNumber text policy.wordMax start with
  | error failure => simp [actual, Except.mapError] at scanned
  | ok pair =>
    obtain ⟨value, stop⟩ := pair
    simp [actual, Except.mapError] at scanned
    obtain ⟨rfl, rfl⟩ := scanned
    rw [actual] at exactScan
    exact ⟨exactScan.1, exactScan.2.1, exactScan.2.2.1, exactScan.2.2.2.1⟩

private theorem close_result (policy : Policy) (text : String) (opening closing lo : Nat) (hi : Option Nat)
    (out : Bounds) (accepted : closeBraces policy text opening closing lo hi = .ok out) :
    out.lo = lo ∧ out.hi = hi ∧ out.next = closing + 1 := by
  unfold closeBraces at accepted
  split at accepted
  · split at accepted
    · contradiction
    next bounded enforced =>
      obtain ⟨rfl, _, _⟩ := RustParserRepeat.counted_bounds policy lo hi bounded enforced
      obtain rfl := (Except.ok.inj accepted).symm
      exact ⟨rfl, rfl, rfl⟩
  · contradiction

private theorem next_char_room (text : String) (cursor : Nat) (ch : Char)
    (found : nextChar text cursor = some ch) : cursor + 1 ≤ text.toList.length := by
  obtain ⟨entry, peeked, _⟩ := Option.map_eq_some_iff.mp found
  exact (RustParserStream.bump_success text cursor entry peeked).2.1

/-- Accepted braced counts are exactly the values of the decimal runs in the
    original text. Exact, open-ended and finite upper bounds use the same
    checked word-width scan and the effective configured count cap. -/
theorem braced_counts_from_digits (policy : Policy) (text : String) (brace : Nat) (out : Bounds)
    (opening : nextChar text brace = some '{')
    (parsed : parseBraces policy text brace = .ok out) :
    let lower := digits (text.toList.drop (brace + 1))
    let lowerEnd := brace + 1 + lower.length
    lower ≠ [] ∧ out.lo = numeral 0 lower ∧ out.lo ≤ policy.wordMax ∧
      out.hi.getD out.lo ≤ policy.maxRepeat ∧
      ((nextChar text lowerEnd = some '}' ∧ out.hi = some out.lo ∧ out.next = lowerEnd + 1) ∨
       (nextChar text lowerEnd = some ',' ∧
        let upper := digits (text.toList.drop (lowerEnd + 1))
        let upperEnd := lowerEnd + 1 + upper.length
        out.hi = (if upper.isEmpty then none else some (numeral 0 upper)) ∧
          numeral 0 upper ≤ policy.wordMax ∧ out.next = upperEnd + 1)) := by
  let lower := digits (text.toList.drop (brace + 1))
  have policyFits := RustParserRepeat.braced_bounds policy text brace out parsed
  have countFits := policyFits.2.1 policyFits.2.2
  unfold parseBraces at parsed
  cases lowerRun : localNumber policy text (brace + 1) with
  | error failure => simp [lowerRun, bind, Except.bind] at parsed
  | ok pair =>
    obtain ⟨read, ending⟩ := pair
    simp only [lowerRun, bind, Except.bind] at parsed
    cases read with
    | none => contradiction
    | some lo =>
      obtain ⟨stop, _, readValue, wordFits⟩ := scanned_decimal policy text (brace + 1) ending
        (some lo) (next_char_room text brace '{' opening) lowerRun
      change ending = brace + 1 + lower.length at stop
      change some lo = (if lower.isEmpty then none else some (numeral 0 lower)) at readValue
      have nonempty : lower ≠ [] := by
        intro empty
        simp [empty] at readValue
      have value : lo = numeral 0 lower := by
        have nonemptyBool : lower.isEmpty = false :=
          Bool.eq_false_iff.mpr (fun h => nonempty (List.isEmpty_iff.mp h))
        simpa only [nonemptyBool, Bool.false_eq_true, ite_false, Option.some.injEq] using readValue
      have lowerFits : lo ≤ policy.wordMax := value.symm ▸ wordFits
      subst ending
      simp only at parsed
      split at parsed
      next close =>
        obtain ⟨loExact, hiExact, atEnd⟩ := close_result _ _ _ _ _ _ _ parsed
        exact ⟨nonempty, loExact.trans value, loExact.symm ▸ lowerFits, countFits,
          .inl ⟨close, hiExact.trans (congrArg some loExact.symm), atEnd⟩⟩
      next comma =>
        cases upperRun : localNumber policy text (brace + 1 + lower.length + 1) with
        | error failure => simp [upperRun] at parsed
        | ok pair =>
          obtain ⟨hi, upperStop⟩ := pair
          simp only [upperRun] at parsed
          obtain ⟨stop, _, readUpper, fitsUpper⟩ := scanned_decimal policy text
            (brace + 1 + lower.length + 1) upperStop hi (next_char_room _ _ ',' comma) upperRun
          obtain ⟨loExact, hiExact, atEnd⟩ := close_result _ _ _ _ _ _ _ parsed
          exact ⟨nonempty, loExact.trans value, loExact.symm ▸ lowerFits, countFits,
            .inr ⟨comma, hiExact.trans readUpper, fitsUpper, atEnd.trans (congrArg (· + 1) stop)⟩⟩
      · contradiction

end RegexRel.MatchRelB2
