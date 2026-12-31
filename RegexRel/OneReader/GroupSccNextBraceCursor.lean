import RegexRel.OneReader.GroupSccNextRepeatLayer

namespace RegexRel.OneReader.ParserGroup
open RustParserStream
open RegexSourceLanguage (Policy)
open RustParserNumber (parseNumber)
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

/-- Bounds on *actual* cursors, including malformed braces and overflow,
not model-invented error cursors. -/
theorem numberCursor_bound (input : String) (pos : Nat) (inside : pos ≤ input.toList.length) :
    (Decimal.encodeModel (parseNumber input Decimal.maximum pos)).2 ≤ input.toList.length := by
  have contract := RustParserNumber.parse_number_contract input Decimal.maximum pos inside
  cases h : parseNumber input Decimal.maximum pos with
  | error err => rw [h] at contract; exact Nat.le_of_lt contract.2.1
  | ok result => rw [h] at contract; exact contract.2.1

theorem braceCloseCursor_bound (input : String) (start pos lo limit : Nat) (hi : Option Nat)
    (inside : pos ≤ input.toList.length) :
    (Brace.closeSpec input start pos lo hi limit).2 ≤ input.toList.length := by
  cases h : peek input pos with
  | none => simpa [Brace.closeSpec,h] using inside
  | some e => simpa [Brace.closeSpec,h] using Nat.succ_le_of_lt (bump_success input pos e h).2.1

theorem braceCommaCursor_bound (input : String) (start pos lo limit : Nat)
    (inside : pos+1 ≤ input.toList.length) :
    (Brace.commaSpec input start pos lo limit).2 ≤ input.toList.length := by
  have contract := RustParserNumber.parse_number_contract input Decimal.maximum (pos+1) inside
  cases h : parseNumber input Decimal.maximum (pos+1) with
  | error err => rw [h] at contract; simpa [Brace.commaSpec,h,Decimal.encodeModel] using Nat.le_of_lt contract.2.1
  | ok packet =>
    obtain ⟨high,next⟩ := packet
    rw [h] at contract
    simpa [Brace.commaSpec,h] using braceCloseCursor_bound input start next lo limit high contract.2.1

theorem braceSeparatorCursor_bound (input : String) (start pos lo limit : Nat)
    (inside : pos ≤ input.toList.length) :
    (Brace.separatorSpec input start pos lo limit).2 ≤ input.toList.length := by
  cases h : peek input pos with
  | none => simpa [Brace.separatorSpec,h] using inside
  | some e =>
    by_cases close : e.character = '}'
    · simpa [Brace.separatorSpec,h,close] using braceCloseCursor_bound input start pos lo limit (some lo) inside
    by_cases comma : e.character = ','
    · simpa [Brace.separatorSpec,h,close,comma] using braceCommaCursor_bound input start pos lo limit
        (Nat.succ_le_of_lt (bump_success input pos e h).2.1)
    · simpa [Brace.separatorSpec,h,close,comma] using inside

theorem bracedCursor_bound (input : String) (pos limit : Nat) (inside : pos+1 ≤ input.toList.length) :
    (Brace.bracedSpec input pos limit).2 ≤ input.toList.length := by
  have contract := RustParserNumber.parse_number_contract input Decimal.maximum (pos+1) inside
  cases h : parseNumber input Decimal.maximum (pos+1) with
  | error err => rw [h] at contract; simpa [Brace.bracedSpec,h,Decimal.encodeModel] using Nat.le_of_lt contract.2.1
  | ok packet =>
    obtain ⟨low,next⟩ := packet
    rw [h] at contract
    cases low with
    | none => simpa [Brace.bracedSpec,h] using contract.2.1
    | some lo =>
      simpa [Brace.bracedSpec,h] using braceSeparatorCursor_bound input (currentOffset input pos) next lo limit contract.2.1

/-- The actual checked braced reader's returned owner is canonical and
bounded on *every* exit, including overflow and malformed delimiters. -/
theorem checkedBraceBounded {img : Array String} (gate : Brace.syntaxCheck img = true)
    (policy : Policy) (word : policy.wordMax = Decimal.maximum)
    (input : String) (pos : Nat) (config : Val) (entry : Entry)
    (read : peek input pos = some entry)
    (len : (charIndices input).length < Decimal.bound) (clen : input.toList.length < Decimal.bound)
    (bytes : input.utf8ByteSize < Decimal.bound) :
    ∃ nf bf stop, stop ≤ input.toList.length ∧ ∀ extra,
      checkedBraceCallback img policy.maxRepeat nf (bf+extra) (Owner input pos config) =
        some (Brace.siteValue input (ParserSites.braces policy input pos),Owner input stop config) := by
  obtain ⟨nf,bf,ran⟩ := checkedBraceCallback_at gate policy word input pos config entry read len clen bytes
  exact ⟨nf,bf,(Brace.bracedSpec input pos policy.maxRepeat).2,
    bracedCursor_bound input pos policy.maxRepeat (Nat.succ_le_of_lt (bump_success input pos entry read).2.1),ran⟩

end RegexRel.OneReader.ParserGroup
