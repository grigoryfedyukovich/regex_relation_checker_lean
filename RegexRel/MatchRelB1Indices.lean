module

public import RegexRel.RustParserStream

@[expose] public section
namespace RegexRel.MatchRelB1

open RustParserStream (byteWidth byte_width_exact currentOffset current_offset_exact)

private theorem scalar_count_le_width (chars : List Char) : chars.length ≤ byteWidth chars := by
  induction chars with
  | nil => simp [byteWidth]
  | cons head tail ih =>
    have positive := head.utf8Size_pos
    simp only [List.length_cons, byteWidth]
    omega

/-- Every input cursor, including the terminal cursor, fits in the declared
    machine word if the scalar count fits. Its diagnostic offset measures the
    encoded prefix in bytes and is bounded by the total byte length. -/
theorem subject_cursor_bounds (text : String) (wordMax cursor : Nat)
    (fits : text.length ≤ wordMax) (atScalarBoundary : cursor ≤ text.length) :
    cursor ≤ wordMax ∧
      cursor ≤ currentOffset text cursor ∧
      currentOffset text cursor ≤ text.utf8ByteSize ∧
      (cursor = text.length → currentOffset text cursor = text.utf8ByteSize) := by
  refine ⟨atScalarBoundary.trans fits, ?_, RustParserStream.offset_bounded text cursor, ?_⟩
  · rw [current_offset_exact]
    have taken := scalar_count_le_width (text.toList.take cursor)
    simpa only [List.length_take, String.length_toList, Nat.min_eq_left atScalarBoundary] using taken
  · intro terminal
    subst cursor
    rw [current_offset_exact, ← String.length_toList, List.take_length, byte_width_exact,
      String.ofList_toList]

theorem subject_cursor_u64 (text : String) (cursor : Nat)
    (fits : text.length < 2^64) (atScalarBoundary : cursor ≤ text.length) :
    (UInt64.ofNat cursor).toNat = cursor :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt atScalarBoundary fits)

theorem multibyte_scalar_cursor :
    "aé😀".length = 3 ∧ "aé😀".utf8ByteSize = 7 ∧
      currentOffset "aé😀" 2 = 3 ∧ currentOffset "aé😀" 3 = 7 := by
  decide +kernel

end RegexRel.MatchRelB1
