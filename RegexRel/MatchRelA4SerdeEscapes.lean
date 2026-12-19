module

public import RegexRel.MatchRelA4SerdeEscapesImage

@[expose] public section
namespace RegexRel.MatchRelA4SerdeEscapes

open RustUtf8Order (charBytes encodeChars encodeCodepoint charBytes_eq_encodeCodepoint)

private theorem high_byte_unchanged (n : Nat) (high : 128 ≤ n) (fits : n < 256) :
    encodeByte escapeTable n = [n] := by
  have checked := upper_table_no_escape ⟨n - 128, by omega⟩
  simpa only [Nat.add_sub_of_le high] using checked

private theorem high_utf8_byte {c : Char} (high : 128 ≤ c.toNat) (n : Nat)
    (mem : n ∈ charBytes c) : 128 ≤ n ∧ n < 256 := by
  have fits := RustUtf8Order.char_toNat_lt c
  rw [charBytes_eq_encodeCodepoint] at mem
  unfold encodeCodepoint at mem
  split_ifs at mem
  · omega
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  · rcases mem with rfl | rfl <;> omega
  · rcases mem with rfl | rfl | rfl <;> omega
  · rcases mem with rfl | rfl | rfl | rfl <;> omega

private theorem keep_each_high_byte (bytes : List Nat) (safe : ∀ n ∈ bytes, 128 ≤ n ∧ n < 256) :
    bytes.flatMap (encodeByte escapeTable) = bytes := by
  induction bytes with
  | nil => rfl
  | cons byte rest ih =>
    obtain ⟨high, width⟩ := safe byte List.mem_cons_self
    rw [List.flatMap_cons, high_byte_unchanged _ high width,
      ih (fun n mem => safe n (List.mem_cons_of_mem _ mem))]
    rfl

/-- The table is checked for every ASCII byte. Each byte of a multibyte
    scalar is in the untouched upper region, so byte-based scanning never
    splits or changes that scalar. -/
theorem scalar_escape_bytes (c : Char) :
    (charBytes c).flatMap (encodeByte escapeTable) = encodeChars (MatchJSON.atom c) := by
  by_cases low : c.toNat < 128
  · have enc : charBytes c = [c.toNat] := by
      rw [charBytes_eq_encodeCodepoint, encodeCodepoint, ite_eq_left (by omega)]
    rw [enc, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simpa only [Char.ofNat_toNat] using ascii_table_exact ⟨c.toNat, low⟩
  · have high : 128 ≤ c.toNat := Nat.le_of_not_gt low
    have plain : MatchJSON.atom c = [c] := by
      have ordinary : ¬(c = MatchJSON.quote ∨ c = MatchJSON.slash) := by
        intro special
        rcases special with rfl | rfl
        · change 128 ≤ 34 at high
          omega
        · change 128 ≤ 92 at high
          omega
      rw [MatchJSON.atom, ite_eq_right (by omega), ite_eq_right ordinary]
    rw [plain, keep_each_high_byte _ (high_utf8_byte high)]
    change charBytes c = charBytes c ++ []
    simp

theorem escape_contents_exact (chars : List Char) :
    (encodeChars chars).flatMap (encodeByte escapeTable) =
      encodeChars (MatchJSON.escape chars) := by
  induction chars with
  | nil => rfl
  | cons head rest ih =>
    rw [RustUtf8Order.encodeChars_cons, List.flatMap_append, scalar_escape_bytes, ih, MatchJSON.escape_cons]
    exact (List.flatMap_append (f := charBytes)).symm

/-- The Rust table and successful writer's byte stream produce the exact
    quoted UTF-8 encoding for arbitrary strings, including embedded NUL. -/
def serdeQuoteBytes (input : String) : List Nat :=
  34 :: ((RustUtf8Order.bytes input).flatMap (encodeByte escapeTable) ++ [34])

theorem serde_quote_bytes_exact (input : String) :
    serdeQuoteBytes input = encodeChars (MatchJSON.quoted input) := by
  rw [serdeQuoteBytes, RustUtf8Order.bytes_eq_encodeChars, escape_contents_exact]
  change 34 :: (encodeChars (MatchJSON.escape input.toList) ++ [34]) =
    charBytes MatchJSON.quote ++ encodeChars (MatchJSON.escape input.toList ++ [MatchJSON.quote])
  unfold RustUtf8Order.encodeChars
  rw [List.flatMap_append]
  rfl

theorem serde_quote_wire (input : String) :
    serdeQuoteBytes input = (MatchCLI.utf (MatchJSON.quoted input)).data.toList.map UInt8.toNat := by
  rw [serde_quote_bytes_exact]
  exact (RustUtf8Order.bytes_ofList _).symm

/-- Quoting user or diagnostic data protects the timing field names from
    being mistaken for raw JSON fields during either patch. -/
theorem quoted_payload_timing_safe (input : String) :
    MatchJSON.Clean (MatchJSON.quoted input ++ [',']) :=
  (MatchJSON.stringField input).safe

end RegexRel.MatchRelA4SerdeEscapes
