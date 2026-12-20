module

public import RegexRel.MatchRelA3ValidatorCalls
public import RegexRel.MatchSubjectIdentity

@[expose] public section
namespace RegexRel.SourceMatch.Subject

open RustPublicParsedMatch (sourceWord)
open RustParserStream (currentOffset)

/-- One call of the byte iterator. Outer failure is an invalid cursor or
encoding. The inner option distinguishes EOF from a successful read. -/
def read (bytes : ByteArray) (offset : Nat) : Option (Option (Scalar × Nat)) :=
  if offset = bytes.size then some none
  else (bytes.utf8DecodeChar? offset).map fun c =>
    some (RustDebugChar.ofChar c, offset + c.utf8Size)

/-- The cursor is a byte offset into the same immutable allocation. -/
theorem extract_suffix (s : String) (i : Nat) :
    s.toByteArray.extract (currentOffset s i) s.toByteArray.size =
      (s.toList.drop i).utf8Encode := by
  have split : s.toByteArray =
      (s.toList.take i).utf8Encode ++ (s.toList.drop i).utf8Encode := by
    rw [← List.utf8Encode_append, List.take_append_drop, String.utf8Encode_toList]
  rw [split, ByteArray.extract_append_eq_right]
  · rw [RustParserStream.current_offset_exact, RustParserStream.byte_width_exact,
      ← String.toByteArray_ofList, String.size_toByteArray]
  · simp

theorem read_cons {s : String} {i : Nat} {ch : Scalar} {rest : List Scalar}
    (h : (sourceWord s).drop i = ch :: rest) :
    read s.toByteArray (currentOffset s i) =
      some (some (ch, currentOffset s (i + 1))) := by
  have atI : (RustSearchWitness.decode s)[i]? = some ch := by
    change (sourceWord s)[i]? = _
    rw [← List.head?_drop, h]
    rfl
  have width := MatchRelA3Counters.chars_next s i
  rw [atI] at width
  have head : s.toList[i]? = some (RustDebugChar.toChar ch) := by
    rw [RustSearchWitness.decode, List.getElem?_map] at atI
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp atI
    rwa [RustDebugChar.toChar_ofChar]
  have decoded : s.toByteArray.utf8DecodeChar? (currentOffset s i) =
      some (RustDebugChar.toChar ch) := by
    rw [ByteArray.utf8DecodeChar?_eq_utf8DecodeChar?_extract, extract_suffix,
      List.drop_eq_getElem?_toList_append, head]
    exact List.utf8DecodeChar?_utf8Encode_cons
  have inside := ByteArray.lt_size_of_isSome_utf8DecodeChar? (by
    rw [decoded]; rfl : (s.toByteArray.utf8DecodeChar? (currentOffset s i)).isSome)
  simp only [read, inside.ne, ↓reduceIte, decoded, Option.map_some, RustDebugChar.ofChar_toChar,
    width.2.1]

theorem read_nil {s : String} {i : Nat} (h : (sourceWord s).drop i = []) :
    read s.toByteArray (currentOffset s i) = some none := by
  have atI : (RustSearchWitness.decode s)[i]? = none := by
    change (sourceWord s)[i]? = _
    rw [← List.head?_drop, h]; rfl
  have last := MatchRelA3Counters.chars_next s i
  rw [atI] at last
  simp only [read, last.2, String.size_toByteArray, ite_true]

/-- Repeated polling is only instrumentation. Both validator and worker can
stop before reaching the end of the original string. -/
def poll (bytes : ByteArray) : Nat → Nat → Option (List (Option Scalar) × Nat)
  | 0, offset => some ([], offset)
  | n + 1, offset => do
    let entry ← read bytes offset
    let (ch, after) := match entry with
      | none => (none, offset)
      | some (c, stop) => (some c, stop)
    let (later, last) ← poll bytes n after
    return (ch :: later, last)

theorem poll_cursor (s : String) (n i : Nat) :
    let rest := (sourceWord s).drop i
    poll s.toByteArray n (currentOffset s i) =
      some ((rest.take n).map some ++ List.replicate (n - rest.length) none,
        currentOffset s (i + min n rest.length)) := by
  dsimp only
  induction n generalizing i with
  | zero => simp [poll]
  | succ n ih =>
    cases eq : (sourceWord s).drop i with
    | nil =>
      have later := ih i
      rw [eq] at later
      rw [poll, read_nil eq]
      simp [later, List.replicate_succ]
    | cons c rest =>
      have tail : (sourceWord s).drop (i + 1) = rest := by
        rw [← List.drop_drop, eq]
        rfl
      have later := ih (i + 1)
      rw [tail] at later
      rw [poll, read_cons eq]
      simp [later, Nat.succ_min_succ, Nat.succ_sub_succ_eq_sub,
        Nat.add_assoc, Nat.add_comm 1]

theorem poll_prefix (s : String) (n : Nat) (bound : n ≤ s.length) :
    poll s.toByteArray n 0 = some (((sourceWord s).take n).map some, currentOffset s n) := by
  have trace := poll_cursor s n 0
  simpa only [(MatchRelA3ValidatorCalls.chars_start s).1, List.drop_zero,
    MatchSubjectIdentity.source_length, Nat.sub_eq_zero_of_le bound, List.replicate_zero,
    List.append_nil, Nat.min_eq_left bound, Nat.zero_add] using trace

theorem poll_exhausted (s : String) :
    poll s.toByteArray (s.length + 1) 0 =
      some ((sourceWord s).map some ++ [none], s.utf8ByteSize) := by
  have last := MatchRelA3Counters.chars_next s s.length
  have atEnd : (RustSearchWitness.decode s)[s.length]? = none := by
    exact List.getElem?_eq_none_iff.mpr (MatchSubjectIdentity.source_length s).le
  rw [atEnd] at last
  have trace := poll_cursor s (s.length + 1) 0
  have enough := (MatchSubjectIdentity.source_length s).le.trans (Nat.le_succ _)
  simpa only [(MatchRelA3ValidatorCalls.chars_start s).1, List.drop_zero,
    MatchSubjectIdentity.source_length, Nat.add_sub_cancel_left, List.take_of_length_le enough,
    Nat.min_eq_right (Nat.le_succ _), Nat.zero_add, last.2, List.replicate_one] using trace

/-- Offsets for every reached scalar cursor are UTF-8 boundaries. They and
the scalar counter are exact machine words on an addressable Rust slice. -/
theorem cursor_bounds (s : String) {i : Nat} (used : i ≤ s.length)
    (fits : s.utf8ByteSize < 2^63) :
    (⟨currentOffset s i⟩ : String.Pos.Raw).IsValid s ∧
    i ≤ currentOffset s i ∧ currentOffset s i ≤ s.utf8ByteSize ∧
    (UInt64.ofNat i).toNat = i ∧
    (UInt64.ofNat (currentOffset s i)).toNat = currentOffset s i := by
  have upper := RustParserStream.offset_bounded s i
  have lower : i ≤ currentOffset s i := by
    have len := MatchRelA3Counters.scalar_count_le_utf8_bytes
      (String.ofList (s.toList.take i))
    rw [RustSearchWitness.decode, List.length_map, String.toList_ofList, List.length_take,
      String.length_toList, Nat.min_eq_left used] at len
    rw [RustParserStream.current_offset_exact, RustParserStream.byte_width_exact]
    exact len
  refine ⟨RustParserStream.offset_boundary s i, lower, upper, ?_, ?_⟩ <;>
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

theorem read_progress {bytes : ByteArray} {off stop : Nat} {c : Scalar}
    (found : read bytes off = some (some (c, stop))) :
    stop = off + (RustDebugChar.toChar c).utf8Size ∧ off < stop ∧ stop ≤ bytes.size := by
  unfold read at found
  split at found
  · cases found
  · obtain ⟨ch, decoded, out⟩ := Option.map_eq_some_iff.mp found
    cases out
    rw [RustDebugChar.toChar_ofChar]
    exact ⟨rfl, Nat.lt_add_of_pos_right ch.utf8Size_pos,
      ByteArray.le_size_of_utf8DecodeChar?_eq_some decoded⟩

/-- Truncation, an interior continuation byte and a cursor beyond the slice
all fail. Empty input produces an ordinary EOF. -/
theorem byte_controls :
    read "".toByteArray 0 = some none ∧
    read "雪".toByteArray 0 = some (some (RustDebugChar.ofChar '雪', 3)) ∧
    read "雪".toByteArray 1 = none ∧
    read "雪".toByteArray 4 = none ∧
    read (ByteArray.mk #[0xe9, 0x9b]) 0 = none ∧
    poll "a雪".toByteArray 3 0 =
      some ([some (RustDebugChar.ofChar 'a'), some (RustDebugChar.ofChar '雪'), none], 4) := by
  decide +kernel

end RegexRel.SourceMatch.Subject
