module

public import RegexRel.MatchRelA3Counters

@[expose] public section
namespace RegexRel.MatchRelA3ValidatorCalls

open MatchRelA3Counters (charsNext chars_next)
open RustParserStream (byteWidth currentOffset current_offset_exact span_valid)
open RustSearchWitness (decode)

def inputBytes (input : String) : List UInt8 := input.toByteArray.data.toList

def remainingBytes (input : String) (cursor : Nat) : List UInt8 :=
  (inputBytes input).drop (currentOffset input cursor)

private theorem input_bytes_eq (input : String) :
    inputBytes input = input.toList.flatMap String.utf8EncodeChar := by
  unfold inputBytes
  rw [← String.utf8Encode_toList]
  simp only [List.utf8Encode, List.toList_toArray]

private theorem flattened_length (chars : List Char) :
    (chars.flatMap String.utf8EncodeChar).length = byteWidth chars := by
  induction chars with
  | nil => rfl
  | cons ch rest ih =>
    simp only [List.flatMap_cons, List.length_append, String.length_utf8EncodeChar, ih, byteWidth]

/-- At each scalar cursor, the remaining interval in the original UTF-8
bytes exactly encodes the remaining character list. -/
theorem remaining_bytes_exact (input : String) (cursor : Nat) :
    remainingBytes input cursor = (input.toList.drop cursor).flatMap String.utf8EncodeChar := by
  unfold remainingBytes
  rw [input_bytes_eq, current_offset_exact, ← flattened_length]
  have splitBytes := congrArg (List.flatMap String.utf8EncodeChar)
    (List.take_append_drop cursor input.toList)
  rw [List.flatMap_append] at splitBytes
  rw [← splitBytes, List.drop_left]

/-- The pinned str::chars and identity Chars::into_iter observations use
cursor zero. The external Rust contract identifies the iterator view with
the scalar decoding of the same valid UTF-8 str. -/
theorem chars_start (input : String) :
    currentOffset input 0 = 0 ∧ remainingBytes input 0 = inputBytes input := by
  have start : currentOffset input 0 = 0 := by rw [current_offset_exact]; rfl
  exact ⟨start, by simp [remainingBytes, start]⟩

/-- A successful external Chars::next call satisfying charsNext
consumes exactly the returned character's bytes from the original input.
An exhausted call leaves the cursor and empty suffix in place. -/
theorem chars_next_consumed (input : String) (cursor : Nat) :
    match (decode input)[cursor]? with
    | none =>
      charsNext input cursor = (none, cursor) ∧
      currentOffset input cursor = input.utf8ByteSize ∧ remainingBytes input cursor = []
    | some scalar =>
      charsNext input cursor = (some scalar, cursor + 1) ∧
      remainingBytes input cursor =
        String.utf8EncodeChar (RustDebugChar.toChar scalar) ++ remainingBytes input (cursor + 1) ∧
      currentOffset input cursor < currentOffset input (cursor + 1) ∧
      currentOffset input (cursor + 1) ≤ input.utf8ByteSize := by
  have read := chars_next input cursor
  rw [decode, List.getElem?_map] at read ⊢
  cases observed : input.toList[cursor]? with
  | none =>
    rw [observed, Option.map_none] at read
    exact ⟨read.1, read.2, by
      rw [remaining_bytes_exact, List.drop_of_length_le (List.getElem?_eq_none_iff.mp observed)]
      rfl⟩
  | some ch =>
    rw [observed] at read
    simp only [Option.map_some, RustDebugChar.toChar_ofChar] at read ⊢
    refine ⟨read.1, ?_, ?_, RustParserStream.offset_bounded input (cursor + 1)⟩
    · rw [remaining_bytes_exact, remaining_bytes_exact,
        List.drop_eq_getElem?_toList_append (i := cursor), observed]
      rfl
    · rw [read.2.1]
      exact Nat.lt_add_of_pos_right ch.utf8Size_pos

theorem offset_monotone_bounded (input : String) {first last : Nat} (ordered : first ≤ last) :
    currentOffset input first ≤ currentOffset input last ∧
      currentOffset input last ≤ input.utf8ByteSize := by
  exact ⟨(span_valid input first last ordered).1, (span_valid input first last ordered).2.1⟩

def charsPolls (input : String) : Nat → Nat → List (Option Scalar) × Nat
  | 0, cursor => ([], cursor)
  | count + 1, cursor =>
    let (value, next) := charsNext input cursor
    let (later, stop) := charsPolls input count next
    (value :: later, stop)

/-- Repeated observations yield the consecutive scalar prefix, followed
by none for each excess poll. Exhaustion leaves the scalar cursor fixed. -/
theorem chars_polls_exact (input : String) (count cursor : Nat) :
    let rest := (decode input).drop cursor
    charsPolls input count cursor =
      ((rest.take count).map some ++ List.replicate (count - rest.length) none,
        cursor + min count rest.length) := by
  dsimp only
  induction count generalizing cursor with
  | zero => simp [charsPolls]
  | succ count ih =>
    have head : ((decode input).drop cursor).head? = (decode input)[cursor]? := List.head?_drop
    have read := chars_next input cursor
    rw [← head] at read
    cases rest : (decode input).drop cursor with
    | nil =>
      have stayed : charsNext input cursor = (none, cursor) := by rw [rest] at read; exact read.1
      have went := ih cursor
      rw [rest] at went
      rw [charsPolls, stayed]
      dsimp only
      rw [went]
      simp only [List.take_nil, List.map_nil, List.length_nil, Nat.sub_zero, List.nil_append,
        Nat.min_zero, Nat.add_zero, List.replicate_succ]
    | cons scalar later =>
      have advanced : charsNext input cursor = (some scalar, cursor + 1) := by
        rw [rest] at read
        exact read.1
      have suffix : (decode input).drop (cursor + 1) = later := by
        rw [← List.drop_drop, rest]
        rfl
      have went := ih (cursor + 1)
      rw [suffix] at went
      rw [charsPolls, advanced]
      dsimp only
      rw [went]
      simp [Nat.succ_min_succ, Nat.succ_sub_succ_eq_sub,
        Nat.add_assoc, Nat.add_comm 1]

/-- The Vec<usize>::deref slice and Vec<usize>::is_empty branch agree on
the same ordered subset. This observes successful standard-library calls
through the caller's array representation. -/
theorem vec_slice_empty (vec : Array Nat) (subset : List Nat) (represents : vec.toList = subset) :
    vec.size = subset.length ∧ vec.isEmpty = subset.isEmpty ∧
      ∀ i : Nat, vec[i]? = subset[i]? := by
  subst subset
  exact ⟨Array.size_eq_length_toList, Array.isEmpty_toList.symm, fun _ => (Array.getElem?_toList).symm⟩

end RegexRel.MatchRelA3ValidatorCalls
