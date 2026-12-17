module

public import RegexRel.RegexSourceLanguage

@[expose] public section

namespace RegexRel.RustParserStream

open RustAstAdapter (Span)

def byteWidth : List Char → Nat
  | [] => 0
  | ch :: rest => ch.utf8Size + byteWidth rest

theorem byte_width_exact (chars : List Char) : byteWidth chars = (String.ofList chars).utf8ByteSize := by
  induction chars with
  | nil => rfl
  | cons first rest ih =>
    have split : String.ofList (first :: rest) = String.singleton first ++ String.ofList rest := by
      change String.ofList ([first] ++ rest) = _
      rw [String.ofList_append]
      rfl
    rw [byteWidth, ih, split, String.utf8ByteSize_append, String.utf8ByteSize_singleton]

structure Entry where
  offset : Nat
  character : Char
  deriving DecidableEq

def charIndicesFrom (offset : Nat) : List Char → List Entry
  | [] => []
  | first :: rest => ⟨offset, first⟩ :: charIndicesFrom (offset + first.utf8Size) rest

def charIndices (input : String) : List Entry := charIndicesFrom 0 input.toList

def peek (input : String) (cursor : Nat) : Option Entry := (charIndices input)[cursor]?

def peekN (input : String) (cursor distance : Nat) : Option Entry :=
  peek input (cursor + distance)

def bump (input : String) (cursor : Nat) : Option Entry × Nat :=
  match peek input cursor with
  | none => (none, cursor)
  | some entry => (some entry, cursor + 1)

def currentOffset (input : String) (cursor : Nat) : Nat :=
  ((peek input cursor).map Entry.offset).getD input.utf8ByteSize

def sourceSpan (input : String) (start stop : Nat) : Span :=
  ⟨currentOffset input start, currentOffset input stop⟩

private theorem indexed_get (chars : List Char) (offset cursor : Nat) :
    (charIndicesFrom offset chars)[cursor]? =
      chars[cursor]?.map (fun ch => ⟨offset + byteWidth (chars.take cursor), ch⟩) := by
  induction chars generalizing offset cursor with
  | nil => simp [charIndicesFrom]
  | cons first rest ih =>
    cases cursor with
    | zero => simp [charIndicesFrom, byteWidth]
    | succ cursor =>
      simp only [charIndicesFrom, List.getElem?_cons_succ, List.take_succ_cons, byteWidth, ih, Nat.add_assoc]

theorem peek_exact (input : String) (cursor : Nat) :
    peek input cursor = input.toList[cursor]?.map (fun ch => ⟨byteWidth (input.toList.take cursor), ch⟩) := by
  simpa [peek, charIndices] using indexed_get input.toList 0 cursor

theorem peek_n_exact (input : String) (cursor distance : Nat) :
    peekN input cursor distance =
      input.toList[cursor + distance]?.map (fun ch => ⟨byteWidth (input.toList.take (cursor + distance)), ch⟩) :=
  peek_exact input (cursor + distance)

theorem end_of_input (input : String) (cursor : Nat) :
    peek input cursor = none ↔ input.toList.length ≤ cursor := by
  rw [peek_exact, Option.map_eq_none_iff, List.getElem?_eq_none_iff]

theorem current_offset_exact (input : String) (cursor : Nat) :
    currentOffset input cursor = byteWidth (input.toList.take cursor) := by
  rw [currentOffset, peek_exact]
  cases read : input.toList[cursor]? with
  | some ch => rfl
  | none =>
    have atEnd := List.getElem?_eq_none_iff.mp read
    simp only [Option.map_none, Option.getD_none, List.take_of_length_le atEnd, byte_width_exact,
      String.ofList_toList]

theorem offset_boundary (input : String) (cursor : Nat) :
    (⟨currentOffset input cursor⟩ : String.Pos.Raw).IsValid input := by
  apply String.Pos.Raw.isValid_iff_exists_take_toList.mpr
  exact ⟨cursor, (current_offset_exact input cursor).trans (byte_width_exact _)⟩

theorem offset_bounded (input : String) (cursor : Nat) :
    currentOffset input cursor ≤ input.utf8ByteSize := by
  have boundary := (offset_boundary input cursor).le_rawEndPos
  exact String.Pos.Raw.le_iff.mp boundary

private theorem take_mono (chars : List Char) {earlier later : Nat} (indices : earlier ≤ later) :
    byteWidth (chars.take earlier) ≤ byteWidth (chars.take later) := by
  induction chars generalizing earlier later with
  | nil => simp
  | cons first rest ih =>
    cases earlier with
    | zero => simp [byteWidth]
    | succ earlier =>
      cases later with
      | zero => omega
      | succ later =>
        simp only [List.take_succ_cons, byteWidth]
        exact Nat.add_le_add_left (ih (Nat.le_of_succ_le_succ indices)) _

private theorem successor_width (chars : List Char) (cursor : Nat) {ch : Char}
    (read : chars[cursor]? = some ch) :
    byteWidth (chars.take (cursor + 1)) = byteWidth (chars.take cursor) + ch.utf8Size := by
  induction chars generalizing cursor with
  | nil => contradiction
  | cons first rest ih =>
    cases cursor with
    | zero =>
      have same : first = ch := Option.some.inj read
      simp [byteWidth, same]
    | succ cursor =>
      change rest[cursor]? = some ch at read
      simp only [List.take_succ_cons, byteWidth, ih cursor read, Nat.add_assoc]

theorem bump_success (input : String) (cursor : Nat) (entry : Entry)
    (read : peek input cursor = some entry) :
    bump input cursor = (some entry, cursor + 1) ∧ cursor < input.toList.length ∧
    entry.offset = currentOffset input cursor ∧
    currentOffset input (cursor + 1) = entry.offset + entry.character.utf8Size ∧
    entry.offset < currentOffset input (cursor + 1) := by
  have original := read
  rw [peek_exact] at read
  obtain ⟨ch, nth, rfl⟩ := Option.map_eq_some_iff.mp read
  have inRange : cursor < input.toList.length := by
    by_contra outside
    have none := List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt outside)
    rw [nth] at none
    contradiction
  have exactStart := current_offset_exact input cursor
  have exactEnd := (current_offset_exact input (cursor + 1)).trans (successor_width input.toList cursor nth)
  refine ⟨by simp [bump, original], inRange, exactStart.symm, exactEnd, ?_⟩
  rw [exactEnd]
  exact Nat.lt_add_of_pos_right ch.utf8Size_pos

theorem bump_refuses_end (input : String) (cursor : Nat) (outside : input.toList.length ≤ cursor) :
    bump input cursor = (none, cursor) ∧ currentOffset input cursor = input.utf8ByteSize := by
  have absent := (end_of_input input cursor).mpr outside
  simp [bump, currentOffset, absent]

theorem span_valid (input : String) (start stop : Nat) (ordered : start ≤ stop) :
    (sourceSpan input start stop).start ≤ (sourceSpan input start stop).stop ∧
    (sourceSpan input start stop).stop ≤ input.utf8ByteSize ∧
    (⟨(sourceSpan input start stop).start⟩ : String.Pos.Raw).IsValid input ∧
    (⟨(sourceSpan input start stop).stop⟩ : String.Pos.Raw).IsValid input := by
  have offsets : currentOffset input start ≤ currentOffset input stop := by
    rw [current_offset_exact, current_offset_exact]
    exact take_mono input.toList ordered
  exact ⟨offsets, offset_bounded input stop, offset_boundary input start, offset_boundary input stop⟩

theorem cursor_contract (input : String) (cursor : Nat) :
    (peek input cursor = none ↔ input.toList.length ≤ cursor) ∧
    (∀ distance, peekN input cursor distance =
      input.toList[cursor + distance]?.map (fun ch => ⟨byteWidth (input.toList.take (cursor + distance)), ch⟩)) ∧
    (∀ entry, peek input cursor = some entry →
      bump input cursor = (some entry, cursor + 1) ∧
      currentOffset input (cursor + 1) = entry.offset + entry.character.utf8Size) ∧
    (⟨currentOffset input cursor⟩ : String.Pos.Raw).IsValid input ∧
    currentOffset input cursor ≤ input.utf8ByteSize := by
  refine ⟨end_of_input input cursor, peek_n_exact input cursor, ?_, offset_boundary input cursor,
    offset_bounded input cursor⟩
  intro entry read
  obtain ⟨next, _, _, ending, _⟩ := bump_success input cursor entry read
  exact ⟨next, ending⟩

namespace Controls

theorem mixed_scalar_widths :
    peek "aé😀" 0 = some ⟨0, 'a'⟩ ∧ peekN "aé😀" 0 1 = some ⟨1, 'é'⟩ ∧
    bump "aé😀" 2 = (some ⟨3, '😀'⟩, 3) ∧ peek "aé😀" 3 = none ∧ currentOffset "aé😀" 3 = 7 := by
  decide +kernel

end Controls

end RegexRel.RustParserStream
