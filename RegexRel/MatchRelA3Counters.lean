module

public import RegexRel.MirLocals
public import RegexRel.RustParserStream
public import RegexRel.RustSearchWitness

@[expose] public section

namespace RegexRel.MatchRelA3Counters

open RustParserStream

/-- The source-call projection of Chars::next, retaining the scalar index.
The Rust iterator contract supplies the byte-to-character correspondence. -/
def charsNext (input : String) (cursor : Nat) : Option Scalar × Nat :=
  let (entry, next) := bump input cursor
  (entry.map (RustDebugChar.ofChar ∘ Entry.character), next)

theorem chars_next (input : String) (cursor : Nat) :
    match (RustSearchWitness.decode input)[cursor]? with
    | none => charsNext input cursor = (none, cursor) ∧ currentOffset input cursor = input.utf8ByteSize
    | some scalar => charsNext input cursor = (some scalar, cursor + 1) ∧
      currentOffset input (cursor + 1) = currentOffset input cursor + (RustDebugChar.toChar scalar).utf8Size ∧
      (⟨currentOffset input (cursor + 1)⟩ : String.Pos.Raw).IsValid input := by
  rw [RustSearchWitness.decode, List.getElem?_map]
  cases read : input.toList[cursor]? with
  | none =>
      obtain ⟨atEnd, offset⟩ := bump_refuses_end input cursor (List.getElem?_eq_none_iff.mp read)
      exact ⟨by simp only [charsNext, atEnd, Option.map_none], offset⟩
  | some ch =>
      let entry : Entry := ⟨byteWidth (input.toList.take cursor), ch⟩
      have found : peek input cursor = some entry := by rw [peek_exact, read]; rfl
      obtain ⟨next, _, start, stop, _⟩ := bump_success input cursor entry found
      refine ⟨by rw [charsNext, next]; rfl, ?_,
        offset_boundary input (cursor + 1)⟩
      rw [RustDebugChar.toChar_ofChar, ← start]
      exact stop

private theorem length_le_byte_width (chars : List Char) : chars.length ≤ byteWidth chars := by
  induction chars with
  | nil => rfl
  | cons ch chars ih =>
      have width := ch.utf8Size_pos
      simp only [List.length_cons, byteWidth]
      omega

theorem scalar_count_le_utf8_bytes (input : String) :
    (RustSearchWitness.decode input).length ≤ input.utf8ByteSize := by
  have bound := length_le_byte_width input.toList
  rw [byte_width_exact, String.ofList_toList] at bound
  simpa only [RustSearchWitness.decode, List.length_map] using bound

/-- Any attempted scalar has room for one increment within usize on the
64-bit profile. The external premise is the bound on the addressable str. -/
theorem attempted_increment (input : String) (generated : UInt64)
    (live : generated.toNat < (RustSearchWitness.decode input).length)
    (bytesFit : input.utf8ByteSize ≤ MirLocals.maxWord) :
    (generated + 1).toNat = generated.toNat + 1 ∧ generated.toNat < MirLocals.maxWord := by
  have room := live.trans_le ((scalar_count_le_utf8_bytes input).trans bytesFit)
  refine ⟨?_, room⟩
  rw [UInt64.toNat_add]
  change (generated.toNat + 1) % (2 ^ 64) = generated.toNat + 1
  apply Nat.mod_eq_of_lt
  unfold MirLocals.maxWord at room
  omega

/-- The cap check on a fresh state allows the new vector length and its
returned index to be represented without modular reduction. -/
theorem fresh_slot_fits {size cap : Nat} (space : size < cap) (capFits : cap ≤ MirLocals.maxWord) :
    (UInt64.ofNat size).toNat = size ∧ (UInt64.ofNat (size + 1)).toNat = size + 1 := by
  simp only [UInt64.toNat_ofNat']
  unfold MirLocals.maxWord at capFits
  exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩

end RegexRel.MatchRelA3Counters
