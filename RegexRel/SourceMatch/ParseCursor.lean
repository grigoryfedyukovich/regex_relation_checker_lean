module

public import RegexRel.SourceMatch.ParseClassification
public import RegexRel.SourceMatch.Subject
public import RegexRel.SourceMatch.GraphStorage

/-!
# Parser::new, peek, peek_n, bump and current_offset

Build the character index from immutable UTF-8 bytes by the same byte
iterator used for the subject. Lookup is on the materialized array of
(offset, char) entries, including the one-scalar lookahead in a range.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Parse

open MatchRelG3RawNfa (NativeConfig)
open MatchRelB2MirCaptured (captured)
open MatchRelB2MirSafety (sliceLimit wordLimit)
open MatchRelC1NfaResource (FitsLayout requestCeiling)
open RustParserStream (Entry charIndicesFrom charIndices currentOffset peek peekN bump)
open RustPublicParsedMatch (sourceWord)

def collect (bytes : ByteArray) : Nat → Nat → Option (List Entry)
  | 0, _ => none
  | fuel + 1, offset => do
    let item ← Subject.read bytes offset
    match item with
    | none => return []
    | some (scalar, stop) =>
      let rest ← collect bytes fuel stop
      return ⟨offset, RustDebugChar.toChar scalar⟩ :: rest

theorem collect_suffix (s : String) (fuel i : Nat) (room : (s.toList.drop i).length < fuel) :
    collect s.toByteArray fuel (currentOffset s i) =
      some (charIndicesFrom (currentOffset s i) (s.toList.drop i)) := by
  induction fuel generalizing i with
  | zero => omega
  | succ fuel ih =>
    rw [collect]
    cases rest : s.toList.drop i with
    | nil =>
      have done : (sourceWord s).drop i = [] := by simp [sourceWord, ← List.map_drop, rest]
      rw [Subject.read_nil done]
      rfl
    | cons c tail =>
      have step : (sourceWord s).drop i = RustDebugChar.ofChar c :: tail.map RustDebugChar.ofChar := by
        simp [sourceWord, ← List.map_drop, rest]
      have nth : s.toList[i]? = some c := by rw [← List.head?_drop, rest]; rfl
      have read : peek s i = some ⟨currentOffset s i, c⟩ := by
        rw [RustParserStream.peek_exact, nth, RustParserStream.current_offset_exact]; rfl
      have advance := (RustParserStream.bump_success s i _ read).2.2.2.1
      have tailEq : s.toList.drop (i + 1) = tail := by rw [← List.drop_drop, rest]; rfl
      rw [rest, List.length_cons] at room
      have later := ih (i + 1) (by rw [tailEq]; omega)
      rw [tailEq, advance] at later
      rw [Subject.read_cons step]
      simp only [bind, Option.bind, later, RustDebugChar.toChar_ofChar, pure,
        charIndicesFrom, advance]

theorem collect_exact (s : String) :
    collect s.toByteArray (s.utf8ByteSize + 1) 0 = some (charIndices s) := by
  have got := collect_suffix s (s.utf8ByteSize + 1) 0
    (by simpa using Nat.lt_succ_of_le (MatchRelB2MirSafety.scalar_count_input s))
  simpa [charIndices, RustParserStream.current_offset_exact, RustParserStream.byteWidth] using got

theorem count_from (cs : List Char) (start : Nat) :
    (charIndicesFrom start cs).length = cs.length := by
  induction cs generalizing start with
  | nil => rfl
  | cons c cs ih => simp only [charIndicesFrom, List.length_cons, ih]

theorem count (s : String) : (charIndices s).length = s.toList.length :=
  count_from s.toList 0

def new (cfg : NativeConfig) (s : String) : Option MatchRelB2MirParse.Parser := do
  let entries ← collect s.toByteArray (s.utf8ByteSize + 1) 0
  return ⟨s, entries, 0, cfg.policy⟩

theorem new_exact (cfg : NativeConfig) (s : String) : new cfg s = some (captured.new s cfg.policy) := by
  rw [new, collect_exact]
  rfl

def atWord (s : String) (pos : BitVec 64) : Option Entry :=
  (charIndices s).toArray[pos.toNat]?

theorem lookup (s : String) (i : Nat) (width : i ≤ wordLimit) :
    atWord s (.ofNat 64 i) = peek s i := by
  have fit : i < 2^64 := by unfold wordLimit at width; omega
  simp only [atWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit, List.getElem?_toArray, peek]

def bumpWord (s : String) (pos : BitVec 64) : Option Entry × BitVec 64 :=
  let saved := atWord s pos
  (saved, if saved.isSome then pos + 1 else pos)

structure IndexReady (s : String) : Prop where
  bytes : s.utf8ByteSize ≤ sliceLimit
  layout : FitsLayout 16 (requestCeiling 4 s.toList.length)

theorem position (s : String) (i : Nat) (ready : IndexReady s) (pos : i ≤ s.toList.length) :
    i ≤ wordLimit ∧ (BitVec.ofNat 64 i + 1).toNat = i + 1 ∧ i + 1 ≤ wordLimit := by
  have bound := (MatchRelB2MirSafety.cursor_additions s i pos ready.bytes).1
  have fits : i + 1 < 2^64 := by unfold wordLimit at bound; omega
  refine ⟨by omega, ?_, bound⟩
  rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]

theorem peek_n_one (s : String) (i : Nat) (ready : IndexReady s) (pos : i ≤ s.toList.length) :
    atWord s (.ofNat 64 i + 1) = peekN s i 1 := by
  rw [atWord, (position s i ready pos).2.1]
  simp [peekN, peek]

theorem offset (s : String) (i : Nat) (ready : IndexReady s) (pos : i ≤ s.toList.length) :
    ((atWord s (.ofNat 64 i)).map Entry.offset).getD s.utf8ByteSize = currentOffset s i := by
  rw [lookup s i (position s i ready pos).1]
  rfl

theorem slash_offset (s : String) (i : Nat) (ready : IndexReady s)
    (read : RustParserRecursive.nextChar s i = some '\\') :
    ((atWord s (.ofNat 64 (i + 1 - 1))).map Entry.offset).getD 0 = currentOffset s i := by
  obtain ⟨entry, seen, _⟩ := Option.map_eq_some_iff.mp read
  have observed := RustParserStream.bump_success s i entry seen
  rw [Nat.add_sub_cancel, lookup _ _ (position s i ready observed.2.1.le).1, seen]
  exact observed.2.2.1

theorem read_cell (s : String) (i : Nat) (ready : IndexReady s) (entry : Entry)
    (seen : peek s i = some entry) :
    Graph.Cell 16 s.toList.length i ∧
    entry.offset + entry.character.utf8Size ≤ s.utf8ByteSize ∧
    entry.offset + 1 ≤ s.utf8ByteSize ∧ entry.offset + entry.character.utf8Size ≤ wordLimit := by
  have inside := (RustParserStream.bump_success s i entry seen).2.1
  exact ⟨Graph.cell (by decide)
    (MatchRelC1NfaResource.layout_mono (MatchRelC1NfaResource.exact_request_le_ceiling 4 _)
      ready.layout) inside, MatchRelB2MirSafety.byte_additions _ _ _ seen ready.bytes⟩

theorem bump_exact (s : String) (i : Nat) (ready : IndexReady s) (pos : i ≤ s.toList.length) :
    let step := bumpWord s (.ofNat 64 i)
    (step.1, step.2.toNat) = bump s i ∧ step.2.toNat ≤ s.toList.length := by
  obtain ⟨width, increment, _⟩ := position s i ready pos
  have fit : i < 2^64 := by unfold wordLimit at width; omega
  dsimp only [bumpWord]
  rw [lookup _ _ width]
  cases seen : peek s i with
  | none =>
    simp only [bump, seen, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt fit]
    exact ⟨trivial, pos⟩
  | some entry =>
    have bound := (RustParserStream.bump_success s i entry seen).2.1
    simp only [bump, seen, Option.isSome_some, ↓reduceIte, increment]
    exact ⟨trivial, bound⟩

end RegexRel.SourceMatch.Parse
