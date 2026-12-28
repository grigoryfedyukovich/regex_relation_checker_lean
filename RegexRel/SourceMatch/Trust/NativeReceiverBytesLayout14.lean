module

public import RegexRel.SourceMatch.Trust.NativeLoan14
public import RegexRel.SourceMatch.Trust.MirCursorModel14
public import RegexRel.SourceMatch.Trust.VecHeader14
public import RegexRel.SourceMatch.Trust.VecPayload14

/-! A supplied physical layout for the fields projected by the captured
Parser methods. The MIR establishes the projection indices and types.
A caller must establish their byte offsets, field encodings, and readable
and disjoint regions through this relation. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeReceiverBytesLayout14

open MirIntervalBytes14 (Byte Heap readBytes writeBytes encode32 decode32)
open VecHeader14 (encodeWord decodeWord)
open MirCursor14 (Cursor)
open RustParserStream (Entry)
open RegexSourceLanguage (Policy)

structure Layout where
  inputPointer : Nat
  inputLength : Nat
  charsPointer : Nat
  charsLength : Nat
  position : Nat
  configPointer : Nat
  entryStride : Nat
  entryOffset : Nat
  entryChar : Nat
  alphabet : Nat
  newline : Nat
  maxRepeat : Nat
  asciiTag : Byte
  unicodeTag : Byte

structure Targets where
  input : Nat
  chars : Nat
  config : Nat

def readWord (h : Heap) (p : Nat) : Option Nat :=
  (readBytes h p 8).bind decodeWord

def readScalar (h : Heap) (p : Nat) : Option Char := do
  let u ← (readBytes h p 4).bind decode32
  if Nat.isValidChar u.val then some (Char.ofNat u.val) else none

def scalarWord (c : Char) : MirInterval14.U32 := c.val.toBitVec.toFin

theorem readScalar_exact (h : Heap) (p : Nat) (c : Char)
    (loaded : readBytes h p 4 = some (encode32 (scalarWord c))) :
    readScalar h p = some c := by
  have legal : Nat.isValidChar c.toNat := c.valid
  have word : (scalarWord c).val = c.toNat := rfl
  simp [readScalar, loaded, MirIntervalBytes14.word_roundtrip, word, legal]

def readEntry (h : Heap) (l : Layout) (p i : Nat) : Option Entry := do
  let off ← readWord h (p + l.entryStride*i + l.entryOffset)
  let ch ← readScalar h (p + l.entryStride*i + l.entryChar)
  return ⟨off,ch⟩

def readPeek (h : Heap) (l : Layout) (base : Nat) : Option (Option Entry) := do
  let p ← readWord h (base+l.charsPointer)
  let n ← readWord h (base+l.charsLength)
  let i ← readWord h (base+l.position)
  if i < n then return some (← readEntry h l p i)
  else return none

def readInput (h : Heap) (l : Layout) (base : Nat) : Option (List Byte) := do
  let p ← readWord h (base+l.inputPointer)
  let n ← readWord h (base+l.inputLength)
  readBytes h p n

def readOffset (h : Heap) (l : Layout) (base : Nat) : Option Nat := do
  let item ← readPeek h l base
  match item with
  | some e => return e.offset
  | none => readWord h (base+l.inputLength)

def alphabetTag (l : Layout) : Alphabet → Byte
  | .ascii => l.asciiTag
  | .unicode => l.unicodeTag

def flagByte (flag : Bool) : Byte := if flag then 1 else 0

def readPolicy (h : Heap) (l : Layout) (base : Nat) : Option Policy := do
  let p ← readWord h (base+l.configPointer)
  let tag ← h (p+l.alphabet)
  let mode ← if tag = l.asciiTag then some Alphabet.ascii
    else if tag = l.unicodeTag then some Alphabet.unicode else none
  let flag ← h (p+l.newline)
  let newline ← if flag = 0 then some false else if flag = 1 then some true else none
  let maxRepeat ← readWord h (p+l.maxRepeat)
  return ⟨mode, newline, maxRepeat, 2^64-1⟩

def utf8 (s : String) : List Byte :=
  s.toUTF8.data.toList.map fun b => b.toBitVec.toFin

theorem utf8_size (s : String) : (utf8 s).length = s.utf8ByteSize := by
  simp [utf8]

/-- All immutable reads carry their extent and its separation from the
mutable position field. Values at padding addresses are unconstrained. -/
structure Field (bytes : Heap) (pos addr : Nat) (data : List Byte) : Prop where
  read : readBytes bytes addr data.length = some data
  bounded : addr + data.length ≤ 2^64
  apart : addr+data.length ≤ pos ∨ pos+8 ≤ addr

structure WordField (bytes : Heap) (pos addr val : Nat) : Prop where
  field : Field bytes pos addr (encodeWord val)
  fits : val < 2^64

theorem WordField.loaded {bytes pos addr val} (h : WordField bytes pos addr val) :
    readWord bytes addr = some val := by
  show (readBytes bytes addr (encodeWord val).length).bind decodeWord = _
  rw [h.field.read]
  exact VecHeader14.word_roundtrip _ h.fits

theorem byte_loaded {bytes pos addr b} (h : Field bytes pos addr [b]) :
    bytes addr = some b := by
  have got := h.read
  cases found : bytes addr <;> simp_all [readBytes]

structure Immutable (h : Heap) (base : Nat) (l : Layout) (t : Targets)
    (s : Cursor Policy) : Prop where
  stream : MirCursorModel14.Related s
  width : s.input.utf8ByteSize < 2^64
  tags : l.asciiTag ≠ l.unicodeTag
  inputPointer : WordField h (base+l.position) (base+l.inputPointer) t.input
  inputLength : WordField h (base+l.position) (base+l.inputLength) s.input.utf8ByteSize
  inputBytes : Field h (base+l.position) t.input (utf8 s.input)
  charsPointer : WordField h (base+l.position) (base+l.charsPointer) t.chars
  charsLength : WordField h (base+l.position) (base+l.charsLength) s.entries.length
  offsets : ∀ i e, s.entries[i]? = some e →
    WordField h (base+l.position) (t.chars+l.entryStride*i+l.entryOffset) e.offset
  scalars : ∀ i e, s.entries[i]? = some e →
    Field h (base+l.position) (t.chars+l.entryStride*i+l.entryChar) (encode32 (scalarWord e.character))
  configPointer : WordField h (base+l.position) (base+l.configPointer) t.config
  alphabet : Field h (base+l.position) (t.config+l.alphabet) [alphabetTag l s.config.alphabet]
  newline : Field h (base+l.position) (t.config+l.newline) [flagByte s.config.dotMatchesNewline]
  maxRepeat : WordField h (base+l.position) (t.config+l.maxRepeat) s.config.maxRepeat
  wordMax : s.config.wordMax = 2^64-1

structure Readable (h : Heap) (base : Nat) (l : Layout) (t : Targets)
    (s : Cursor Policy) : Prop where
  stable : Immutable h base l t s
  position : readWord h (base+l.position) = some s.pos
  bound : base+l.position+8 ≤ 2^64
  index : s.pos ≤ s.entries.length

theorem input_exact {h base l t s} (ok : Immutable h base l t s) :
    readInput h l base = some (utf8 s.input) := by
  have bytes := ok.inputBytes.read
  rw [utf8_size] at bytes
  simp [readInput, ok.inputPointer.loaded, ok.inputLength.loaded, bytes]

theorem entries_exact {h base l t s} (ok : Immutable h base l t s) {i : Nat} {e : Entry}
    (got : s.entries[i]? = some e) : readEntry h l t.chars i = some e := by
  simp [readEntry, (ok.offsets i e got).loaded,
    readScalar_exact _ _ _ (ok.scalars i e got).read]

theorem peek_exact {h base l t s} (ok : Readable h base l t s) :
    readPeek h l base = some (RustParserStream.peek s.input s.pos) := by
  have st := ok.stable
  have eq : s.entries[s.pos]? = RustParserStream.peek s.input s.pos := by
    rw [show s.entries = RustParserStream.charIndices s.input from st.stream]
    rfl
  cases got : s.entries[s.pos]? with
  | none =>
    have beyond := (List.getElem?_eq_none_iff).mp got
    simp [readPeek, st.charsPointer.loaded, st.charsLength.loaded, ok.position,
      Nat.not_lt_of_ge beyond, ← eq]
  | some e =>
    have inside := (List.getElem?_eq_some_iff.mp got).1
    simp [readPeek, st.charsPointer.loaded, st.charsLength.loaded, ok.position,
      inside, entries_exact st got, ← eq]
    obtain ⟨_, item⟩ := List.getElem?_eq_some_iff.mp got
    exact item.symm

theorem offset_exact {h base l t s} (ok : Readable h base l t s) :
    readOffset h l base = some (RustParserStream.currentOffset s.input s.pos) ∧
    (⟨RustParserStream.currentOffset s.input s.pos⟩ : String.Pos.Raw).IsValid s.input := by
  refine ⟨?_,RustParserStream.offset_boundary _ _⟩
  cases got : RustParserStream.peek s.input s.pos <;>
    simp [readOffset,peek_exact ok,got,RustParserStream.currentOffset,ok.stable.inputLength.loaded]

theorem policy_exact {h base l t s} (ok : Immutable h base l t s) :
    readPolicy h l base = some s.config := by
  obtain ⟨input, entries, pos, ⟨mode, flag, maxRepeat, wordMax⟩⟩ := s
  cases mode <;> cases flag <;>
    simp [readPolicy, ok.configPointer.loaded, byte_loaded ok.alphabet,
      byte_loaded ok.newline, ok.maxRepeat.loaded, alphabetTag, flagByte, Ne.symm ok.tags] <;> exact ok.wordMax.symm

def setPosition (h : Heap) (base : Nat) (l : Layout) (value : Nat) : Heap :=
  writeBytes h (base+l.position) (encodeWord value)

theorem position_read {h base l value} (fits : value < 2^64) :
    readWord (setPosition h base l value) (base+l.position) = some value := by
  show (readBytes (setPosition h base l value) (base+l.position)
    (encodeWord value).length).bind decodeWord = _
  rw [setPosition, MirIntervalBytes14.read_written]
  exact VecHeader14.word_roundtrip value fits

theorem position_frame (h : Heap) (base : Nat) (l : Layout) (value q : Nat)
    (away : q < base+l.position ∨ base+l.position+8 ≤ q) :
    setPosition h base l value q = h q :=
  MirIntervalBytes14.write_noninterference h _ _ _ away

private theorem Field.update {h base l addr data value}
    (f : Field h (base+l.position) addr data) :
    Field (setPosition h base l value) (base+l.position) addr data := by
  refine ⟨?_,f.bounded,f.apart⟩
  rw [VecPayload14.read_bytes_congr _ h _ _ (by
    intro q lo hi
    apply position_frame
    rcases f.apart with left | right
    · exact Or.inl (Nat.lt_of_lt_of_le hi left)
    · exact Or.inr (Nat.le_trans right lo))]
  exact f.read

private theorem WordField.update {h base l addr w value}
    (f : WordField h (base+l.position) addr w) :
    WordField (setPosition h base l value) (base+l.position) addr w :=
  ⟨f.field.update, f.fits⟩

theorem Immutable.update {h base l t s} (ok : Immutable h base l t s) (value : Nat) :
    Immutable (setPosition h base l value) base l t {s with pos := value} :=
  ⟨ok.stream,ok.width,ok.tags,ok.inputPointer.update,ok.inputLength.update,
    ok.inputBytes.update,ok.charsPointer.update,ok.charsLength.update,
    fun i e got => (ok.offsets i e got).update,fun i e got => (ok.scalars i e got).update,
    ok.configPointer.update,ok.alphabet.update,ok.newline.update,ok.maxRepeat.update,ok.wordMax⟩

theorem Readable.update {h base l t s value} (ok : Readable h base l t s)
    (inside : value ≤ s.entries.length) :
    Readable (setPosition h base l value) base l t {s with pos := value} :=
  ⟨ok.stable.update value, position_read (Nat.lt_of_le_of_lt inside ok.stable.charsLength.fits),
    ok.bound, inside⟩

end RegexRel.SourceMatch.Trust.NativeReceiverBytesLayout14
