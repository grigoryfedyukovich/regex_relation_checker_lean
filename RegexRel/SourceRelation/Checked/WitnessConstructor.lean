module

public import RegexRel.SourceRelation.Checked.WitnessBytes
public import RegexRel.MatchRelA4ReportLeaves

/-! Interpret the selected Witness constructor with a byte-backed Chars
cursor. Dereferencing and cursor initialization retain the same buffer.
Counting polls to its end without a caller-supplied scalar count. Generic
Into<String> is specialized to the concrete relation text for these calls. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.WitnessConstructor

open SourceMatch
open SourceMatch.Trust
open RustParserStream (currentOffset)
open RustPublicParsedMatch (sourceWord)
open MatchRelA4ReportLeaves (WitnessBlock witnessNew pinnedWitness Regs)
open MatchReport (Evidence)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

def countFrom (bytes : ByteArray) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, offset => do
    match ← ScalarRoute.read bytes offset with
    | none => some 0
    | some (_, next) => (countFrom bytes fuel next).map Nat.succ

def count (bytes : ByteArray) : Option Nat := countFrom bytes (bytes.size + 1) 0

theorem countFrom_exact (text : String) (fuel i : Nat)
    (room : ((sourceWord text).drop i).length < fuel) :
    countFrom text.toUTF8 fuel (currentOffset text i) =
      some ((sourceWord text).drop i).length := by
  induction fuel generalizing i with
  | zero => omega
  | succ fuel ih =>
    cases left : (sourceWord text).drop i with
    | nil =>
      have poll : Subject.read text.toUTF8 (currentOffset text i) = some none := Subject.read_nil left
      rw [countFrom, ScalarRoute.read_exact, poll]
      rfl
    | cons ch rest =>
      have tail : (sourceWord text).drop (i + 1) = rest := by
        rw [← List.drop_drop, left]
        rfl
      have enough : ((sourceWord text).drop (i + 1)).length < fuel := by
        rw [left, List.length_cons] at room
        rw [tail]
        omega
      have poll : Subject.read text.toUTF8 (currentOffset text i) =
          some (some (ch, currentOffset text (i + 1))) := Subject.read_cons left
      rw [countFrom, ScalarRoute.read_exact, poll]
      simp only [Bind.bind, Option.bind_some, ih (i + 1) enough, tail, Option.map_some, List.length_cons]

theorem count_exact (text : String) : count text.toUTF8 = some text.length := by
  have bound : text.length ≤ text.utf8ByteSize := by
    simpa [RustSearchWitness.decode, String.length_toList] using
      MatchRelA3Counters.scalar_count_le_utf8_bytes text
  have room : ((sourceWord text).drop 0).length < text.toUTF8.size + 1 := by
    simpa [MatchSubjectIdentity.source_length] using Nat.lt_succ_of_le bound
  simpa [count, (MatchRelA3ValidatorCalls.chars_start text).1,
    MatchSubjectIdentity.source_length] using countFrom_exact text _ 0 room

def header : String :=
  "fn report::<impl at src/report.rs:40:1: 40:13>::new(_1: std::string::String, _2: impl Into<String>) -> Witness {"

structure Code where
  deref : Nat × Nat × Nat × Nat × Nat
  chars : Nat × Nat × Nat
  count : Nat × Nat × Nat
  convert : Nat × Nat × Nat
  ret : Nat × Nat × Nat
  deriving DecidableEq, Repr

def Code.body (code : Code) : List WitnessBlock :=
  let ⟨ref, source, dest, arg, next⟩ := code.deref
  let ⟨cursor, slice, charsNext⟩ := code.chars
  let ⟨n, cursorArg, countNext⟩ := code.count
  let ⟨relation, relArg, convNext⟩ := code.convert
  let ⟨value, related, codepoints⟩ := code.ret
  [.deref ref source dest arg next, .chars cursor slice charsNext, .count n cursorArg countNext,
    .intoString relation relArg convNext, .ret value related codepoints]

def expected : Code := ⟨⟨6,1,5,6,1⟩,⟨4,5,2⟩,⟨3,4,3⟩,⟨7,2,4⟩,⟨1,7,3⟩⟩

def read (mir : String) : Option Code := do
  let rows := Artifact.rows mir
  let [entry] := rows.filter (·.startsWith "fn report::<impl at src/report.rs:40:1: 40:13>::new(")
    | none
  let (body, _) ← Artifact.readBody header (rows.dropWhile (· != entry))
  let lines := Artifact.rows body
  let scan := fun n (pattern : String) => do
    let block ← Reconstruct.selectBlock lines n
    CallRoute.scan pattern.toList block.toList
  let [ref,source,dest,arg,next] ← scan 0 r###"        _§ = &_§;
        _§ = <std::string::String as Deref>::deref(move _§) -> [return: bb§, unwind unreachable];
"### | none
  let [cursor,slice,charsNext] ← scan 1 r###"        _§ = core::str::<impl str>::chars(copy _§) -> [return: bb§, unwind unreachable];
"### | none
  let [n,cursorArg,countNext] ← scan 2 r###"        _§ = <Chars<'_> as Iterator>::count(move _§) -> [return: bb§, unwind unreachable];
"### | none
  let [relation,relArg,convNext] ← scan 3 r###"        _§ = <impl Into<String> as Into<std::string::String>>::into(copy _§) -> [return: bb§, unwind unreachable];
"### | none
  let [value,related,codepoints] ← scan 4 r###"        _0 = Witness { value: copy _§, relation: move _§, codepoints: copy _§ };
        return;
"### | none
  return ⟨⟨ref,source,dest,arg,next⟩,⟨cursor,slice,charsNext⟩,⟨n,cursorArg,countNext⟩,
    ⟨relation,relArg,convNext⟩,⟨value,related,codepoints⟩⟩

structure Image (mir : String) where
  code : Code
  bound : read mir = some code
  exactCode : code = expected

def decode (mir : String) : Option (Image mir) :=
  match h : read mir with
  | none => none
  | some c => if same : c = expected then some ⟨c,h,same⟩ else none

inductive Value where
  | owned (text : String) (bytes : ByteArray)
  | borrowed (bytes : ByteArray)
  | slice (bytes : ByteArray)
  | cursor (bytes : ByteArray)
  | number (n : Nat)

def evaluate (body : List WitnessBlock) : Nat → Nat → Regs Value → Option Evidence
  | 0, _, _ => none
  | fuel + 1, pc, regs => do
    match ← body[pc]? with
    | .deref ref source dest arg next =>
      let .owned _ bytes ← regs.get source | none
      let loan := (ref, .borrowed bytes) :: regs
      let .borrowed value ← List.lookup arg loan | none
      evaluate body fuel next ((dest, .slice value) :: loan)
    | .chars dest source next =>
      let .slice bytes ← regs.get source | none
      evaluate body fuel next ((dest, .cursor bytes) :: regs)
    | .count dest source next =>
      let .cursor bytes ← regs.get source | none
      let n ← count bytes
      evaluate body fuel next ((dest, .number n) :: regs)
    | .intoString dest source next =>
      let .owned text bytes ← regs.get source | none
      evaluate body fuel next ((dest, .owned text bytes) :: regs)
    | .ret value relation n =>
      let .owned text _ ← regs.get value | none
      let .owned tag _ ← regs.get relation | none
      let .number codepoints ← regs.get n | none
      return ⟨text,tag,codepoints⟩

def Code.execute (code : Code) (value : String) (bytes : ByteArray) (relation : String) :
    Option Evidence :=
  evaluate code.body code.body.length 0 [(1, .owned value bytes), (2, .owned relation relation.toUTF8)]

theorem execute_exact {mir : String} (image : Image mir) (value relation : String) :
    image.code.execute value value.toUTF8 relation = some (witnessNew value relation) := by
  rw [image.exactCode]
  change (count value.toUTF8).bind (fun n => some (⟨value,relation,n⟩ : Evidence)) = _
  rw [count_exact]
  rfl

theorem execute_pinned {mir : String} (image : Image mir) (value relation : String) :
    image.code.execute value value.toUTF8 relation =
      MatchRelA4ReportLeaves.runWitness pinnedWitness MatchRelA4ReportLeaves.standardWitnessCalls
        value relation := by
  rw [execute_exact, MatchRelA4ReportLeaves.witness_new_exact]

end RegexRel.SourceRelation.Checked.WitnessConstructor
