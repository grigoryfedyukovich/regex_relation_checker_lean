module

public import RegexRel.SourceMatch.Trust.NativeReceiverBytes14
public import RegexRel.SourceMatch.Trust.NativeRootArena14

/-! The chosen model places the configuration, receiver header, packed
scalar table, and source bytes consecutively. The field offsets used by
this placement describe the model's representation. The MIR admission
does not certify this choice as the compiled Rust ABI. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeReceiverInit14

open NativeReceiverBytesLayout14
open MirIntervalBytes14 (Byte Heap readBytes writeBytes encode32)
open VecHeader14 (encodeWord)
open RustParserStream (Entry charIndices)
open RegexSourceLanguage (Policy)
open MirCursor14 (Cursor initial)

def origin : Nat := NativeRootArena14.initial.limit
def base : Nat := origin + 16

def layout (asciiTag unicodeTag : Byte) : Layout :=
  ⟨8,16,24,32,0,40,16,0,8,0,1,8,asciiTag,unicodeTag⟩

def targets (input : String) : Targets :=
  ⟨base+48+16*(charIndices input).length,base+48,origin⟩

def limit (input : String) : Nat := (targets input).input + input.utf8ByteSize

def configBytes (l : Layout) (p : Policy) : List Byte :=
  [alphabetTag l p.alphabet,flagByte p.dotMatchesNewline] ++ List.replicate 6 0 ++ encodeWord p.maxRepeat

def header (input : String) : List Byte :=
  encodeWord 0 ++ encodeWord (targets input).input ++ encodeWord input.utf8ByteSize ++
    encodeWord (targets input).chars ++ encodeWord (charIndices input).length ++ encodeWord origin

def row (e : Entry) : List Byte :=
  encodeWord e.offset ++ encode32 (scalarWord e.character) ++ List.replicate 4 0

def table (es : List Entry) : List Byte := es.flatMap row

def image (l : Layout) (p : Policy) (input : String) : List Byte :=
  configBytes l p ++ header input ++ table (charIndices input) ++ utf8 input

def install (before : Heap) (l : Layout) (p : Policy) (input : String) : Heap :=
  writeBytes before origin (image l p input)

@[simp] theorem config_size (l : Layout) (p : Policy) : (configBytes l p).length = 16 := by rfl
@[simp] theorem header_size (input : String) : (header input).length = 48 := by rfl
@[simp] theorem row_size (e : Entry) : (row e).length = 16 := by rfl

@[simp] theorem table_size (es : List Entry) : (table es).length = 16 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [table,show (es.flatMap row).length = 16 * es.length from ih]; omega

theorem end_exact (l : Layout) (p : Policy) (input : String) :
    origin+(image l p input).length = limit input := by
  simp only [image,List.length_append,config_size,header_size,table_size,utf8_size,limit,targets,base]
  omega

theorem install_frame (h : Heap) (l : Layout) (p : Policy) (input : String) (q : Nat)
    (outside : q < origin ∨ limit input ≤ q) : install h l p input q = h q := by
  unfold install
  apply MirIntervalBytes14.write_noninterference
  rwa [end_exact]

private theorem write_append (h : Heap) (start : Nat) (a b : List Byte) :
    writeBytes h start (a++b) = writeBytes (writeBytes h start a) (start+a.length) b := by
  induction a generalizing h start with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,MirIntervalBytes14.writeBytes,MirIntervalBytes14.writeBytes,ih]
    simp [Nat.add_assoc,Nat.add_comm]

private theorem read_part (h : Heap) (start : Nat) (a b c : List Byte) :
    readBytes (writeBytes h start (a++b++c)) (start+a.length) b.length = some b := by
  rw [write_append,write_append]
  rw [VecPayload14.read_bytes_congr _ (writeBytes (writeBytes h start a) (start+a.length) b)
    _ _ (by
      intro q _ hi
      apply MirIntervalBytes14.write_noninterference
      simp only [List.length_append]
      exact Or.inl (by omega))]
  exact MirIntervalBytes14.read_written _ _ _

private theorem field_slice {before l p input} (a b c : List Byte)
    (split : image l p input = a++b++c)
    (bound : limit input ≤ 2^64)
    (apart : origin+a.length+b.length ≤ base+l.position ∨ base+l.position+8 ≤ origin+a.length) :
    Field (install before l p input) (base+l.position) (origin+a.length) b := by
  refine ⟨by rw [install,split]; exact read_part _ _ _ _ _,?_,apart⟩
  have extent := end_exact l p input
  rw [split] at extent
  simp only [List.length_append] at extent
  omega

private theorem table_split {es : List Entry} {i : Nat} {e : Entry}
    (got : es[i]? = some e) :
    ∃ left right, table es = left ++ row e ++ right ∧ left.length = 16*i := by
  induction es generalizing i with
  | nil => simp at got
  | cons first rest ih =>
    cases i with
    | zero =>
      have eq : first = e := by simpa using got
      subst e
      exact ⟨[],table rest,rfl,rfl⟩
    | succ i =>
      obtain ⟨left,right,split,len⟩ := ih (by simpa using got)
      refine ⟨row first ++ left,right,?_,by simp [len,Nat.mul_succ,Nat.add_comm]⟩
      change row first ++ table rest = _
      simp [split,List.append_assoc]

theorem readable (before : Heap) (asciiTag unicodeTag : Byte) (p : Policy) (input : String)
    (tags : asciiTag ≠ unicodeTag) (bound : limit input ≤ 2^64)
    (repeatFits : p.maxRepeat < 2^64) (wordMax : p.wordMax = 2^64-1) :
    Readable (install before (layout asciiTag unicodeTag) p input) base
      (layout asciiTag unicodeTag) (targets input) (initial input p) := by
  let l := layout asciiTag unicodeTag
  let c := configBytes l p
  let t := targets input
  let es := table (charIndices input)
  let raw := utf8 input
  let b1 := encodeWord 0
  let b2 := encodeWord t.input
  let b3 := encodeWord input.utf8ByteSize
  let b4 := encodeWord t.chars
  let b5 := encodeWord (charIndices input).length
  let b6 := encodeWord origin
  have inputFit : input.utf8ByteSize < 2^64 := by
    change 128 + 16*(charIndices input).length + input.utf8ByteSize ≤ 2^64 at bound
    omega
  have ptrFit : t.input < 2^64 := by
    have h := bound
    change t.input + input.utf8ByteSize ≤ 2^64 at h
    by_cases empty : input.utf8ByteSize = 0
    · have emptyInput : input = "" := String.utf8ByteSize_eq_zero_iff.mp empty
      subst input
      decide
    · omega
  have charsFit : t.chars < 2^64 := by
    have extent : t.chars ≤ t.input := by simp [t,targets]
    omega
  have countFit : (charIndices input).length < 2^64 := by
    have headroom : base+48+16*(charIndices input).length < 2^64 := ptrFit
    omega
  have readPart (a b rest : List Byte) (split : image l p input = a++b++rest) :
      readBytes (install before l p input) (origin+a.length) b.length = some b := by
    rw [install,split]
    exact read_part _ _ _ _ _
  have fields (a b rest : List Byte) (split : image l p input = a++b++rest)
      (apart : origin+a.length+b.length ≤ base ∨ base+8 ≤ origin+a.length) :
      Field (install before l p input) base (origin+a.length) b := by
    exact field_slice a b rest split bound apart
  have cfgLen : c.length = 16 := config_size _ _
  have imageSplit : image l p input = c++b1++b2++b3++b4++b5++b6++es++raw := by
    simp [image,header,c,b1,b2,b3,b4,b5,b6,t,es,raw,List.append_assoc]
  have posRead := readPart c b1 (b2++b3++b4++b5++b6++es++raw)
    (by simp [imageSplit,List.append_assoc])
  have entryProof (i : Nat) (e : Entry) (got : (charIndices input)[i]? = some e) :
      WordField (install before l p input) base (t.chars+16*i) e.offset ∧
      Field (install before l p input) base (t.chars+16*i+8) (encode32 (scalarWord e.character)) := by
    obtain ⟨left,right,split,len⟩ := table_split got
    let pre := c++b1++b2++b3++b4++b5++b6++left
    have size : origin+pre.length = t.chars+16*i := by
      simp [pre,cfgLen,len,b1,b2,b3,b4,b5,b6,encodeWord,t,targets,base]; omega
    have offset : e.offset < 2^64 := by
      have exact := (RustParserStream.bump_success input i e got).2.2.1
      rw [exact]
      exact (RustParserStream.offset_bounded input i).trans_lt inputFit
    have off := fields pre (encodeWord e.offset)
      (encode32 (scalarWord e.character)++List.replicate 4 0++right++raw)
      (by simp [imageSplit,es,split,row,pre,List.append_assoc]) (Or.inr (by rw [size]; simp [t,targets]; omega))
    have scalar := fields (pre++encodeWord e.offset) (encode32 (scalarWord e.character))
      (List.replicate 4 0++right++raw)
      (by simp [imageSplit,es,split,row,pre,List.append_assoc])
      (Or.inr (by simp [encodeWord] at size ⊢; rw [← Nat.add_assoc,size]; simp [t,targets]; omega))
    have loc : origin+(pre++encodeWord e.offset).length = t.chars+16*i+8 := by
      simp [encodeWord,List.length_append]; omega
    rw [size] at off
    rw [loc] at scalar
    exact ⟨⟨off,offset⟩,scalar⟩
  refine ⟨⟨rfl,inputFit,tags,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,wordMax⟩,?_,?_,Nat.zero_le _⟩
  · refine ⟨?_,ptrFit⟩
    have f := fields (c++b1) b2 (b3++b4++b5++b6++es++raw)
      (by simp [imageSplit,List.append_assoc]) (Or.inr (by simp [b1,encodeWord,cfgLen,base]))
    exact f
  · refine ⟨?_,inputFit⟩
    have f := fields (c++b1++b2) b3 (b4++b5++b6++es++raw)
      (by simp [imageSplit,List.append_assoc]) (Or.inr (by simp [b1,b2,encodeWord,cfgLen,base]))
    exact f
  · have f := fields (c++header input++es) raw [] (by simp [image,raw,es,c])
      (Or.inr (by simp [es,cfgLen,base]; omega))
    have atInput : origin+(c++header input++es).length = t.input := by
      simp [cfgLen,es,t,targets,base]; omega
    rwa [atInput] at f
  · refine ⟨?_,charsFit⟩
    have f := fields (c++b1++b2++b3) b4 (b5++b6++es++raw)
      (by simp [imageSplit,List.append_assoc]) (Or.inr (by simp [b1,b2,b3,encodeWord,cfgLen,base]))
    exact f
  · refine ⟨?_,countFit⟩
    have f := fields (c++b1++b2++b3++b4) b5 (b6++es++raw)
      (by simp [imageSplit,List.append_assoc]) (Or.inr (by simp [b1,b2,b3,b4,encodeWord,cfgLen,base]))
    exact f
  · intro i e got
    exact (entryProof i e got).1
  · intro i e got
    exact (entryProof i e got).2
  · refine ⟨?_,by change 64 < 2^64; decide⟩
    have f := fields (c++b1++b2++b3++b4++b5) b6 (es++raw)
      (by simp [imageSplit,List.append_assoc]) (Or.inr (by simp [b1,b2,b3,b4,b5,encodeWord,cfgLen,base]))
    exact f
  · exact fields [] [alphabetTag l p.alphabet]
      ([flagByte p.dotMatchesNewline]++List.replicate 6 0++encodeWord p.maxRepeat++header input++es++raw)
      (by simp [image,configBytes,es,raw,List.append_assoc]) (Or.inl (by change 65 ≤ 80; decide))
  · exact fields [alphabetTag l p.alphabet] [flagByte p.dotMatchesNewline]
      (List.replicate 6 0++encodeWord p.maxRepeat++header input++es++raw)
      (by simp [image,configBytes,es,raw,List.append_assoc]) (Or.inl (by change 66 ≤ 80; decide))
  · refine ⟨?_,repeatFits⟩
    have f := fields ([alphabetTag l p.alphabet,flagByte p.dotMatchesNewline]++List.replicate 6 0)
      (encodeWord p.maxRepeat) (header input++es++raw)
      (by simp [image,configBytes,es,raw,List.append_assoc])
      (Or.inl (by simp [encodeWord,base]))
    change Field (install before l p input) base (origin+8) (encodeWord p.maxRepeat)
    simpa only [List.length_append,List.length_cons,List.length_nil,List.length_replicate] using f
  · change (readBytes (install before l p input) (origin+c.length) b1.length).bind VecHeader14.decodeWord = _
    rw [posRead]
    rfl
  · change 88 ≤ 2^64
    decide

end RegexRel.SourceMatch.Trust.NativeReceiverInit14
