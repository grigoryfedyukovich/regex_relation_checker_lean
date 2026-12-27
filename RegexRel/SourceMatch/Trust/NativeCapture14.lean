module

public import RegexRel.SourceMatch.Fix04.Emission
public import RegexRel.SourceMatch.Trust.MirCursorAdmission14
public import RegexRel.SourceMatch.Trust.NativeWitness14
public import RegexRel.SourceMatch.Trust.NativeIntervalCall14
public import RegexRel.SourceMatch.Trust.NativeCursorRun14

/-! Bind all three local executions to one relocated image of one raw library
capture. E1 still identifies the compiler and source. Neither a caller-supplied
list of lines nor three unrelated body admissions suffice to build this input. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCapture14
open Fix04.Emission
open MirCursorAdmission14 (BoundTemplate)

/-- One-based line numbers for the typed locals of the six selected bodies. -/
def declarations : List (Nat × String) := [
  (29143, "    let mut _0: charset::Interval;"),
  (29144, "    let mut _3: bool;"),
  (29145, "    let mut _4: !;"),
  (29487, "    let mut _0: charset::CharSet;"),
  (29488, "    let mut _3: std::vec::Vec<charset::Interval>;"),
  (29489, "    let mut _4: std::boxed::Box<std::mem::MaybeUninit<[charset::Interval; 1]>>;"),
  (29490, "    let mut _5: charset::Interval;"),
  (29491, "    let mut _6: u32;"),
  (29492, "    let mut _7: u32;"),
  (29493, "    let mut _8: *const std::mem::MaybeUninit<[charset::Interval; 1]>;"),
  (29494, "    let mut _9: *const ();"),
  (29495, "    let mut _10: usize;"),
  (29496, "    let mut _11: usize;"),
  (29497, "    let mut _12: usize;"),
  (29498, "    let mut _13: bool;"),
  (29499, "    let mut _14: *const ();"),
  (29500, "    let mut _15: usize;"),
  (29501, "    let mut _16: bool;"),
  (29502, "    let mut _17: bool;"),
  (29503, "    let mut _18: bool;"),
  (29504, "    let mut _19: bool;"),
  (53959, "    let mut _0: std::option::Option<(usize, char)>;"),
  (53960, "    let mut _2: std::option::Option<&(usize, char)>;"),
  (53961, "    let _3: &[(usize, char)];"),
  (53962, "    let mut _4: &std::vec::Vec<(usize, char)>;"),
  (53963, "    let mut _5: usize;"),
  (54022, "    let mut _0: std::option::Option<(usize, char)>;"),
  (54023, "    let mut _2: &parser::Parser<'_>;"),
  (54024, "    let mut _3: bool;"),
  (54025, "    let mut _4: &std::option::Option<(usize, char)>;"),
  (54026, "    let mut _5: (usize, bool);"),
  (64524, "    let mut _0: report::Witness;"),
  (64525, "    let _3: usize;"),
  (64526, "    let mut _4: std::str::Chars<'_>;"),
  (64527, "    let _5: &str;"),
  (64528, "    let mut _6: &std::string::String;"),
  (64529, "    let mut _7: std::string::String;"),
  (15367, "    let mut _0: report::Witness;")]

def checkDeclarations (rows : List String) : Bool :=
  declarations.all fun (line,expected) => rows[line-1]? == some expected

structure Input (bytes : ByteArray) (manifest : String) where
  capture : Certificate .library bytes manifest
  localsChecked : checkDeclarations (capture.image.splitOn "\n") = true
  interval : MirIntervalAdmission14.Image (capture.image.splitOn "\n")
  cursor : MirCursorAdmission14.Image (capture.image.splitOn "\n")
  witness : MirWitnessReturn14.Image (capture.image.splitOn "\n")

def loadAll (bytes : ByteArray) (manifest : String) : Option (Input bytes manifest) := do
  let capture ← Fix04.Emission.load .library bytes manifest
  let rows := capture.image.splitOn "\n"
  let interval ← MirIntervalAdmission14.load rows
  let cursor ← MirCursorAdmission14.load rows
  let witness ← MirWitnessReturn14.load rows
  if checked : checkDeclarations rows = true then
    return ⟨capture,checked,interval,cursor,witness⟩
  else none

theorem wrong_bytes {bytes : ByteArray} (manifest : String)
    (mismatch : bytes.size ≠ (identity .library).1 ∨
      PublicPin.Digest.sha256 bytes ≠ (identity .library).2) :
    loadAll bytes manifest = none := by
  simp [loadAll,reject_changed mismatch]

theorem common_image (input : Input bytes manifest) :
    let rows := input.capture.image.splitOn "\n"
    bytes.size = (identity .library).1 ∧
    PublicPin.Digest.sha256 bytes = (identity .library).2 ∧
    Function.Injective input.capture.spans.lookup ∧
    PublicPin.Bound input.interval.ctor rows ∧ PublicPin.Bound input.interval.parent rows ∧
    BoundTemplate rows MirCursorAdmission14.peek ∧ BoundTemplate rows MirCursorAdmission14.bump ∧
    BoundTemplate rows MirWitnessReturn14.witnessTemplate ∧
    BoundTemplate rows MirWitnessReturn14.closureTemplate ∧
    rows[64024]? = some MirWitnessReturn14.constantLine := by
  exact ⟨input.capture.size,input.capture.digest,input.capture.bound.1,
    input.interval.ctorBound,input.interval.parentBound,
    input.cursor.bound _ (by simp [MirCursorAdmission14.templates]),
    input.cursor.bound _ (by simp [MirCursorAdmission14.templates]),
    input.witness.bound _ (by simp [MirWitnessReturn14.templates]),
    input.witness.bound _ (by simp [MirWitnessReturn14.templates]),
    input.witness.constantChecked⟩

theorem local_types (input : Input bytes manifest) (line : Nat) (expected : String)
    (member : (line,expected) ∈ declarations) :
    (input.capture.image.splitOn "\n")[line-1]? = some expected := by
  exact eq_of_beq (List.all_eq_true.mp input.localsChecked _ member)

open NativeWitness14
open MirIntervalBytes14 (Heap Byte readBytes)

/-- Derive both decoded strings, the resulting storage and the projected return
from the raw initialized ranges. No decoded string or witness is an input. -/
theorem witness_from_bytes (input : Input bytes manifest)
    {h : Heap} {word source target : Region} {p rel : Pointer} {wb rb : List Byte}
    (next : Nat) (wordOK : admitted word p) (sourceOK : admitted source rel)
    (wordBytes : readBytes h word.address word.length = some wb)
    (sourceBytes : readBytes h source.address source.length = some rb)
    (wordValid : (byteArray wb).IsValidUTF8) (sourceValid : (byteArray rb).IsValidUTF8)
    (ready : copyOK h word source target) :
    BoundTemplate (input.capture.image.splitOn "\n") MirWitnessReturn14.witnessTemplate ∧
    (body h word source target (entry p rel)).bind (projectReturn next) =
      logicalBody h word source p rel next ∧
    ∃ (s r : String) (g : Heap) (w : Witness),
      s.toByteArray = byteArray wb ∧ r.toByteArray = byteArray rb ∧
      w.word = transfer word ∧ w.relation = filled source target ∧
      w.count.val = s.toList.length ∧
      body h word source target (entry p rel) = some (g,retire word,witnessFrame p rel w) ∧
      NativeWitness14.load g w.word (pointer w.word) = some s ∧
      NativeWitness14.load g w.relation (pointer w.relation) = some r ∧
      NativeWitness14.load g source rel = some r ∧
      NativeWitness14.load g w.word (pointer word) = none ∧
      (∀ q, q < target.address ∨ target.address + source.length ≤ q → g q = h q) := by
  obtain ⟨s,readS,bytesS,_,width⟩ := load_utf8 wordOK wordBytes wordValid
  obtain ⟨r,readR,bytesR,_,_⟩ := load_utf8 sourceOK sourceBytes sourceValid
  obtain ⟨bound,logical⟩ := body_execution input.witness next readS readR ready
  obtain ⟨g,ran,outWord,outRel,original,frame⟩ := body_exact readS readR ready
  exact ⟨bound,logical,s,r,g,⟨transfer word,filled source target,⟨s.toList.length,width⟩⟩,
    bytesS,bytesR,rfl,rfl,rfl,ran,outWord,outRel,original,transfer_old_pointer_refused g word,frame⟩

end RegexRel.SourceMatch.Trust.NativeCapture14
