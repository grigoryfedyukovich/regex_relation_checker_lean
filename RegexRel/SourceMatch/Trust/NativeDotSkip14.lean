module

public import RegexRel.SourceMatch.Trust.NativeDotDomain14
public import RegexRel.SourceMatch.Trust.NativeEarlyDot14
public import RegexRel.SourceMatch.Trust.MirDotAdmission14

/-! With the newline flag set, the native caller moves the alphabet
domain directly from local 3 to local 0. The two storage arguments for
the false arm are not accessed by this path. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeDotSkip14

open NativeDomainOwners14 (State Returned Storage)
open NativeFrame14 (Stack setCell)
open NativeLoan14 (Place)
open NativeSetCall14 (Value)
open NativeSuffix14 (Fence header)
open NativeDotDomain14 (layout mark)

def rows : List (Nat × String) :=
  [(29903, "    bb2: {"),
   (29904, "        _3 = CharSet::from_u32_intervals(move _4) -> [return: bb3, unwind unreachable];"),
   (29907, "    bb3: {"),
   (29908, "        switchInt(copy _2) -> [0: bb4, otherwise: bb8];"),
   (29930, "    bb8: {"),
   (29931, "        _0 = move _3;"),
   (29932, "        return;")]

def checked (image : List String) : Bool :=
  rows.all fun (line, row) => image[line - 1]? == some row

structure Image (raw : ByteArray) (manifest : String) where
  calls : NativeSetCall14.Input raw manifest
  controls : checked (calls.raw.capture.image.splitOn "\n") = true

def check (calls : NativeSetCall14.Input raw manifest) : Option (Image raw manifest) :=
  if h : checked (calls.raw.capture.image.splitOn "\n") = true then some ⟨calls, h⟩ else none

theorem Image.lines (image : Image raw manifest) :
    ∀ (row : Nat × String) (_member : row ∈ rows),
      (image.calls.raw.capture.image.splitOn "\n")[row.1 - 1]? = some row.2 := by
  intro row member
  exact eq_of_beq (List.all_eq_true.mp image.controls row member)

def frame (d : Place) : Stack Value :=
  setCell (setCell (NativeEarlyDot14.start d) 3 .moved) 0 (.initialized (.owned d))

theorem move_exact (d : Place) :
    NativeDomainOwners14.moveLocal (NativeEarlyDot14.start d) 3 0 = some (frame d) := rfl

theorem frame_exact (d : Place) :
    frame d 0 = .initialized (.owned d) ∧ frame d 3 = .moved ∧
      ∀ q, q ≠ 0 → q ≠ 3 → frame d q = .vacant := by
  refine ⟨rfl, rfl, ?_⟩
  intro q notZero notThree
  simp [frame, NativeEarlyDot14.start, setCell, NativeDomainOwners14.vacant, notZero, notThree]

/-- A domain allocated from the suffix has a fresh registry identity. -/
theorem not_mem {s after : State} {kept : List Place} {mode : Alphabet} {index : Nat} {d : Place}
    (valid : NativeHeapGuard14.Valid s.bytes s.owners kept)
    (receipt : NativeDotDomain14.Receipt s kept mode index after d) : d ∉ kept := by
  intro member
  obtain ⟨r, _, reg, decoded⟩ := valid.live d member
  have fresh := NativeSuffix14.fresh_owner valid d member r reg
  have id : r.owner = d.id := (NativeSet14.read_spec decoded).1.2.1
  rw [receipt.place] at id
  change r.owner = s.owners.nextId + 1 at id
  omega

structure ReturnReceipt (before : State) (kept : List Place) (mode : Alphabet) (index : Nat)
    (out : Returned) : Prop where
  domain : NativeDotDomain14.Receipt before kept mode index out.state out.result
  fresh : out.result ∉ kept
  atReturn : out.block = 8
  exactFrame : out.frame = frame out.result
  value : out.state.read out.result = some (RustCharsetAlphabet.dotIntervals mode true)

/-- The checked domain call and move give a full return on the live heap. -/
theorem succeeds {s : State} {kept : List Place} {limit index : Nat} {mode : Alphabet}
    (single dest : Storage) (valid : NativeHeapGuard14.Valid s.bytes s.owners kept)
    (fence : Fence s.bytes s.owners kept limit) (above : limit ≤ header index)
    (positive : 0 < index) (bound : mark mode index ≤ 2^64) :
    ∃ out : Returned, NativeEarlyDot14.run s (layout mode index) single dest mode true = some out ∧
      ReturnReceipt s kept mode index out := by
  obtain ⟨after, d, made, receipt⟩ := NativeDotDomain14.succeeds valid fence above positive bound
  let out : Returned := ⟨after, frame d, d, 8⟩
  have ran : NativeEarlyDot14.run s (layout mode index) single dest mode true = some out := by
    simp [NativeEarlyDot14.run, made, move_exact]
    rfl
  exact ⟨out, ran, receipt, not_mem valid receipt, rfl, rfl, receipt.value⟩

theorem typed {s : State} {kept : List Place} {mode : Alphabet} {index : Nat} {out : Returned}
    (result : ReturnReceipt s kept mode index out)
    (box : MirBox14.Layout) (owner : Nat) (address : MirBox14.Usize) :
    ∃ receipt : MirDot14.Receipt, MirDot14.run box owner address mode true = some receipt ∧
      receipt.singletonOwner = none ∧ out.state.read out.result =
        some (receipt.value.map MirNormalization14.project) := by
  obtain ⟨receipt, ran, _, noSingleton, _, value⟩ := MirDot14.run_true box owner address mode
  exact ⟨receipt, ran, noSingleton, by rw [result.value, value]⟩

/-- Link the checked local return to the admitted typed dot code, with
the concrete branch and move rows from the same capture. -/
theorem captured (image : Image raw manifest)
    {s : State} {single dest : Storage} {kept : List Place} {limit index : Nat} {mode : Alphabet}
    (valid : NativeHeapGuard14.Valid s.bytes s.owners kept)
    (fence : Fence s.bytes s.owners kept limit) (above : limit ≤ header index)
    (positive : 0 < index) (bound : mark mode index ≤ 2^64) (fuel : Nat) :
    ∃ out : Returned, NativeEarlyDot14.run s (layout mode index) single dest mode true = some out ∧
      ReturnReceipt s kept mode index out ∧
      (∃ body, MirIntervalAdmission14.select PublicPin.pin29880 Fix04.PublicPin.pinBodies = some body ∧
        PublicPin.Bound body (image.calls.raw.capture.image.splitOn "\n")) ∧
      (∀ (row : Nat × String) (_member : row ∈ rows),
        (image.calls.raw.capture.image.splitOn "\n")[row.1 - 1]? = some row.2) ∧
      out.frame 0 = .initialized (.owned out.result) ∧ out.frame 3 = .moved ∧
      CharsetAny13.run (CharsetAny13.linkedCalls image.calls.image.program)
        image.calls.image.dot.code.val mode true (9 + fuel) 0 {} = out.state.read out.result := by
  obtain ⟨out, ran, result⟩ := succeeds single dest valid fence above positive bound
  obtain ⟨body, _, _, returnCell, value, _⟩ := NativeEarlyDot14.captured image.calls ran fuel
  exact ⟨out, ran, result, body, image.lines, returnCell, by rw [result.exactFrame]; rfl, value⟩

end RegexRel.SourceMatch.Trust.NativeDotSkip14
