module

public import RegexRel.SourceMatch.Trust.NativeReceiverBytesLayout14
public import RegexRel.SourceMatch.Trust.NativeCensus14

/-! A byte frame for a live receiver and a disjoint census of vectors.
The receiver's mutable word is part of the protected prefix. The vector
lower fence accounts for complete reservations, including spare capacity. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCoexist14

open MirIntervalBytes14 (Heap readBytes)
open MirCursor14 (Cursor)
open RegexSourceLanguage (Policy)
open NativeReceiverBytesLayout14 (Layout Targets Field WordField Readable)
open NativeNormalize14 (Memory footprint registered)
open NativeLoan14 (Place Allocation)

/-- Vector execution has yet to change any byte in the protected prefix. -/
def Keeps (limit : Nat) (before after : Heap) : Prop :=
  ∀ q, q < limit → after q = before q

theorem Keeps.rfl (limit : Nat) (h : Heap) : Keeps limit h h :=
  by intro _ _; rfl

theorem Keeps.trans {limit a b c} (ab : Keeps limit a b) (bc : Keeps limit b c) :
    Keeps limit a c := fun q before => (bc q before).trans (ab q before)

theorem Keeps.read {limit h out} (keeps : Keeps limit h out) {address size}
    (inside : address + size ≤ limit) : readBytes out address size = readBytes h address size :=
  VecPayload14.read_bytes_congr _ _ _ _ (fun q _ hi => keeps q (hi.trans_le inside))

/-- All reads of the receiver, including all scalar rows, stay in the prefix. -/
structure LayoutFits (limit address : Nat) (l : Layout) (t : Targets)
    (s : Cursor Policy) : Prop where
  position : address+l.position+8 ≤ limit
  inputPointer : address+l.inputPointer+8 ≤ limit
  inputLength : address+l.inputLength+8 ≤ limit
  inputBytes : t.input+(NativeReceiverBytesLayout14.utf8 s.input).length ≤ limit
  charsPointer : address+l.charsPointer+8 ≤ limit
  charsLength : address+l.charsLength+8 ≤ limit
  offsets : ∀ i, i < s.entries.length → t.chars+l.entryStride*i+l.entryOffset+8 ≤ limit
  scalars : ∀ i, i < s.entries.length → t.chars+l.entryStride*i+l.entryChar+4 ≤ limit
  configPointer : address+l.configPointer+8 ≤ limit
  alphabet : t.config+l.alphabet+1 ≤ limit
  newline : t.config+l.newline+1 ≤ limit
  maxRepeat : t.config+l.maxRepeat+8 ≤ limit

theorem LayoutFits.set {limit address l t s}
    (fit : LayoutFits limit address l t s) (pos : Nat) :
    LayoutFits limit address l t {s with pos := pos} :=
  ⟨fit.position,fit.inputPointer,fit.inputLength,fit.inputBytes,fit.charsPointer,
    fit.charsLength,fit.offsets,fit.scalars,fit.configPointer,fit.alphabet,fit.newline,fit.maxRepeat⟩

theorem LayoutFits.bump {limit address l t s}
    (fit : LayoutFits limit address l t s) :
    LayoutFits limit address l t (MirCursorModel14.advance s) :=
  fit.set _

private theorem field_transport {limit h out pos address data} (keeps : Keeps limit h out)
    (inside : address+data.length ≤ limit) (f : Field h pos address data) :
    Field out pos address data :=
  ⟨(keeps.read inside).trans f.read,f.bounded,f.apart⟩

private theorem word_transport {limit h out pos address value} (keeps : Keeps limit h out)
    (inside : address+8 ≤ limit) (f : WordField h pos address value) :
    WordField out pos address value :=
  ⟨field_transport keeps (by simpa [VecHeader14.encodeWord] using inside) f.field,f.fits⟩

theorem readable {limit h out address l t s}
    (fit : LayoutFits limit address l t s) (keeps : Keeps limit h out)
    (r : Readable h address l t s) :
    Readable out address l t s := by
  have x := r.stable
  refine ⟨⟨x.stream,x.width,x.tags,word_transport keeps fit.inputPointer x.inputPointer,
    word_transport keeps fit.inputLength x.inputLength,field_transport keeps fit.inputBytes x.inputBytes,
    word_transport keeps fit.charsPointer x.charsPointer,word_transport keeps fit.charsLength x.charsLength,
    ?_,?_,word_transport keeps fit.configPointer x.configPointer,
    field_transport keeps fit.alphabet x.alphabet,field_transport keeps fit.newline x.newline,
    word_transport keeps fit.maxRepeat x.maxRepeat,x.wordMax⟩,?_ ,r.bound,r.index⟩
  · intro i e got
    exact word_transport keeps (fit.offsets i (List.getElem?_eq_some_iff.mp got).1) (x.offsets i e got)
  · intro i e got
    exact field_transport keeps (by
      simpa [MirIntervalBytes14.encode32] using fit.scalars i (List.getElem?_eq_some_iff.mp got).1)
      (x.scalars i e got)
  · simpa only [NativeReceiverBytesLayout14.readWord, keeps.read fit.position] using r.position

/-- The full reservation of every registered vector lies in the suffix. -/
def Lower (limit : Nat) (m : Memory) : Prop :=
  ∀ p r, registered m p = some r → limit ≤ p.address ∧ (0 < r.capacity → limit ≤ r.data)

theorem Lower.outside {limit m p r q}
    (lower : Lower limit m) (reg : registered m p = some r) (before : q < limit) :
    ¬ footprint p r q := by
  obtain ⟨head,data⟩ := lower p r reg
  by_cases nonempty : 0 < r.capacity
  · have payload := data nonempty
    unfold footprint
    omega
  · unfold footprint
    omega

theorem lower_empty (limit : Nat) : Lower limit NativeLoan14.empty := by
  simp [Lower,registered,NativeLoan14.locate,NativeLoan14.empty]

/-- Replacing bytes below the lower fence preserves every vector read and
the exact registry census. -/
theorem census_replace {limit frontier h out m places}
    (lower : Lower limit m) (enclosed : limit ≤ frontier)
    (same : ∀ q, limit ≤ q → out q = h q)
    (valid : NativeCensus14.Valid h m places frontier) :
    NativeCensus14.Valid out m places frontier ∧
      ∀ p, NativeNormalize14.read out m p = NativeNormalize14.read h m p := by
  have agree : ∀ p r, registered m p = some r → ∀ q, footprint p r q → out q = h q := by
    intro p r reg q hit
    exact same q (Nat.le_of_not_gt fun hi => lower.outside reg hi hit)
  refine ⟨⟨NativeHeapGuard14.preserve valid.heap valid.heap.registry
    (fun _ _ => rfl) (fun p _ r => agree p r),
    ⟨valid.fence.memory,fun q above => (same q (enclosed.trans above)).trans (valid.fence.bytes q above),
      valid.fence.bounds⟩,valid.exact⟩,?_⟩
  intro p
  cases loaded : NativeNormalize14.read h m p with
  | some items =>
    obtain ⟨r,reg,rd⟩ := Option.bind_eq_some_iff.mp loaded
    exact Option.bind_eq_some_iff.mpr ⟨r,reg,NativeHeapGuard14.read_frame rd (agree p r reg)⟩
  | none =>
    cases actual : NativeNormalize14.read out m p with
    | none => rfl
    | some items =>
      obtain ⟨r,reg,rd⟩ := Option.bind_eq_some_iff.mp actual
      have old : NativeNormalize14.read h m p = some items :=
        Option.bind_eq_some_iff.mpr ⟨r,reg,NativeHeapGuard14.read_frame rd
          (fun q hit => (agree p r reg q hit).symm)⟩
      simp [loaded] at old

end RegexRel.SourceMatch.Trust.NativeCoexist14
