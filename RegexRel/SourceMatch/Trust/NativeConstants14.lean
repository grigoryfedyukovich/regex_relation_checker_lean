module

public import RegexRel.SourceMatch.Trust.NativeNormalize14
public import RegexRel.RustCharsetPrimitives

/-! The literal arrays from the pinned shorthand and alphabet bodies.
A registered scratch Vec receives the initialized array. The native
normalizer consumes that Vec and publishes its actual return. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeConstants14

open MirInterval14 (U32)
open MirIntervalBytes14 (Heap)
open MirNormalization14 (WordInterval project)
open NativeLoan14 (Place locate)
open NativeNormalize14 (Memory)
open RustCharsetPrimitives (alphabetIntervals u32Max)

inductive Kind where
  | digits | word | space | alphabet (mode : Alphabet)
  deriving DecidableEq

def literalWord (n : Nat) : U32 :=
  ⟨n % (2^32), Nat.mod_lt _ (by decide)⟩

def literalSpan (lo hi : Nat) : WordInterval := ⟨literalWord lo, literalWord hi⟩

def raw : Kind → List WordInterval
  | .digits => [literalSpan 48 57]
  | .word => [literalSpan 48 57, literalSpan 65 90, literalSpan 95 95, literalSpan 97 122]
  | .space => [literalSpan 9 13, literalSpan 32 32]
  | .alphabet .ascii => [literalSpan 0 127]
  | .alphabet .unicode => [literalSpan 0 55295, literalSpan 57344 1114111]

def expected : Kind → List Interval
  | .digits => RustCharsetPrimitives.digits
  | .word => RustCharsetPrimitives.word
  | .space => RustCharsetPrimitives.space
  | .alphabet mode => alphabetIntervals mode

theorem raw_alphabet (mode : Alphabet) :
    (raw (.alphabet mode)).map project = alphabetIntervals mode := by
  cases mode <;> decide

theorem normalization_exact (kind : Kind) :
    MatchRelA3Charset.pinnedNormalize.run ((raw kind).map project) = expected kind := by
  rw [MatchRelA3Charset.pinned_normalize_exact]
  cases kind with
  | digits => rfl
  | word => rfl
  | space => rfl
  | alphabet mode =>
    rw [raw_alphabet]
    cases mode <;>
      simp [expected, alphabetIntervals, RustCharsetNormalize.normalizeIntervals,
        RustCharsetNormalize.sortIntervals, RustCharsetNormalize.lexOrder,
        RustCharsetNormalize.pushMerged, RustCharsetNormalize.saturatingSuccessor, u32Max]

def construct : List WordInterval → Option (List WordInterval)
  | [] => some []
  | i::is => do
    let .interval lo hi ← MirInterval14.result (MirInterval14.entry i.lo i.hi) | none
    let rest ← construct is
    return ⟨lo, hi⟩ :: rest

def initialized : Kind → Option (List WordInterval)
  | .alphabet mode => some (raw (.alphabet mode))
  | kind => construct (raw kind)

theorem construct_exact (xs : List WordInterval)
    (ordered : ∀ i ∈ xs, i.lo.val ≤ i.hi.val) : construct xs = some xs := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    rw [construct, MirInterval14.return_exact, ite_eq_left (ordered i (by simp)),
      ih (fun j h => ordered j (List.mem_cons_of_mem _ h))]
    cases i
    rfl

theorem initialized_exact (kind : Kind) : initialized kind = some (raw kind) := by
  cases kind with
  | alphabet _ => rfl
  | digits | word | space =>
    apply construct_exact
    simp [raw, literalSpan, literalWord, -Fin.val_fin_le]

def run (bytes : Heap) (m : Memory) (src dst : Place) (kind : Kind) :
    Option (Heap × Memory) := do
  let r ← NativeNormalize14.registered m src
  let items ← initialized kind
  if r.capacity = items.length then
    let array ← NativeSet14.publish bytes r (NativeNormalize14.view src) items
    NativeNormalize14.run array m src dst
  else none

theorem run_exact (kind : Kind) {bytes m src dst a b sr dr}
    (source : locate m src.address src = some a) (destination : locate m dst.address dst = some b)
    (sourceRegion : a.payload = some sr) (destinationRegion : b.payload = some dr)
    (separate : NativeNormalize14.separate src dst sr dr)
    (sourceFree : a.stack = []) (destinationFree : b.stack = [])
    (capacity : sr.capacity = (raw kind).length) (room : (raw kind).length ≤ dr.capacity)
    (ready : NativeSet14.Ready bytes sr (NativeNormalize14.view src) (raw kind).length) :
    let array := NativeSet14.install bytes sr (NativeNormalize14.view src) (raw kind)
    ∃ result, MirNormalizationEntry14.body (NativeNormalize14.cell a (raw kind)) = some result ∧
      result.source.contents = none ∧ result.loop.value.map project = expected kind ∧
      run bytes m src dst kind =
        (NativeSet14.publish (NativeNormalize14.clear array src sr) dr
          (NativeNormalize14.view dst) result.loop.value).map
          (fun out => (out, NativeLoan14.store m src.address none)) := by
  dsimp only
  have published := NativeSet14.publish_exact (xs := raw kind) ready
  obtain ⟨result, computed, retired, _, projection, exactRun⟩ :=
    NativeNormalize14.attempt source destination sourceRegion destinationRegion separate
      sourceFree destinationFree (NativeSet14.read_install ready) room
  refine ⟨result, computed, retired, projection.trans (normalization_exact kind), ?_⟩
  unfold run
  simpa [NativeNormalize14.registered, source, sourceRegion, initialized_exact, capacity,
    published, Option.bind_some] using exactRun


theorem output {bytes m src dst kind out after}
    (ran : run bytes m src dst kind = some (out, after)) :
    NativeNormalize14.read out after src = none ∧
      ∃ value, NativeNormalize14.read out after dst = some value ∧ value.map project = expected kind := by
  unfold run at ran
  obtain ⟨r, registered, ran⟩ := Option.bind_eq_some_iff.mp ran
  rw [initialized_exact kind] at ran
  change (if r.capacity = (raw kind).length then
    (NativeSet14.publish bytes r (NativeNormalize14.view src) (raw kind)).bind
      (fun array => NativeNormalize14.run array m src dst) else none) = _ at ran
  split at ran
  · obtain ⟨array, published, executed⟩ := Option.bind_eq_some_iff.mp ran
    have readback : NativeNormalize14.read array m src = some (raw kind) := by
      simp [NativeNormalize14.read, registered, NativeSet14.published published]
    obtain ⟨items,value,entered,returned,projected⟩ := NativeNormalize14.output executed
    rw [readback] at entered
    cases entered
    exact ⟨NativeNormalize14.retired_read executed, value, returned,
      projected.trans (normalization_exact kind)⟩
  · contradiction

def bodies : List PublicPin.Body :=
  [PublicPin.pin29704, PublicPin.pin29716, PublicPin.pin29807, PublicPin.pin33110,
   PublicPin.pin33139, PublicPin.pin33160, PublicPin.pin33173, PublicPin.pin33195,
   PublicPin.pin29140, PublicPin.pin29484]

structure Image (rows : List String) where
  constants : ∀ b ∈ bodies, PublicPin.Bound b rows
  normalize : NativeNormalize14.Image rows

def load (rows : List String) : Option (Image rows) := do
  let normalize ← NativeNormalize14.load rows
  if checked : bodies.all (fun b => b.check rows) = true then
    return ⟨fun b member => PublicPin.Body.check_iff.mp (List.all_eq_true.mp checked b member), normalize⟩
  else none

theorem Image.execution (im : Image rows) {bytes m src dst kind out after}
    (ran : run bytes m src dst kind = some (out, after)) :
    (∀ b ∈ bodies, PublicPin.Bound b rows) ∧
      MirCursorAdmission14.BoundTemplate rows MirNormalizationAdmission14.normalizer ∧
      MirCursorAdmission14.BoundTemplate rows MirNormalizationAdmission14.key ∧
      NativeNormalize14.read out after src = none ∧
      ∃ value, NativeNormalize14.read out after dst = some value ∧ value.map project = expected kind :=
  ⟨im.constants, im.normalize.bound _ (by simp [MirNormalizationAdmission14.templates]),
    im.normalize.bound _ (by simp [MirNormalizationAdmission14.templates]), output ran⟩

end RegexRel.SourceMatch.Trust.NativeConstants14
