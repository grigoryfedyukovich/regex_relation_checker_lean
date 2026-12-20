module

public import RegexRel.SourceMatch.OrientOperands
public import RegexRel.SourceMatch.Subject
public import RegexRel.SourceMatch.ResidualMap

/-! Typed primitive interfaces for the logical Match models. Allocation
requests count payload slots and separately declared control bytes. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource

open MatchRelC1NfaResource (FitsLayout requestCeiling exact_request_le_ceiling)
open RustPublicParsedMatch (sourceWord)
open RustParserStream (currentOffset)

/-- Absence of an outer result is a malformed cursor, while an inner
absence at the represented final cursor is successful end of input. -/
structure Traverses (read : ByteArray → Nat → Option (Option (Scalar × Nat))) : Prop where
  char : ∀ (s : String) (i : Nat) (ch : Scalar) (cs : List Scalar),
    (sourceWord s).drop i = ch :: cs →
    read s.toByteArray (currentOffset s i) = some (some (ch,currentOffset s (i+1)))
  endOfInput : ∀ (s : String) (i : Nat), (sourceWord s).drop i = [] →
    read s.toByteArray (currentOffset s i) = some none

theorem subject_traverses : Traverses Subject.read :=
  ⟨fun _ _ _ _ h => Subject.read_cons h, fun _ _ h => Subject.read_nil h⟩

/-- A checked conversion represents every in-range natural exactly and
reports absence for values outside the unsigned 64-bit range. -/
structure ChecksWord (convert : Nat → Option UInt64) : Prop where
  exactWord : ∀ n, n < 2^64 → (convert n).map UInt64.toNat = some n
  refuses : ∀ n, 2^64 ≤ n → convert n = none

def checkedWord (n : Nat) : Option UInt64 :=
  if n < 2^64 then some (UInt64.ofNat n) else none

theorem checked_word : ChecksWord checkedWord := by
  constructor
  · intro n fit
    simpa [checkedWord, fit] using fit
  · intro n overflow
    simpa [checkedWord] using overflow

/-- Both buffers can be live during relocation. A policy is a bound on
requested capacity and auxiliary control bytes for each allocation. -/
structure Policy where
  minimum : Nat
  controlPerSlot : Nat
  controlFixed : Nat
  deriving DecidableEq

def Policy.slots (p : Policy) (rows : Nat) := requestCeiling p.minimum rows

def Policy.one (p : Policy) (stride rows : Nat) :=
  (stride + p.controlPerSlot) * p.slots rows + p.controlFixed

structure Request (p : Policy) (rows : Nat) where
  slots : Nat
  extra : Nat
  rowCount : Nat
  covers : rowCount ≤ slots
  within : slots ≤ p.slots rows
  control : extra ≤ p.controlPerSlot * slots + p.controlFixed

def Request.bytes {p : Policy} {rows : Nat} (stride : Nat) (x : Request p rows) :=
  stride * x.slots + x.extra

theorem request_bytes {p : Policy} {rows : Nat} (stride : Nat) (x : Request p rows) :
    x.bytes stride ≤ p.one stride rows := by
  have payload := Nat.mul_le_mul_left stride x.within
  have control := Nat.mul_le_mul_left p.controlPerSlot x.within
  have extra := x.control
  simp only [Request.bytes, Policy.one, Nat.add_mul]
  omega

theorem request_signed {p : Policy} {rows stride : Nat} (x : Request p rows)
    (small : p.one stride rows < 2^63) : x.bytes stride < 2^63 :=
  (request_bytes stride x).trans_lt small

theorem request_layout {p : Policy} {rows stride : Nat} (x : Request p rows)
    (small : p.one stride rows < 2^63) : FitsLayout stride x.slots := by
  have total := request_signed x small
  unfold FitsLayout Request.bytes at *
  omega

theorem relocation_bytes {p : Policy} {rows : Nat} (stride : Nat) (old new : Request p rows) :
    old.bytes stride + new.bytes stride ≤ 2 * p.one stride rows := by
  rw [two_mul]
  exact Nat.add_le_add (request_bytes stride old) (request_bytes stride new)

/-- An executable exact-size array policy, used by the typed model.
A native table policy can instead supply a capacity and control charge. -/
def exactPolicy : Policy := ⟨0,0,0⟩

def exactRequest {rows occupied : Nat} (h : occupied ≤ rows) : Request exactPolicy rows :=
  ⟨occupied, 0, occupied, le_rfl, h.trans (exact_request_le_ceiling 0 rows), by simp [exactPolicy]⟩

theorem exact_request_bytes {rows occupied : Nat} (h : occupied ≤ rows) (stride : Nat) :
    (exactRequest h).bytes stride = stride * occupied := by simp [exactRequest, Request.bytes]

/-- Collision-safe map behavior is checked through the model's own get,
put and structural comparison. Equal tags merely select comparison work. -/
theorem collision_contract {K : Type} [DecidableEq K] (k : Residual.Key K) :
    MatchRelD1MirIntern.Laws k.operations :=
  k.laws

theorem unicode_callback_contract :
    Service.Valid binary := binary_valid

end RegexRel.SourceMatch.Resource
