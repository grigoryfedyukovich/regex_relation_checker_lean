module

public import RegexRel.MatchRelA1MirRefine

@[expose] public section

/-!
# Read-only storage at the two borrows in CharSet::contains

The target uses 64-bit pointers and indices. The layout contract gives an
eight-byte stride and two aligned four-byte words in either order. Memory
returns initialized native words by byte address. Both shared borrows use
the same immutable snapshot. Its liveness and the validity of the original
receiver for the duration of the call are external memory obligations.

The vector header is exposed through its logical projections. No offsets
within a Rust Vec header, input-to-output rule for lookup, or successful
result of a particular indexed read are required from the caller.
-/

namespace RegexRel.SourceMatch.Storage

open RustAstAdapter RustIntervals MatchRelA1Image MatchRelA1Execute
open MatchRelA1MirCaptured MatchRelA1MirRefine

abbrev Memory := UInt64 → Option UInt32

structure Slice where
  base : UInt64
  len : UInt64
  swapped : Bool
  memory : Memory

structure Vec extends Slice where
  capacity : UInt64

/-- The slice borrow at bb0 discards the capacity, retaining the same allocation. -/
def Vec.deref (v : Vec) : Slice := v.toSlice

def offset (swapped : Bool) (field : Field) : Nat :=
  match swapped, field with
  | false, .start | true, .finish => 0
  | false, .finish | true, .start => 4

/-- Mathematical byte position, before the machine address conversion. -/
def Slice.place (s : Slice) (i : Nat) (f : Field) : Nat :=
  s.base.toNat + 8 * i + offset s.swapped f

/-- Arithmetic in the target pointer width. -/
def Slice.addr (s : Slice) (i : UInt64) (f : Field) : UInt64 :=
  s.base + 8 * i + (offset s.swapped f).toUInt64

def Slice.load (s : Slice) (i : UInt64) (f : Field) : Option UInt32 :=
  if i < s.len then s.memory (s.addr i f) else none

/-- bb5 borrows the original vector again and indexes it. -/
def Vec.index (v : Vec) (i : UInt64) : Option UInt64 :=
  if i < v.len then some (v.base + 8 * i) else none

def Vec.read (v : Vec) (i : UInt64) (f : Field) : Option UInt32 :=
  (v.index i).bind fun ref => v.memory (ref + (offset v.swapped f).toUInt64)

/-- An allocation invariant on the complete initialized prefix, independent
of the query. In particular, capacity beyond the prefix may be uninitialized. -/
structure Represents (v : Vec) (xs : CheckedSet) : Prop where
  nonnull : 0 < v.base.toNat
  aligned : v.base.toNat % 4 = 0
  length : v.len.toNat = xs.val.length
  fits : v.len ≤ v.capacity
  signed : 8 * v.capacity.toNat < 2^63
  span : v.base.toNat + 8 * v.capacity.toNat < 2^64
  initialized : ∀ (i : Nat) (e : Interval), xs.val[i]? = some e → ∀ f : Field,
    ∃ w : UInt32, v.memory (v.deref.place i f).toUInt64 = some w ∧ w.toNat = Field.read f e

variable {v : Vec} {xs : CheckedSet}

theorem offset_cases (swapped : Bool) (f : Field) :
    offset swapped f = 0 ∨ offset swapped f = 4 := by
  cases swapped <;> cases f <;> decide

theorem same_borrow (v : Vec) (i : UInt64) (f : Field) :
    v.read i f = v.deref.load i f := by
  unfold Vec.read Vec.index Slice.load Vec.deref
  split <;> rfl

theorem Represents.room (h : Represents v xs) : xs.val.length < 2^64 := by
  rw [← h.length]
  exact v.len.toNat_lt

theorem Represents.byte_bound (h : Represents v xs) :
    8 * xs.val.length < 2^63 ∧ v.base.toNat + 8 * xs.val.length < 2^64 := by
  have fits := UInt64.le_iff_toNat_le.mp h.fits
  have length := h.length
  have signed := h.signed
  have span := h.span
  omega

theorem Represents.width (h : Represents v xs) {e : Interval} (he : e ∈ xs.val) :
    e.lo ≤ e.hi ∧ e.hi < 2^32 := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨w, _, hw⟩ := h.initialized i e hi .finish
  change w.toNat = e.hi at hw
  exact ⟨xs.property.1 e he, hw ▸ w.toNat_lt⟩

/-- No wrap during the stride multiplication, base addition, or field addition. -/
theorem address_exact (h : Represents v xs) (i : UInt64) (hi : i < v.len) (f : Field) :
    (v.deref.addr i f).toNat = v.deref.place i.toNat f := by
  have inside := UInt64.lt_iff_toNat_lt.mp hi
  have fits := UInt64.le_iff_toNat_le.mp h.fits
  have span := h.span
  have ho := offset_cases v.swapped f
  have mul : (8 : UInt64).toNat * i.toNat < 2^64 := by
    change 8 * i.toNat < 2^64
    omega
  have ptr : v.base.toNat + 8 * i.toNat < 2^64 := by omega
  have off : (offset v.swapped f).toUInt64.toNat = offset v.swapped f :=
    Nat.mod_eq_of_lt (by omega)
  unfold Slice.addr Slice.place Vec.deref
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, Nat.mod_eq_of_lt mul, off]
  change ((v.base.toNat + 8 * i.toNat) % 2^64 + offset v.swapped f) % 2^64 = _
  rw [Nat.mod_eq_of_lt ptr, Nat.mod_eq_of_lt (by omega)]

/-- The complete four-byte word lies in the initialized region. -/
theorem address_live (h : Represents v xs) (i : UInt64) (hi : i < v.len) (f : Field) :
    let a := (v.deref.addr i f).toNat
    v.base.toNat ≤ a ∧ a % 4 = 0 ∧ a + 4 ≤ v.base.toNat + 8 * v.len.toNat ∧
      a + 4 - v.base.toNat < 2^63 := by
  have inside := UInt64.lt_iff_toNat_lt.mp hi
  have fits := UInt64.le_iff_toNat_le.mp h.fits
  have signed := h.signed
  have align := h.aligned
  have ho := offset_cases v.swapped f
  rw [address_exact h i hi f]
  simp only [Slice.place, Vec.deref]
  omega

/-- A start read and an end read never overlap, even when they refer to
different intervals. The only possible alias is the identical place. -/
theorem addresses_disjoint (h : Represents v xs) (i j : UInt64)
    (hi : i < v.len) (hj : j < v.len) (f g : Field)
    (distinct : i ≠ j ∨ f ≠ g) :
    let a := (v.deref.addr i f).toNat
    let b := (v.deref.addr j g).toNat
    a + 4 ≤ b ∨ b + 4 ≤ a := by
  rw [address_exact h i hi f, address_exact h j hj g]
  have different : i.toNat ≠ j.toNat ∨ f ≠ g :=
    distinct.imp_left fun hn he => hn (UInt64.toNat_inj.mp he)
  cases f <;> cases g <;> cases hs : v.swapped <;>
    simp [Slice.place, Vec.deref, hs, offset] at different ⊢ <;> omega

/-- A single call to the shared slice or vector accessor returns the same
word projected from the mathematical interval. -/
theorem load_field (h : Represents v xs) (i : UInt64) {e : Interval}
    (found : xs.val[i.toNat]? = some e) (f : Field) :
    ∃ w : UInt32, v.deref.load i f = some w ∧ v.read i f = some w ∧ w.toNat = Field.read f e := by
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp found
  have valid : i < v.len := UInt64.lt_iff_toNat_lt.mpr (h.length.symm ▸ hi)
  obtain ⟨w, loaded, exactWord⟩ := h.initialized i.toNat e found f
  have addr : (v.deref.place i.toNat f).toUInt64 = v.deref.addr i f := by
    rw [← address_exact h i valid f]
    exact UInt64.ofNat_toNat
  rw [addr] at loaded
  rw [same_borrow]
  have same : v.deref.load i f = some w := by
    unfold Slice.load
    rw [ite_eq_left (show i < v.deref.len from valid)]
    exact loaded
  exact ⟨w, same, same, exactWord⟩

theorem beyond_len (v : Vec) (i : UInt64) (hi : v.len ≤ i) (f : Field) :
    v.index i = none ∧ v.deref.load i f = none ∧ v.read i f = none := by
  have invalid : ¬ i < v.len := fun bad => Nat.not_lt_of_le (UInt64.le_iff_toNat_le.mp hi)
    (UInt64.lt_iff_toNat_lt.mp bad)
  rw [same_borrow]
  simp only [Vec.index, Slice.load, Vec.deref, invalid, ↓reduceIte, and_self]

/-- The captured closure on its live immutable argument, with failure for
an invalid or uninitialized address. -/
def Slice.probe (s : Slice) (i : UInt64) (value : UInt32) : Option Bool :=
  (s.load i .start).map fun lo => decide (lo ≤ value)

theorem probe_exact (h : Represents v xs) (ch : Scalar) (i : UInt64) (hi : i < v.len) :
    v.deref.probe i ch.val.toUInt32 = some (decide (i.toNat < captured.cut xs.val ch)) := by
  have index : i.toNat < xs.val.length := by
    rw [← h.length]
    exact UInt64.lt_iff_toNat_lt.mp hi
  obtain ⟨w, loaded, _, hw⟩ := load_field h i (List.getElem?_eq_getElem index) .start
  have partition := captured_predicate_partitioned xs ch i.toNat index
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem index] at partition
  unfold Slice.probe
  rw [loaded, Option.map_some, ← partition]
  congr 1
  apply decide_eq_decide.mpr
  rw [UInt32.le_iff_toNat_le, MatchRelA2Lookup.scalar_cast_exact ch, hw]
  rfl

/-- bb3 computes the pair before asserting that the overflow flag is false. -/
def subOne (k : UInt64) : UInt64 × Bool := (k - 1, decide (k < 1))

def finish (v : Vec) (k : UInt64) (value : UInt32) : Option Bool :=
  if k > 0 then
    let pair := subOne k
    if pair.2 then none
    else (v.read pair.1 .finish).map fun last => decide (last ≥ value)
  else some false

theorem zero_path (v : Vec) (value : UInt32) :
    finish v 0 value = some false ∧ (subOne 0).2 = true := by
  exact ⟨rfl, rfl⟩

theorem subtraction_ok {k : UInt64} (positive : 0 < k) :
    (subOne k).2 = false ∧ (subOne k).1.toNat = k.toNat - 1 := by
  have hp : 0 < k.toNat := UInt64.lt_iff_toNat_lt.mp positive
  have safe : 1 ≤ k := UInt64.le_iff_toNat_le.mpr hp
  have no : ¬ k < 1 := fun bad => Nat.not_lt_of_le hp (UInt64.lt_iff_toNat_lt.mp bad)
  exact ⟨decide_eq_false no, UInt64.toNat_sub_of_le k 1 safe⟩

/-- Exact machine postconditions for the bb3, bb5, bb6 path. -/
structure Positive (v : Vec) (xs : CheckedSet) (k : UInt64) : Prop where
  checked : (subOne k).2 = false
  predecessor : (subOne k).1.toNat = k.toNat - 1
  inBounds : (subOne k).1 < v.len
  index : v.index (subOne k).1 = some (v.base + 8 * (subOne k).1)
  read : ∃ (e : Interval) (last : UInt32), xs.val[k.toNat - 1]? = some e ∧
    v.read (subOne k).1 .finish = some last ∧ last.toNat = e.hi

theorem positive_path (h : Represents v xs) {k : UInt64} (hp : 0 < k) (hk : k ≤ v.len) :
    Positive v xs k := by
  obtain ⟨ok, pred⟩ := subtraction_ok hp
  have hk' := UInt64.le_iff_toNat_le.mp hk
  have hp' : 0 < k.toNat := UInt64.lt_iff_toNat_lt.mp hp
  have valid : (subOne k).1 < v.len := UInt64.lt_iff_toNat_lt.mpr (by omega)
  have valid' : (subOne k).1.toNat < xs.val.length := by rw [← h.length]; omega
  obtain ⟨last, _, loaded, exactWord⟩ := load_field h _ (List.getElem?_eq_getElem valid') .finish
  refine ⟨ok, pred, valid, ?_, xs.val[(subOne k).1.toNat], last, ?_, loaded, exactWord⟩
  · simp [Vec.index, valid]
  · rw [← pred, List.getElem?_eq_getElem valid']

theorem finish_by_index (h : Represents v xs) (ch : Scalar) {k : UInt64} (hk : k ≤ v.len) :
    finish v k ch.val.toUInt32 = some (containsByIndex xs.val ch.val k.toNat) := by
  by_cases hp : 0 < k
  · have hp' : 0 < k.toNat := UInt64.lt_iff_toNat_lt.mp hp
    have branch := positive_path h hp hk
    obtain ⟨e, last, found, loaded, exactWord⟩ := branch.read
    simp only [finish, gt_iff_lt, hp, ↓reduceIte, branch.checked, Bool.false_eq_true, loaded,
      Option.map_some, containsByIndex, Nat.ne_of_gt hp', found]
    congr 1
    apply decide_eq_decide.mpr
    rw [ge_iff_le, UInt32.le_iff_toNat_le, MatchRelA2Lookup.scalar_cast_exact ch, exactWord]
  · have zero : k = 0 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.lt_iff_toNat_lt] at hp
      exact Nat.eq_zero_of_not_pos hp
    subst k
    rfl

/-- Every public call-site obligation about word sizes and live field reads.
The partition result uses the mathematical cut. Choosing the right cut is
a separate obligation of the partition implementation. -/
structure Safe (v : Vec) (xs : CheckedSet) (ch : Scalar) : Prop where
  room : xs.val.length < 2^64
  bytes : 8 * xs.val.length < 2^63 ∧ v.base.toNat + 8 * xs.val.length < 2^64
  wellFormed : ∀ e ∈ xs.val, e.lo ≤ e.hi ∧ e.hi < 2^32
  separated : Separated xs.val
  cast : ch.val.toUInt32.toNat = ch.val
  cut : (captured.cut xs.val ch).toUInt64.toNat = captured.cut xs.val ch
  bound : (captured.cut xs.val ch).toUInt64 ≤ v.len
  access : ∀ (i : UInt64), i < v.len → ∀ f : Field,
    let a := (v.deref.addr i f).toNat
    v.base.toNat ≤ a ∧ a % 4 = 0 ∧ a + 4 ≤ v.base.toNat + 8 * v.len.toNat ∧
      a + 4 - v.base.toNat < 2^63
  probe : ∀ (i : UInt64), i < v.len →
    v.deref.probe i ch.val.toUInt32 = some (decide (i.toNat < captured.cut xs.val ch))
  branch : let k := (captured.cut xs.val ch).toUInt64
           (k = 0 ∧ finish v k ch.val.toUInt32 = some false) ∨ (0 < k ∧ Positive v xs k)
  finish_eq : finish v (captured.cut xs.val ch).toUInt64 ch.val.toUInt32 = some (test xs.val ch)

theorem lookup_safe (h : Represents v xs) (ch : Scalar) : Safe v xs ch := by
  obtain ⟨cast, cut, _⟩ := captured_word_projection xs.val ch h.room
  have bound : (captured.cut xs.val ch).toUInt64 ≤ v.len := by
    rw [UInt64.le_iff_toNat_le, cut, h.length]
    exact partitionPoint_le xs.val ch.val
  refine ⟨h.room, h.byte_bound, fun _ he => h.width he, xs.property.2, cast, cut, bound,
    address_live h, probe_exact h ch, ?_, ?_⟩
  · let k := (captured.cut xs.val ch).toUInt64
    by_cases hp : 0 < k
    · exact .inr ⟨hp, positive_path h hp bound⟩
    · have zero : k = 0 := by
        rw [UInt64.lt_iff_toNat_lt] at hp
        exact UInt64.toNat_inj.mp (Nat.eq_zero_of_not_pos hp)
      exact .inl ⟨zero, by change finish v k _ = _; rw [zero]; rfl⟩
  · rw [finish_by_index h ch bound, cut]
    exact congrArg some (containsByIndex_eq xs.val ch.val)

theorem probe_nat (h : Represents v xs) (ch : Scalar) (i : UInt64)
    (hi : i.toNat < xs.val.length) :
    v.deref.probe i ch.val.toUInt32 = some (decide (i.toNat < captured.cut xs.val ch)) :=
  probe_exact h ch i (UInt64.lt_iff_toNat_lt.mpr (h.length.symm ▸ hi))

/-- Spare capacity is never probed, even when it contains data. Reading the
one-past-end slot fails before dereferencing the pointer. -/
theorem end_rejected (v : Vec) (value : UInt32) :
    v.deref.probe v.len value = none ∧ v.index v.len = none := by
  obtain ⟨hi, hl, _⟩ := beyond_len v v.len (UInt64.le_iff_toNat_le.mpr (Nat.le_refl _)) .start
  exact ⟨by rw [Slice.probe, hl]; rfl, hi⟩

/-- The empty vector may have an aligned non-null dangling base. -/
def emptyVec : Vec := ⟨⟨4, 0, false, fun _ => none⟩, 0⟩

theorem empty_represents : Represents emptyVec emptySet := by
  refine ⟨by decide, by decide, rfl, by decide, by decide, by decide, ?_⟩
  intro i e found
  simp [emptySet] at found

def singleSet (lo hi : UInt32) (ordered : lo ≤ hi) : CheckedSet :=
  ⟨[⟨lo.toNat, hi.toNat⟩], by
    simp [WellFormed, Separated, UInt32.le_iff_toNat_le.mp ordered]⟩

/-- A nonempty allocation with one initialized element and one spare slot. -/
def singleVec (lo hi : UInt32) (swapped : Bool) : Vec :=
  ⟨⟨16, 1, swapped, fun p =>
    if p = 16 then some (if swapped then hi else lo)
    else if p = 20 then some (if swapped then lo else hi)
    else none⟩, 2⟩

theorem single_represents (lo hi : UInt32) (ordered : lo ≤ hi) (swapped : Bool) :
    Represents (singleVec lo hi swapped) (singleSet lo hi ordered) := by
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · exact (by decide : 0 < (16 : UInt64).toNat)
  · exact (by decide : (16 : UInt64).toNat % 4 = 0)
  · exact (by decide : (1 : UInt64) ≤ 2)
  · exact (by decide : 8 * (2 : UInt64).toNat < 2^63)
  · exact (by decide : (16 : UInt64).toNat + 8 * (2 : UInt64).toNat < 2^64)
  · intro i e found f
    cases i with
    | succ i => simp [singleSet] at found
    | zero =>
      have eq : (⟨lo.toNat, hi.toNat⟩ : Interval) = e := Option.some.inj found
      subst e
      cases f with
      | start => cases swapped <;> exact ⟨lo, rfl, rfl⟩
      | finish => cases swapped <;> exact ⟨hi, rfl, rfl⟩

theorem singleton_safe (lo hi : UInt32) (ordered : lo ≤ hi) (swapped : Bool) (ch : Scalar) :
    Safe (singleVec lo hi swapped) (singleSet lo hi ordered) ch :=
  lookup_safe (single_represents lo hi ordered swapped) ch

/-- A stale field layout can change the result of a closure read even when
the base, capacity, and vector length are all correct. -/
theorem swapped_layout_rejected :
    ¬ Represents {singleVec 65 90 false with swapped := true} (singleSet 65 90 (by decide)) := by
  intro h
  have probed := probe_nat h ⟨65, by decide⟩ 0 (by decide)
  exact (by decide : (some false : Option Bool) ≠ some true) probed

theorem machine_boundary_controls :
    finish emptyVec 0 65 = some false ∧
    finish (singleVec 65 90 false) 1 90 = some true ∧
    finish (singleVec 65 90 true) 1 91 = some false ∧
    finish (singleVec 65 90 false) 2 90 = none ∧
    (subOne 0).2 = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A synthetic allocation for the representation theorem. Addresses follow
the same target layout as the read operations. This is an existence witness
for the memory model and makes no assertion of allocator success. -/
def packedMemory (xs : CheckedSet) (swapped : Bool) (p : UInt64) : Option UInt32 :=
  if p.toNat < 4 then none
  else
    let delta := p.toNat - 4
    (xs.val[delta / 8]?).bind fun e =>
      if delta % 8 = offset swapped .start then some e.lo.toUInt32
      else if delta % 8 = offset swapped .finish then some e.hi.toUInt32
      else none

def packedVec (xs : CheckedSet) (swapped : Bool) : Vec :=
  ⟨⟨4, xs.val.length.toUInt64, swapped, packedMemory xs swapped⟩, xs.val.length.toUInt64⟩

theorem packed_cell (swapped : Bool) (size : 8 * xs.val.length < 2^63)
    (i : Nat) (e : Interval) (found : xs.val[i]? = some e) (f : Field) :
    let v := packedVec xs swapped
    v.memory (v.deref.place i f).toUInt64 = some (Field.read f e).toUInt32 := by
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp found
  have ho := offset_cases swapped f
  have addr : (4 + 8 * i + offset swapped f : Nat).toUInt64.toNat =
      4 + 8 * i + offset swapped f := Nat.mod_eq_of_lt (by omega)
  have slot : (4 + 8 * i + offset swapped f - 4) / 8 = i := by omega
  have field : (4 + 8 * i + offset swapped f - 4) % 8 = offset swapped f := by omega
  have inRange : ¬ 4 + 8 * i + offset swapped f < 4 := by omega
  change packedMemory xs swapped (4 + 8 * i + offset swapped f : Nat).toUInt64 = _
  simp only [packedMemory, addr, inRange, ↓reduceIte, slot, field, found, Option.bind_some]
  cases f <;> cases swapped <;> rfl

theorem packed_represents (swapped : Bool) (size : 8 * xs.val.length < 2^63)
    (width : ∀ e ∈ xs.val, e.hi < 2^32) : Represents (packedVec xs swapped) xs := by
  have len : xs.val.length.toUInt64.toNat = xs.val.length := Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_, len, ?_, ?_, ?_, ?_⟩
  · exact (by decide : 0 < (4 : UInt64).toNat)
  · exact (by decide : (4 : UInt64).toNat % 4 = 0)
  · exact UInt64.le_iff_toNat_le.mpr (Nat.le_refl _)
  · change 8 * xs.val.length.toUInt64.toNat < 2^63
    rw [len]
    exact size
  · change 4 + 8 * xs.val.length.toUInt64.toNat < 2^64
    omega
  · intro i e found f
    have mem := List.mem_of_getElem? found
    have bounds := MatchRelA2Lookup.endpoint_casts_exact (xs.property.1 e mem) (width e mem)
    refine ⟨(Field.read f e).toUInt32, packed_cell swapped size i e found f, ?_⟩
    cases f with
    | start => exact bounds.1
    | finish => exact bounds.2

/-- Exactly the checked sets with representable endpoints and vector payloads
have an immutable snapshot in either chosen field order. -/
theorem representable_iff (xs : CheckedSet) (swapped : Bool) :
    (∃ v : Vec, v.swapped = swapped ∧ Represents v xs) ↔
      8 * xs.val.length < 2^63 ∧ ∀ e ∈ xs.val, e.hi < 2^32 := by
  constructor
  · rintro ⟨v, _, h⟩
    exact ⟨h.byte_bound.1, fun _ he => (h.width he).2⟩
  · rintro ⟨size, width⟩
    exact ⟨packedVec xs swapped, rfl, packed_represents swapped size width⟩

end RegexRel.SourceMatch.Storage
