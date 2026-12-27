module

public import RegexRel.SourceMatch.Trust.MirIntervalBytes14

/-! The initialized prefix of a contiguous vector of intervals, interpreted
directly in the byte heap. Each interval occupies the eight bytes in the
pinned layout. Capacity and ownership are separate from the payload. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.VecPayload14

open MirIntervalBytes14 (Heap readBytes readInterval writeInterval)
open MirNormalization14 (WordInterval)

def read (mem : Heap) (p : Nat) : Nat → Option (List WordInterval)
  | 0 => some []
  | n+1 => do
    let x ← readInterval mem p
    let xs ← read mem (p+8) n
    return x :: xs

def write (mem : Heap) (p : Nat) : List WordInterval → Heap
  | [] => mem
  | x::xs => write (writeInterval mem p x) (p+8) xs

theorem write_outside (mem : Heap) (p : Nat) (xs : List WordInterval) (q : Nat)
    (outside : q < p ∨ p + 8*xs.length ≤ q) : write mem p xs q = mem q := by
  induction xs generalizing mem p with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at outside
    rw [write,ih (writeInterval mem p x) (p+8) (by omega)]
    exact MirIntervalBytes14.interval_noninterference mem p q x (by omega)

theorem read_bytes_congr (left right : Heap) (p n : Nat)
    (agree : ∀ q, p ≤ q → q < p+n → left q = right q) :
    readBytes left p n = readBytes right p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [MirIntervalBytes14.readBytes,MirIntervalBytes14.readBytes,
      agree p (by omega) (by omega),
      ih (p+1) (by intro q lo hi; exact agree q (by omega) (by omega))]

theorem read_interval_congr (left right : Heap) (p : Nat)
    (agree : ∀ q, p ≤ q → q < p+8 → left q = right q) :
    readInterval left p = readInterval right p := by
  unfold MirIntervalBytes14.readInterval
  rw [read_bytes_congr left right p 8 agree]

theorem read_congr (left right : Heap) (p n : Nat)
    (agree : ∀ q, p ≤ q → q < p + 8*n → left q = right q) :
    read left p n = read right p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [read,read,read_interval_congr left right p
      (by intro q lo hi; exact agree q lo (by omega)),
      ih (p+8) (by intro q lo hi; exact agree q (by omega) (by omega))]

theorem read_write (mem : Heap) (p : Nat) (xs : List WordInterval) :
    read (write mem p xs) p xs.length = some xs := by
  induction xs generalizing mem p with
  | nil => rfl
  | cons x xs ih =>
    have head : readInterval (write (writeInterval mem p x) (p+8) xs) p =
        some x := by
      rw [read_interval_congr _ (writeInterval mem p x) p
        (by intro q _ hi; exact write_outside _ _ _ q (Or.inl hi))]
      exact MirIntervalBytes14.read_write_interval mem p x
    simp [write, read, head, ih (writeInterval mem p x) (p+8)]

theorem read_cons_iff (mem : Heap) (p n : Nat) (x : WordInterval)
    (xs : List WordInterval) :
    read mem p (n+1) = some (x::xs) ↔
      readInterval mem p = some x ∧ read mem (p+8) n = some xs := by
  cases head : readInterval mem p <;> cases tail : read mem (p+8) n <;>
    simp [read, head, tail]

theorem read_eq_some_iff (mem : Heap) (p n : Nat) (xs : List WordInterval) :
    read mem p n = some xs ↔ xs.length = n ∧
      ∀ i x, xs[i]? = some x → readInterval mem (p+8*i) = some x := by
  induction n generalizing p xs with
  | zero => cases xs <;> simp [read]
  | succ n ih =>
    cases xs with
    | nil =>
      cases head : readInterval mem p <;> cases tail : read mem (p+8) n <;>
        simp [read, head, tail]
    | cons x xs =>
      rw [read_cons_iff, ih]
      constructor
      · rintro ⟨head, len, tail⟩
        refine ⟨by simp [len], ?_⟩
        intro i y item
        cases i with
        | zero =>
          have eq : x = y := by simpa using item
          simpa [← eq] using head
        | succ i =>
          have offset : p + 8 * (i+1) = p + 8 + 8*i := by omega
          rw [offset]
          exact tail i y (by simpa using item)
      · rintro ⟨len, items⟩
        refine ⟨?_, by simpa using len, ?_⟩
        · simpa using items 0 x (by simp)
        · intro i y item
          have offset : p + 8 * (i+1) = p + 8 + 8*i := by omega
          rw [← offset]
          exact items (i+1) y (by simpa using item)

theorem read_item (mem : Heap) (p n : Nat) (xs : List WordInterval)
    (loaded : read mem p n = some xs) (i : Nat) (x : WordInterval)
    (item : xs[i]? = some x) : readInterval mem (p+8*i) = some x :=
  ((read_eq_some_iff mem p n xs).mp loaded).2 i x item

theorem write_item (mem : Heap) (p : Nat) (xs : List WordInterval)
    (i : Nat) (x : WordInterval) (item : xs[i]? = some x) :
    readInterval (write mem p xs) (p+8*i) = some x :=
  read_item _ _ _ _ (read_write mem p xs) i x item

def vacant (mem : Heap) (p n : Nat) : Bool :=
  (List.range (8*n)).all fun i => (mem (p+i)).isNone

theorem vacant_iff (mem : Heap) (p n : Nat) :
    vacant mem p n = true ↔ ∀ i, i < 8*n → mem (p+i) = none := by
  simp [vacant, List.all_eq_true]

theorem vacant_prefix (mem : Heap) (p n k : Nat) (le : k ≤ n)
    (empty : vacant mem p n = true) : vacant mem p k = true := by
  rw [vacant_iff] at empty ⊢
  intro i lt
  exact empty i (by omega)

theorem vacant_succ (mem : Heap) (p n : Nat) :
    vacant mem p (n+1) = true ↔
      MirIntervalBytes14.vacant mem p = true ∧ vacant mem (p+8) n = true := by
  rw [vacant_iff, MirIntervalBytes14.vacant_iff, vacant_iff]
  constructor
  · intro empty
    refine ⟨fun i lt => empty i (by omega), ?_⟩
    intro i lt
    simpa [Nat.add_assoc] using empty (8+i) (by omega)
  · rintro ⟨head, tail⟩ i lt
    by_cases first : i < 8
    · exact head i first
    · have rest := tail (i-8) (by omega)
      have offset : p + 8 + (i-8) = p+i := by omega
      rwa [offset] at rest

theorem vacant_after_write (mem : Heap) (p : Nat) (xs : List WordInterval) (n : Nat) :
    vacant (write mem p xs) (p+8*xs.length) n = vacant mem (p+8*xs.length) n := by
  apply Bool.eq_iff_iff.mpr
  rw [vacant_iff, vacant_iff]
  constructor <;> intro empty i lt
  · rw [← write_outside mem p xs _ (Or.inr (by omega))]
    exact empty i lt
  · rw [write_outside mem p xs _ (Or.inr (by omega))]
    exact empty i lt

end RegexRel.SourceMatch.Trust.VecPayload14
