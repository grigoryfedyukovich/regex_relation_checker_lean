module

public import RegexRel.SourceMatch.Trust.NativeRepeatReturn14
public import RegexRel.SourceMatch.Trust.VecHeader14
public import RegexRel.SourceMatch.Trust.VecPayload14

/-! Contiguous expression-owner records in the shared byte heap. This
encoding represents the modeled owner and source span as five consecutive
64-bit words. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeVecPayBytes14

open NativeRepeatReturn14 (Expr)
open MirIntervalBytes14 (Byte Heap writeBytes readBytes)
open VecHeader14 (encodeWord decodeWord word_roundtrip)

def Fits (x : Expr) : Prop :=
  x.place.address < 2^64 ∧ x.place.id < 2^64 ∧ x.place.epoch < 2^64 ∧
    x.start < 2^64 ∧ x.stop < 2^64

instance (x : Expr) : Decidable (Fits x) := by unfold Fits; infer_instance

def encode (x : Expr) : List Byte :=
  encodeWord x.place.address ++ encodeWord x.place.id ++ encodeWord x.place.epoch ++
    encodeWord x.start ++ encodeWord x.stop

theorem encode_size (x : Expr) : (encode x).length = 40 := rfl

def decode (bs : List Byte) : Option Expr := do
  let address ← decodeWord (bs.take 8)
  let id ← decodeWord ((bs.drop 8).take 8)
  let epoch ← decodeWord ((bs.drop 16).take 8)
  let start ← decodeWord ((bs.drop 24).take 8)
  let stop ← decodeWord (bs.drop 32)
  return ⟨⟨address,id,epoch⟩,start,stop⟩

theorem roundtrip {x : Expr} (valid : Fits x) : decode (encode x) = some x := by
  obtain ⟨a,i,e,s,t⟩ := valid
  change (decodeWord (encodeWord x.place.address)).bind (fun address =>
    (decodeWord (encodeWord x.place.id)).bind (fun id =>
      (decodeWord (encodeWord x.place.epoch)).bind (fun epoch =>
        (decodeWord (encodeWord x.start)).bind (fun start =>
          (decodeWord (encodeWord x.stop)).bind (fun stop =>
            some (⟨⟨address,id,epoch⟩,start,stop⟩ : Expr)))))) = some x
  rw [word_roundtrip _ a, word_roundtrip _ i, word_roundtrip _ e,
    word_roundtrip _ s, word_roundtrip _ t]
  rfl

def readOne (mem : Heap) (p : Nat) : Option Expr :=
  (readBytes mem p 40).bind decode

def writeOne (mem : Heap) (p : Nat) (x : Expr) : Heap :=
  writeBytes mem p (encode x)

theorem writeOne_outside (mem : Heap) (p : Nat) (x : Expr) (q : Nat)
    (outside : q < p ∨ p+40 ≤ q) : writeOne mem p x q = mem q :=
  MirIntervalBytes14.write_noninterference mem p q (encode x)
    (by rwa [encode_size])

theorem readOne_congr (left right : Heap) (p : Nat)
    (agree : ∀ q, p ≤ q → q < p+40 → left q = right q) :
    readOne left p = readOne right p := by
  rw [readOne,readOne,VecPayload14.read_bytes_congr left right p 40 agree]

theorem readOne_writeOne (mem : Heap) (p : Nat) {x : Expr} (good : Fits x) :
    readOne (writeOne mem p x) p = some x := by
  have read := MirIntervalBytes14.read_written mem p (encode x)
  rw [encode_size] at read
  rw [readOne,writeOne, read]
  exact roundtrip good

def readItems (mem : Heap) (p : Nat) : Nat → Option (List Expr)
  | 0 => some []
  | n+1 => do
    let item ← readOne mem p
    let rest ← readItems mem (p+40) n
    return item :: rest

def writeItems (mem : Heap) (p : Nat) : List Expr → Heap
  | [] => mem
  | x :: xs => writeItems (writeOne mem p x) (p+40) xs

theorem writeItems_outside (mem : Heap) (p : Nat) (xs : List Expr) (q : Nat)
    (outside : q < p ∨ p+40*xs.length ≤ q) : writeItems mem p xs q = mem q := by
  induction xs generalizing mem p with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at outside
    rw [writeItems,ih (writeOne mem p x) (p+40) (by omega)]
    exact writeOne_outside mem p x q (by omega)

theorem readItems_congr (left right : Heap) (p n : Nat)
    (agree : ∀ q, p ≤ q → q < p+40*n → left q = right q) :
    readItems left p n = readItems right p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [readItems,readItems,readOne_congr left right p
      (by intro q lo hi; exact agree q lo (by omega)),ih (p+40)
      (by intro q lo hi; exact agree q (by omega) (by omega))]

theorem readItems_length {mem : Heap} {p n : Nat} {xs : List Expr}
    (loaded : readItems mem p n = some xs) : xs.length = n := by
  induction n generalizing p xs with
  | zero =>
    cases Option.some.inj loaded
    rfl
  | succ n ih =>
    obtain ⟨x,_,next⟩ := Option.bind_eq_some_iff.mp loaded
    obtain ⟨rest,got,eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq
    simp [ih got]

theorem readItems_writeItems (mem : Heap) (p : Nat) (xs : List Expr)
    (good : ∀ x ∈ xs, Fits x) :
    readItems (writeItems mem p xs) p xs.length = some xs := by
  induction xs generalizing mem p with
  | nil => rfl
  | cons x xs ih =>
    have head : readOne (writeItems (writeOne mem p x) (p+40) xs) p =
        some x := by
      rw [readOne_congr _ (writeOne mem p x) p
        (by intro q _ hi; exact writeItems_outside _ _ _ q (Or.inl hi))]
      exact readOne_writeOne mem p (good x (by simp))
    simp [writeItems,readItems,head,ih (writeOne mem p x) (p+40)
      (fun y has => good y (List.mem_cons_of_mem _ has))]

theorem readItems_append {mem : Heap} {p n : Nat} {xs : List Expr} {x : Expr}
    (loaded : readItems mem p n = some xs)
    (last : readOne mem (p+40*n) = some x) :
    readItems mem p (n+1) = some (xs ++ [x]) := by
  induction n generalizing p xs with
  | zero =>
    cases Option.some.inj loaded
    have head : readOne mem p = some x := by simpa using last
    simp [readItems,head]
  | succ n ih =>
    obtain ⟨first,head,more⟩ := Option.bind_eq_some_iff.mp loaded
    obtain ⟨rest,tail,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    have address : p+40+40*n = p+40*(n+1) := by omega
    have suffix := ih tail (by rwa [address])
    rw [readItems,head]
    change (readItems mem (p+40) (n+1)).bind (fun rest => some (first :: rest)) = _
    rw [suffix]
    rfl

theorem append_in_place {mem : Heap} {p n : Nat} {xs : List Expr} {x : Expr}
    (loaded : readItems mem p n = some xs) (good : Fits x) :
    readItems (writeOne mem (p+40*n) x) p (n+1) = some (xs ++ [x]) := by
  apply readItems_append
  · rwa [readItems_congr _ mem p n
      (by intro q _ hi; exact writeOne_outside _ _ _ _ (Or.inl hi))]
  · exact readOne_writeOne _ _ good

def clear (mem : Heap) (p n : Nat) : Heap := fun q =>
  if p ≤ q ∧ q < p+40*n then none else mem q

theorem clear_inside (mem : Heap) (p n q : Nat) (lo : p ≤ q) (hi : q < p+40*n) :
    clear mem p n q = none := by simp [clear,lo,hi]

theorem clear_outside (mem : Heap) (p n q : Nat) (outside : q < p ∨ p+40*n ≤ q) :
    clear mem p n q = mem q := by
  have noHit : ¬ (p ≤ q ∧ q < p+40*n) := by omega
  simp [clear,noHit]

end RegexRel.SourceMatch.Trust.NativeVecPayBytes14
