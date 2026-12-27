module

public import RegexRel.SourceMatch.Trust.MirNormalization14

/-! Logical one-element allocation contract for Box<[Interval;1]>.
The printed pointer guards are evaluated on the supplied address and
layout constants; a successful initialization writes the actual interval
through a pointer identifying the same live owner and epoch. Conversion
to Vec consumes the initialized box and transfers its payload. This is
not a proof of Rust allocation, pointer validity, layout, or physical
memory (E1/E4). -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirBox14

open MirNormalization14 (WordInterval Vector)

abbrev Usize := Fin (2^64)

structure Layout where
  alignment : Nat
  size : Nat

structure Box where
  owner : Nat
  epoch : Nat
  address : Usize
  live : Bool
  payload : Option WordInterval

structure Pointer where
  owner : Nat
  epoch : Nat
  address : Usize

def fresh (owner : Nat) (address : Usize) : Box :=
  ⟨owner,0,address,true,none⟩

def pointer (b : Box) : Pointer := ⟨b.owner,b.epoch,b.address⟩

def livePointer (b : Box) (p : Pointer) : Bool :=
  b.live && decide (b.owner = p.owner ∧ b.epoch = p.epoch ∧ b.address = p.address)

/-- The exact printed operations are subtract-one, BitAnd, Eq(0). A
    positive alignment is part of the compiler/layout contract. -/
def aligned (layout : Layout) (p : Pointer) : Bool :=
  decide (0 < layout.alignment) && ((p.address.val &&& (layout.alignment-1)) == 0)

/-- The printed null check computes !(address == 0 && SIZE != 0). -/
def nonnull (layout : Layout) (p : Pointer) : Bool :=
  !((p.address.val == 0) && (layout.size != 0))

def admissible (layout : Layout) (p : Pointer) : Bool := aligned layout p && nonnull layout p

def exposePointer (b : Box) : Option Pointer :=
  if b.live then some (pointer b) else none

def filled (b : Box) (item : WordInterval) : Box := {b with payload := some item}

def storeItem (layout : Layout) (b : Box) (p : Pointer) (item : WordInterval) : Option Box :=
  if livePointer b p && admissible layout p && b.payload.isNone then
    some (filled b item)
  else none

def dead (b : Box) : Box := {b with epoch := b.epoch+1,live := false,payload := none}

/-- box_assume_init_into_vec has the specified ordinary-return value
    effect only after the box contains an initialized interval. The vector
    receives the actual item, and the box's previous pointer is stale. -/
def intoVec (b : Box) : Option (Box × Vector) := do
  if !b.live then none else
    let item ← b.payload
    return (dead b,MirBorrow14.fresh (b.owner+1) [item])

theorem fresh_pointer (owner : Nat) (address : Usize) :
    exposePointer (fresh owner address) = some (pointer (fresh owner address)) := rfl

theorem own_pointer (b : Box) : livePointer b (pointer b) = b.live := by
  simp [livePointer,pointer]

theorem initialized_exact (layout : Layout) (owner : Nat) (address : Usize) (item : WordInterval)
    (admitted : admissible layout (pointer (fresh owner address)) = true) :
    storeItem layout (fresh owner address) (pointer (fresh owner address)) item =
      some (filled (fresh owner address) item) := by
  simp only [fresh] at admitted
  simp [storeItem,admitted,own_pointer,fresh]

theorem guards_required (layout : Layout) (b : Box) (p : Pointer) (item : WordInterval)
    (failed : admissible layout p = false) : storeItem layout b p item = none := by
  simp [storeItem,failed]

theorem wrong_pointer_refused (layout : Layout) (b : Box) (p : Pointer) (item : WordInterval)
    (wrong : livePointer b p = false) : storeItem layout b p item = none := by
  simp [storeItem,wrong]

theorem no_second_initialization (layout : Layout) (b : Box) (p : Pointer) (a item : WordInterval) :
    storeItem layout (filled b a) p item = none := by simp [storeItem,filled]

theorem uninitialized_refused (b : Box) (empty : b.payload = none) :
    intoVec b = none := by
  cases h : b.live <;> simp [intoVec,h,empty]

theorem vector_exact (b : Box) (item : WordInterval) (live : b.live = true) :
    intoVec (filled b item) = some (dead b,MirBorrow14.fresh (b.owner+1) [item]) := by
  simp [intoVec,filled,dead,live]

theorem converted_pointer_stale (b : Box) (p : Pointer) :
    livePointer (dead b) p = false := rfl

theorem move_once (b : Box) : intoVec (dead b) = none := rfl

theorem pointer_guards_exact (layout : Layout) (p : Pointer) :
    admissible layout p = true ↔ 0 < layout.alignment ∧
      (p.address.val &&& (layout.alignment-1)) = 0 ∧ (p.address.val ≠ 0 ∨ layout.size = 0) := by
  simp [admissible,aligned,nonnull,not_and_or, and_assoc]

end RegexRel.SourceMatch.Trust.MirBox14
