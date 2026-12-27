module

public import RegexRel.SourceMatch.Trust.MirDotAdmission14

/-! Logical Box<[Interval; N]> contract: the compiler's pointer guards
and same owner/epoch are checked before exactly N actual interval values
are initialized. Consuming the box transfers the complete array to Vec;
partial/wrong-length initialization and second conversion are refused.
The physical Box layout/allocator contract is still external. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirArrayBox14

open MirNormalization14 (WordInterval Vector)
open MirBox14 (Layout Usize Pointer)

structure Box where
  header : MirBox14.Box
  count : Nat
  payload : Option (List WordInterval)

def fresh (owner : Nat) (address : Usize) (count : Nat) : Box :=
  ⟨MirBox14.fresh owner address,count,none⟩

def pointer (b : Box) : Pointer := MirBox14.pointer b.header

def fill (layout : Layout) (b : Box) (p : Pointer) (items : List WordInterval) : Option Box :=
  if MirBox14.livePointer b.header p && MirBox14.admissible layout p &&
      b.payload.isNone && decide (items.length = b.count) then
    some {b with payload := some items}
  else none

def dead (b : Box) : Box := {b with header := MirBox14.dead b.header,payload := none}

def intoVec (b : Box) : Option (Box × Vector) := do
  if !b.header.live then none else
    let items ← b.payload
    if items.length = b.count then
      return (dead b,MirBorrow14.fresh (b.header.owner+1) items)
    else none

theorem fill_exact (layout : Layout) (owner : Nat) (address : Usize) (count : Nat)
    (items : List WordInterval) (length : items.length = count)
    (admitted : MirBox14.admissible layout (pointer (fresh owner address count)) = true) :
    fill layout (fresh owner address count) (pointer (fresh owner address count)) items =
      some {fresh owner address count with payload := some items} := by
  unfold fill
  rw [show MirBox14.livePointer (fresh owner address count).header (pointer (fresh owner address count)) = true from
    MirBox14.own_pointer (MirBox14.fresh owner address)]
  rw [admitted]
  simp [fresh,length]

theorem wrong_length (layout : Layout) (b : Box) (p : Pointer) (items : List WordInterval)
    (wrong : items.length ≠ b.count) : fill layout b p items = none := by simp [fill,wrong]

theorem wrong_pointer (layout : Layout) (b : Box) (p : Pointer) (items : List WordInterval)
    (wrong : MirBox14.livePointer b.header p = false) : fill layout b p items = none := by simp [fill,wrong]

theorem guards_required (layout : Layout) (b : Box) (p : Pointer) (items : List WordInterval)
    (bad : MirBox14.admissible layout p = false) : fill layout b p items = none := by simp [fill,bad]

theorem convert_exact (owner : Nat) (address : Usize) (count : Nat) (items : List WordInterval)
    (length : items.length = count) :
    intoVec {fresh owner address count with payload := some items} =
      some (dead (fresh owner address count),MirBorrow14.fresh (owner+1) items) := by
  simp [intoVec,fresh,MirBox14.fresh,length,dead,MirBox14.dead]

theorem uninitialized (b : Box) (missing : b.payload = none) : intoVec b = none := by
  simp [intoVec,missing]

theorem move_once (b : Box) : intoVec (dead b) = none := by rfl

def pack (layout : Layout) (owner : Nat) (address : Usize) (count : Nat)
    (items : List WordInterval) : Option (Box × Vector) := do
  let b := fresh owner address count
  let filled ← fill layout b (pointer b) items
  intoVec filled

theorem pack_exact (layout : Layout) (owner : Nat) (address : Usize) (count : Nat)
    (items : List WordInterval) (length : items.length = count)
    (admitted : MirBox14.admissible layout (pointer (fresh owner address count)) = true) :
    pack layout owner address count items =
      some (dead (fresh owner address count),MirBorrow14.fresh (owner+1) items) := by
  unfold pack
  dsimp only
  rw [fill_exact layout owner address count items length admitted]
  exact convert_exact owner address count items length

end RegexRel.SourceMatch.Trust.MirArrayBox14
