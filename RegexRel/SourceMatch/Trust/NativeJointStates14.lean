module

public import RegexRel.SourceMatch.Trust.NativeJointRootBridge14
public import RegexRel.SourceMatch.Trust.NativeJointRestore14
public import RegexRel.SourceMatch.Trust.NativeUseStep14

/-! The initial pair of Builder::state calls. Each result is the length
read from the Vec before pushing a default state. Both inner vectors are
empty, and the second state reuses the initial capacity of four. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointStates14

open VecHeader14 (Header read write)
open MirIntervalBytes14 (Heap)
open NativeVecPayStore14 (State)
open NativeSuffix14 (header nextIndex)

def start (s : State) := header (nextIndex s.arena.limit)
def blank : Header := ⟨0,8,0⟩
def states (b n : Nat) : Header := ⟨4,b+24,n⟩
def state (mem : Heap) (b : Nat) : Option (Nat × Heap) := do
  let h ← read mem b
  let data := if h.capacity = 0 then b+24 else h.data
  let cap := if h.capacity = 0 then 4 else h.capacity
  guard (h.len < cap)
  let first := data + 48*h.len
  let next := write (write mem first blank) (first+24) blank
  return (h.len,write next b ⟨cap,data,h.len+1⟩)

def pair (mem : Heap) (b : Nat) : Option (Nat × Nat × Heap) := do
  let (i,one) ← state (write mem b blank) b
  let (j,two) ← state one b
  return (i,j,two)

def filled (mem : Heap) (b : Nat) : Heap :=
  let one := write (write (write (write mem b blank) (b+24) blank) (b+48) blank) b (states b 1)
  write (write (write one (b+72) blank) (b+96) blank) b (states b 2)

structure Room (b : Nat) : Prop where
  pos : 0 < b
  align : b % 8 = 0
  size : b+216 ≤ 2^64

structure Layout (mem : Heap) (b : Nat) (first : Header) : Prop where
  top : read mem b = some (states b 2)
  eps0 : read mem (b+24) = some blank
  row0 : read mem (b+48) = some first
  eps1 : read mem (b+72) = some blank
  row1 : read mem (b+96) = some blank

theorem available {s : State} (small : s.arena.limit+512 < 2^63) :
    Room (start s) ∧ s.arena.limit ≤ start s ∧ start s+216+128 < 2^63 := by
  unfold start header nextIndex
  exact ⟨⟨by omega,by omega,by omega⟩,by omega,by omega⟩

theorem legal {b : Nat} (h : Room b) {n : Nat} (length : n ≤ 4) :
    (states b n).legal := by
  have := h.size
  have := h.align
  unfold states Header.legal
  simp only
  exact ⟨length,by omega,by omega,by decide,by omega,by omega⟩

theorem created {b : Nat} (h : Room b) (mem : Heap) :
    pair mem b = some (0,1,filled mem b) := by
  have width := h.size
  have init := VecHeader14.read_write mem b blank h.pos h.align (by omega) (by decide)
  have step (bytes : Heap) := VecHeader14.read_write bytes b (states b 1)
    h.pos h.align (by omega) (legal h (by decide))
  have run : state (write mem b blank) b =
      some (0,write (write (write (write mem b blank) (b+24) blank) (b+48) blank) b (states b 1)) := by
    rw [state,init]
    rfl
  simp [pair,run]
  rw [state,step]
  rfl

theorem same {x y : Heap} {b : Nat} (agree : ∀ j, b ≤ j → j < b+24 → x j = y j) :
    read x b = read y b := by
  unfold VecHeader14.read
  simp only [VecPayload14.read_bytes_congr x y b 24 agree]

theorem skip (mem : Heap) (b addr : Nat) (x : Header) (off : b+24 ≤ addr ∨ addr+24 ≤ b) :
    read (write mem addr x) b = read mem b := by
  exact same fun j lo hi => VecHeader14.write_outside _ _ _ _ (by omega)

theorem outside {b : Nat} (mem : Heap) {j : Nat} (off : j < b ∨ b+120 ≤ j) :
    filled mem b j = mem j := by
  unfold filled
  repeat rw [VecHeader14.write_outside _ _ _ _ (by omega)]

theorem made {b : Nat} (h : Room b) (mem : Heap) :
    Layout (filled mem b) b blank := by
  have width := h.size
  have pos := h.pos
  have align := h.align
  constructor <;> unfold filled <;> dsimp only
  · exact VecHeader14.read_write _ _ _ pos align (by omega) (legal h (by decide))
  all_goals
    repeat rw [skip _ _ _ _ (by omega)]
    exact VecHeader14.read_write _ _ blank (by omega) (by omega) (by omega) (by decide)

theorem Layout.agree {x y : Heap} {b : Nat} {first : Header} (h : Layout x b first)
    (sameBytes : ∀ j, b ≤ j → j < b+120 → y j = x j) : Layout y b first := by
  constructor <;> rw [same (y := x) (fun j lo hi => sameBytes j (by omega) (by omega))]
  · exact h.top
  · exact h.eps0
  · exact h.row0
  · exact h.eps1
  · exact h.row1

end RegexRel.SourceMatch.Trust.NativeJointStates14
