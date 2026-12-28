module

public import RegexRel.SourceMatch.Trust.NativeDotCaller14
public import RegexRel.SourceMatch.Trust.NativeClassReturn14

/-! The dot continuation moves the actual callee result through 63,
62 and 61. The byte bounds at locals 2 and 11 are read as scalars,
and local 66 carries the span passed to the expression constructor. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeDotExpr14

open NativeFrame14 (Stack Region setCell fetch init)
open NativeDomainOwners14 (Returned State)
open NativeLoan14 (Place)

inductive Value where
  | byte (n : Nat)
  | span (lo hi : Nat)
  | owned (p : Place)
  | kind (p : Place)
  | expr (p : Place) (lo hi : Nat)
  | ok (p : Place) (lo hi : Nat)
  deriving DecidableEq

def copyable : Value → Bool
  | .byte _ => true
  | _ => false

def moves (cap : Nat) (f : Region) (s : Stack Value) : Option (Stack Value) := do
  let (.owned p,t) ← fetch cap f copyable s (.move 63) | none
  let t ← init cap f t 62 (.kind p)
  let (.byte lo,t) ← fetch cap f copyable t (.copy 2) | none
  let (.byte hi,t) ← fetch cap f copyable t (.copy 11) | none
  let t ← init cap f t 66 (.span lo hi)
  let (.kind q,t) ← fetch cap f copyable t (.move 62) | none
  let (.span first last,t) ← fetch cap f copyable t (.move 66) | none
  let t ← init cap f t 61 (.expr q first last)
  let (.expr a i j,t) ← fetch cap f copyable t (.move 61) | none
  init cap f t 0 (.ok a i j)

def run (cap : Nat) (f : Region) (s : Stack Value) (ret : Returned) : Option (Stack Value) := do
  guard (ret.block = 8)
  let (.owned p,_) ← fetch 10 NativeDomainOwners14.localFrame NativeSetCall14.copyable ret.frame (.move 0)
    | none
  let first ← init cap f s 63 (.owned p)
  moves cap f first

def changed (f : Region) (s : Stack Value) (p : Place) (lo hi : Nat) : Stack Value :=
  let t := setCell (setCell s (f.base+63) .moved) (f.base+62) .moved
  let t := setCell (setCell t (f.base+66) .moved) (f.base+61) .moved
  setCell t (f.base+0) (.initialized (.ok p lo hi))

def targets : List Nat := [63,62,66,61,0]

structure Ready (cap : Nat) (f : Region) (s : Stack Value) (lo hi : Nat) : Prop where
  fits : f.within cap
  slots : 67 ≤ f.slots
  first : s (f.base+2) = .initialized (.byte lo)
  last : s (f.base+11) = .initialized (.byte hi)
  openSlots : ∀ j, ∀ (_mem : j ∈ targets), (s (f.base+j)).value = none

theorem exact_moves {cap f s lo hi} (h : Ready cap f s lo hi) (ret : Returned)
    (block : ret.block = 8) (slot : ret.frame 0 = .initialized (.owned ret.result)) :
    run cap f s ret = some (changed f s ret.result lo hi) := by
  have fits (i : Nat) (bound : i ≤ 66) := NativeFrame14.locate_of_within h.fits
    (show i < f.slots from Nat.lt_of_lt_of_le (Nat.lt_succ_of_le bound) h.slots)
  have retMove : fetch 10 NativeDomainOwners14.localFrame NativeSetCall14.copyable ret.frame (.move 0) =
      some (.owned ret.result,setCell ret.frame 0 .moved) := by
    simp [fetch, show NativeDomainOwners14.localFrame.locate 10 0 = some 0 from rfl,
      slot,NativeFrame14.Cell.value]
  have clear (j : Nat) (mem : j ∈ targets) := h.openSlots j mem
  let t := setCell s (f.base+63) (.initialized (.owned ret.result))
  let u := setCell s (f.base+63) .moved
  let v := setCell u (f.base+62) (.initialized (.kind ret.result))
  let w := setCell v (f.base+66) (.initialized (.span lo hi))
  let b := setCell u (f.base+62) .moved
  let z := setCell b (f.base+66) .moved
  let e := setCell z (f.base+61) (.initialized (.expr ret.result lo hi))
  have a0 : init cap f s 63 (.owned ret.result) = some t := by
    simp [init,fits 63 (by decide),clear 63 (by simp [targets]),t]
  have a1 : fetch cap f copyable t (.move 63) = some (.owned ret.result,u) := by
    have same : setCell t (f.base+63) .moved = u := by funext q; simp [setCell,t,u]; split <;> simp_all
    simp [fetch,fits 63 (by decide),same,show t (f.base+63) = .initialized (.owned ret.result) by simp [t,setCell],NativeFrame14.Cell.value]
  have a2 : init cap f u 62 (.kind ret.result) = some v := by
    simp [init,fits 62 (by decide),clear 62 (by simp [targets]),u,setCell,v]
  have a3 : fetch cap f copyable v (.copy 2) = some (.byte lo,v) := by
    simp [fetch,fits 2 (by decide),v,u,setCell,h.first,NativeFrame14.Cell.value,copyable]
  have a4 : fetch cap f copyable v (.copy 11) = some (.byte hi,v) := by
    simp [fetch,fits 11 (by decide),v,u,setCell,h.last,NativeFrame14.Cell.value,copyable]
  have a5 : init cap f v 66 (.span lo hi) = some w := by
    simp [init,fits 66 (by decide),clear 66 (by simp [targets]),w,v,u,setCell]
  let temp := setCell w (f.base+62) .moved
  have a6 : fetch cap f copyable w (.move 62) = some (.kind ret.result,temp) := by
    simp [fetch,fits 62 (by decide),w,v,setCell,NativeFrame14.Cell.value,temp]
  have a7 : fetch cap f copyable temp (.move 66) = some (.span lo hi,z) := by
    have same : setCell temp (f.base+66) .moved = z := by
      funext q
      by_cases i : q = f.base+66
      · simp [i,z,setCell]
      · by_cases j : q = f.base+62 <;> simp [setCell,temp,z,b,w,v,i,j]
    have cell : temp (f.base+66) = .initialized (.span lo hi) := by simp [temp,w,setCell]
    simp [fetch,fits 66 (by decide),same,cell,NativeFrame14.Cell.value]
  have a8 : init cap f z 61 (.expr ret.result lo hi) = some e := by
    simp [init,fits 61 (by decide),clear 61 (by simp [targets]),e,z,b,u,setCell]
  have a9 : fetch cap f copyable e (.move 61) = some (.expr ret.result lo hi,setCell z (f.base+61) .moved) := by
    have same : setCell e (f.base+61) .moved = setCell z (f.base+61) .moved := by
      funext q; by_cases eq : q = f.base+61 <;> simp [setCell,e,eq]
    have cell : e (f.base+61) = .initialized (.expr ret.result lo hi) := by simp [e,setCell]
    simp [fetch,fits 61 (by decide),same,cell,NativeFrame14.Cell.value]
  have a10 : init cap f (setCell z (f.base+61) .moved) 0 (.ok ret.result lo hi) =
      some (changed f s ret.result lo hi) := by
    simp [init,fits 0 (by decide),show (s f.base).value = none by simpa using clear 0 (by simp [targets]),
      changed,z,b,u,setCell]
  simp [run,block,retMove,a0,moves,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10]

theorem untouched (f : Region) (s : Stack Value) (p : Place) (lo hi q : Nat)
    (away : ∀ j, ∀ (_mem : j ∈ targets), q ≠ f.base+j) :
    changed f s p lo hi q = s q := by
  simp [changed,setCell,away 63 (by simp [targets]),away 62 (by simp [targets]),
    away 66 (by simp [targets]),away 61 (by simp [targets]),show q ≠ f.base by simpa using away 0 (by simp [targets])]

end RegexRel.SourceMatch.Trust.NativeDotExpr14
