module

public import RegexRel.SourceMatch.Trust.NativeSet14
public import RegexRel.SourceMatch.Trust.IntervalPack14
public import RegexRel.SourceMatch.Trust.MirCharsetEmptyCall14

/-! Finish an allocation by writing only the Vec header. In particular
the payload is the one moved by the constructor. For from_interval this
is the input of from_u32_intervals, before normalization. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeConstruct14
open NativeSet14 (Region View Ready descriptor)
open MirNormalization14 (WordInterval)
open MirIntervalBytes14 (Heap writeInterval singletonPack)
open MirBox14 (Usize)
open MirCharsetConstruct14 (endpoints)

def allocation (owner : Nat) (a : Usize) : Region := ⟨owner+1,0,a.val,1,true⟩

def finishHeader (before after : Heap) (r : Region) (p : View) : Option Heap :=
  if Ready before r p 1 then some (VecHeader14.write after p.header (descriptor r 1))
  else none

theorem seal_exact {mem r p} (ready : Ready mem r p 1) (x : WordInterval) :
    ∃ out, finishHeader mem (writeInterval mem r.data x) r p = some out ∧
      NativeSet14.read out r p = some [x] ∧
      ∀ q, ∀ (_outside : q < p.header ∨ p.header+24 ≤ q),
        out q = writeInterval mem r.data x q := by
  refine ⟨VecHeader14.write (writeInterval mem r.data x) p.header (descriptor r 1),by simp [finishHeader,ready],?_,?_⟩
  · exact NativeSet14.read_install (xs := [x]) ready
  · exact fun q outside => VecHeader14.write_outside _ _ _ q outside

def singleton (mem : Heap) (owner : Nat) (a : Usize) (p : View) (ch : Scalar) : Option Heap := do
  let (after,_,_) ← singletonPack mem owner a ch
  finishHeader mem after (allocation owner a) p

theorem singleton_exact {mem owner a p} (ch : Scalar)
    (alloc : IntervalPack14.AllocationReady mem owner a)
    (ready : Ready mem (allocation owner a) p 1) :
    ∃ out, singleton mem owner a p ch = some out ∧
      NativeSet14.read out (allocation owner a) p = some [endpoints ch ch] := by
  obtain ⟨out,ran,read,_⟩ := seal_exact ready (endpoints ch ch)
  unfold singleton
  rw [MirIntervalBytes14.singletonPack_exact _ _ _ _ alloc.admitted alloc.bounded alloc.uninitialized]
  exact ⟨out,ran,read⟩

def rangeInput (cap : Nat) (caller callee : NativeFrame14.Region)
    (s : NativeFrame14.Stack MirInterval14.Value) (mem : Heap) (owner : Nat)
    (a : Usize) (p : View) : Option Heap := do
  let .packed result _ ← IntervalPack14.range cap caller callee s mem owner a | none
  finishHeader mem result.heap (allocation owner a) p

theorem range_input {cap caller callee s lo hi mem owner a p}
    (call : NativeIntervalCall14.Ready cap caller callee s lo hi)
    (alloc : IntervalPack14.AllocationReady mem owner a)
    (ready : Ready mem (allocation owner a) p 1) (ordered : lo.val ≤ hi.val) :
    ∃ out, rangeInput cap caller callee s mem owner a p = some out ∧
      NativeSet14.read out (allocation owner a) p = some [endpoints lo hi] := by
  obtain ⟨out,ran,read,_⟩ := seal_exact ready (endpoints lo hi)
  unfold rangeInput
  rw [IntervalPack14.range_exact call alloc,ite_eq_left ordered]
  exact ⟨out,ran,read⟩

theorem panic_no_header {cap caller callee s lo hi mem owner a} (p : View)
    (call : NativeIntervalCall14.Ready cap caller callee s lo hi)
    (alloc : IntervalPack14.AllocationReady mem owner a) (reversed : hi.val < lo.val) :
    rangeInput cap caller callee s mem owner a p = none := by
  unfold rangeInput
  rw [IntervalPack14.range_exact call alloc,ite_eq_right (by omega)]
  rfl

open MirCharsetEmptyCall14 (Memory emptyBody)
def emptyRegion (c : Memory WordInterval) : Region := ⟨c.owner,c.epoch+1,4,0,true⟩
def emptySet (mem : Heap) (c : Memory WordInterval) (p : View) : Option Heap := do
  let (d,_) ← emptyBody c MirFrame14.empty
  let xs ← d.contents
  NativeSet14.publish mem ⟨d.owner,d.epoch,4,0,true⟩ p xs

theorem empty_exact {mem p} (c : Memory WordInterval)
    (vacant : c.contents = none) (free : c.loans = []) (ready : Ready mem (emptyRegion c) p 0) :
    ∃ out, emptySet mem c p = some out ∧ NativeSet14.read out (emptyRegion c) p = some [] := by
  unfold emptySet
  rw [MirCharsetEmptyCall14.empty_exact c vacant free]
  exact ⟨_,NativeSet14.publish_exact (xs := []) ready,NativeSet14.read_install (xs := []) ready⟩

end RegexRel.SourceMatch.Trust.NativeConstruct14
