module

public import RegexRel.SourceMatch.Trust.VecPayload14
public import RegexRel.SourceMatch.Trust.VecHeader14

/-! A live allocation record identifies an interval buffer, including the
zero-capacity dangling representation. The owner token is distinct from
its numeric address. Contents come from the heap, never from the record. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeSet14
open MirIntervalBytes14 (Heap readInterval)
open MirNormalization14 (WordInterval)

structure Region where
  owner : Nat
  epoch : Nat
  data : Nat
  capacity : Nat
  live : Bool
  deriving DecidableEq, Repr

structure View where
  header : Nat
  owner : Nat
  epoch : Nat
  deriving DecidableEq, Repr

def descriptor (r : Region) (n : Nat) : VecHeader14.Header := ⟨r.capacity,r.data,n⟩

def current (r : Region) (p : View) : Prop :=
  r.live = true ∧ r.owner = p.owner ∧ r.epoch = p.epoch ∧
    (r.capacity = 0 ∨ p.header+24 ≤ r.data ∨ r.data+8*r.capacity ≤ p.header)

instance (r : Region) (p : View) : Decidable (current r p) := by unfold current; infer_instance

def read (mem : Heap) (r : Region) (p : View) : Option (List WordInterval) := do
  if current r p then
    let v ← VecHeader14.read mem p.header
    if v = descriptor r v.len then VecPayload14.read mem r.data v.len else none
  else none

theorem read_spec {mem r p xs} (ok : read mem r p = some xs) :
    current r p ∧ VecHeader14.read mem p.header = some (descriptor r xs.length) ∧
    (descriptor r xs.length).legal ∧ VecPayload14.read mem r.data xs.length = some xs := by
  unfold read at ok
  split at ok
  · rename_i live
    obtain ⟨v,head,rest⟩ := Option.bind_eq_some_iff.mp ok
    split at rest
    · rename_i same
      have len := ((VecPayload14.read_eq_some_iff _ _ _ _).mp rest).1
      rw [len,← same]
      exact ⟨live,head,(VecHeader14.read_valid _ _ _ head).2.2.2,rest⟩
    · contradiction
  · contradiction

theorem width {mem r p xs} (ok : read mem r p = some xs) : xs.length < 2^63 := by
  obtain ⟨le,_,_,small,_,_⟩ := (read_spec ok).2.2.1
  simp only [descriptor] at le small
  omega

theorem item {mem r p xs} {i : Nat} {x : WordInterval}
    (ok : read mem r p = some xs) (hit : xs[i]? = some x) :
    readInterval mem (r.data+8*i) = some x :=
  ((VecPayload14.read_eq_some_iff _ _ _ _).mp (read_spec ok).2.2.2).2 i x hit

def Ready (mem : Heap) (r : Region) (p : View) (n : Nat) : Prop :=
  current r p ∧ 0 < p.header ∧ p.header % 8 = 0 ∧ p.header+24 ≤ 2^64 ∧
  (descriptor r n).legal ∧ VecPayload14.vacant mem p.header 3 = true ∧
  VecPayload14.vacant mem r.data n = true

instance (mem : Heap) (r : Region) (p : View) (n : Nat) : Decidable (Ready mem r p n) := by
  unfold Ready; infer_instance

def install (mem : Heap) (r : Region) (p : View) (xs : List WordInterval) : Heap :=
  VecHeader14.write (VecPayload14.write mem r.data xs) p.header (descriptor r xs.length)

def publish (mem : Heap) (r : Region) (p : View) (xs : List WordInterval) : Option Heap :=
  if Ready mem r p xs.length then some (install mem r p xs) else none

theorem publish_exact {mem r p xs} (ready : Ready mem r p (List.length xs)) :
    publish mem r p xs = some (install mem r p xs) := by simp [publish,ready]

theorem read_install {mem r p xs} (ready : Ready mem r p (List.length xs)) :
    read (install mem r p xs) r p = some xs := by
  obtain ⟨live,h,a,b,v,_,_⟩ := ready
  have head := VecHeader14.read_write (VecPayload14.write mem r.data xs) _ _ h a b v
  have agree : VecPayload14.read (install mem r p xs) r.data xs.length = some xs := by
    rw [VecPayload14.read_congr _ (VecPayload14.write mem r.data xs) _ _ (by
      intro q lo hi
      apply VecHeader14.write_outside
      have span := live.2.2.2
      have le : xs.length ≤ r.capacity := v.1
      omega)]
    exact VecPayload14.read_write _ _ _
  change VecHeader14.read (install mem r p xs) p.header = some (descriptor r xs.length) at head
  simp [read,live,head,descriptor,agree]

theorem published {mem r p xs out} (ok : publish mem r p xs = some out) :
    read out r p = some xs := by
  unfold publish at ok
  split at ok
  · cases ok; exact read_install (by assumption)
  · contradiction

theorem frame {mem r p xs out} (ok : publish mem r p xs = some out) (q : Nat)
    (head : q < p.header ∨ p.header+24 ≤ q) (data : q < r.data ∨ r.data+8*xs.length ≤ q) :
    out q = mem q := by
  unfold publish at ok
  split at ok
  · cases ok
    unfold install
    rw [VecHeader14.write_outside _ _ _ _ head,VecPayload14.write_outside _ _ _ _ data]
  · contradiction

theorem refused {mem r p xs} (bad : ¬ Ready mem r p (List.length xs)) :
    publish mem r p xs = none := by simp [publish,bad]

theorem stale (mem : Heap) (r : Region) (p : View) (bad : r.epoch ≠ p.epoch) :
    read mem r p = none := by simp [read,current,bad]

end RegexRel.SourceMatch.Trust.NativeSet14
