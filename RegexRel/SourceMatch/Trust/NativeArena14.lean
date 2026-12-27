module

public import RegexRel.SourceMatch.Trust.NativeSet14

/-! A constructive allocator instance for three live interval vectors.
The caller chooses the two input capacities and the output reservation
before any result exists. Header and data occupy disjoint byte ranges.
Empty buffers have aligned, non-null pointers and reserve no data. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeArena14
open NativeSet14 (Region View Ready descriptor publish install)
open MirIntervalBytes14 (Heap)
open MirNormalization14 (WordInterval)

structure Space where
  left : Nat
  right : Nat
  result : Nat
  deriving Repr, DecidableEq

def Space.fits (s : Space) : Prop :=
  8*s.left < 2^63 ∧ 8*s.right < 2^63 ∧ 8*s.result < 2^63 ∧
  80+8*(s.left+s.right+s.result) < 2^64

instance (s : Space) : Decidable s.fits := by unfold Space.fits; infer_instance

def Space.first (s : Space) : Region := ⟨0,0,80,s.left,true⟩
def Space.second (s : Space) : Region := ⟨1,0,80+8*s.left,s.right,true⟩
def Space.output (s : Space) : Region := ⟨2,0,80+8*(s.left+s.right),s.result,true⟩
def l : View := ⟨8,0,0⟩
def r : View := ⟨32,1,0⟩
def d : View := ⟨56,2,0⟩

def blank : Heap := fun _ => none

def init (s : Space) (xs ys : List WordInterval) : Option Heap := do
  if s.fits then
    let first ← publish blank s.first l xs
    publish first s.second r ys
  else none

def ok (s : Space) (xs ys : List WordInterval) : Prop :=
  s.fits ∧ xs.length ≤ s.left ∧ ys.length ≤ s.right

theorem fits_of_budget (s : Space) (bound : 8*(s.left+s.right+s.result) < 2^63) :
    s.fits := by unfold Space.fits; omega

theorem blank_ready {s : Space} (fit : s.fits) :
    Ready blank s.first l s.left ∧ Ready blank s.second r s.right ∧
      Ready blank s.output d s.result := by
  unfold Space.fits at fit
  simp [Ready,NativeSet14.current,descriptor,VecHeader14.Header.legal,
    Space.first,Space.second,Space.output,l,r,d,VecPayload14.vacant_iff,blank]
  omega

theorem less {mem a p n k} (ready : Ready mem a p n) (le : k ≤ n) :
    Ready mem a p k := by
  obtain ⟨cur,nz,aligned,bound,v,head,data⟩ := ready
  exact ⟨cur,nz,aligned,bound,⟨le.trans v.1,v.2⟩,head,
    VecPayload14.vacant_prefix _ _ _ _ le data⟩

def ordered (a : Region) (p : View) (b : Region) (q : View) : Prop :=
  p.header+24 ≤ q.header ∧ q.header+24 ≤ a.data ∧ a.data+8*a.capacity ≤ b.data

theorem ready_after {mem out a p b q xs n}
    (adj : ordered a p b q) (first : publish mem a p xs = some out)
    (ready : Ready mem b q n) : Ready out b q n := by
  have cap : xs.length ≤ a.capacity := (NativeSet14.read_spec (NativeSet14.published first)).2.2.1.1
  obtain ⟨cur,h,k,w,v,head,data⟩ := ready
  unfold ordered at adj
  refine ⟨cur,h,k,w,v,?_,?_⟩
  · rw [VecPayload14.vacant_iff] at head ⊢
    intro i lt
    rw [NativeSet14.frame first _ (by omega) (by omega)]
    exact head i lt
  · rw [VecPayload14.vacant_iff] at data ⊢
    intro i lt
    rw [NativeSet14.frame first _ (by omega) (by omega)]
    exact data i lt

theorem order (s : Space) :
    ordered s.first l s.second r ∧ ordered s.first l s.output d ∧ ordered s.second r s.output d := by
  simp only [ordered,Space.first,Space.second,Space.output,l,r,d]
  omega

theorem kept {mem out a p b q xs ys}
    (adj : ordered a p b q) (read : NativeSet14.read mem a p = some xs)
    (pub : publish mem b q ys = some out) : NativeSet14.read out a p = some xs := by
  obtain ⟨cur,head,valid,items⟩ := NativeSet14.read_spec read
  have cap : xs.length ≤ a.capacity := valid.1
  unfold ordered at adj
  have h : VecHeader14.read out p.header = VecHeader14.read mem p.header := by
    unfold VecHeader14.read
    rw [VecPayload14.read_bytes_congr _ _ _ _ (fun j lo hi =>
      NativeSet14.frame pub j (by omega) (by omega))]
  have t : VecPayload14.read out a.data xs.length = some xs := by
    rw [VecPayload14.read_congr _ mem _ _ (fun j lo hi =>
      NativeSet14.frame pub j (by omega) (by omega))]
    exact items
  simp [NativeSet14.read,cur,h,head,descriptor,t]

theorem init_exact {s xs ys} (safe : ok s xs ys) :
    ∃ mem, init s xs ys = some mem ∧ NativeSet14.read mem s.first l = some xs ∧
      NativeSet14.read mem s.second r = some ys ∧ Ready mem s.output d s.result := by
  obtain ⟨a,b,c⟩ := blank_ready safe.1
  obtain ⟨ab,ac,bc⟩ := order s
  have first := NativeSet14.publish_exact (xs := xs) (less a safe.2.1)
  have second := NativeSet14.publish_exact (xs := ys) (less (ready_after ab first b) safe.2.2)
  exact ⟨_,by simp [init,safe.1,first,second],kept ab (NativeSet14.published first) second,
    NativeSet14.published second,ready_after bc second (ready_after ac first c)⟩

theorem init_iff (s : Space) (xs ys : List WordInterval) :
    (init s xs ys).isSome = true ↔ ok s xs ys := by
  constructor
  · intro has
    obtain ⟨out,ran⟩ := Option.isSome_iff_exists.mp has
    unfold init at ran
    split at ran
    · rename_i fit
      obtain ⟨first,pub,pub'⟩ := Option.bind_eq_some_iff.mp ran
      exact ⟨fit,(NativeSet14.read_spec (NativeSet14.published pub)).2.2.1.1,
        (NativeSet14.read_spec (NativeSet14.published pub')).2.2.1.1⟩
    · contradiction
  · intro safe
    obtain ⟨_,ran,_⟩ := init_exact safe
    simp [ran]

end RegexRel.SourceMatch.Trust.NativeArena14
