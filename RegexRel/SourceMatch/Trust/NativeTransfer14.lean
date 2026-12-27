module

public import RegexRel.SourceMatch.Trust.NativeDomain14
public import RegexRel.SourceMatch.Trust.NativeAdmission14

/-! A caller provides shared pointers and an unborrowed return place.
Resolving them uses the same store for both input handles and the destination.
All three results are compared with the program decoded from the image,
including its original fault types. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeTransfer14
open NativeDomain14 (Slot values fetch binary apart)
open NativeBinary14 (Op)
open NativeLoan14 (Place Pointer locate)
open NativeNormalize14 (Memory view)
open MirIntervalBytes14 (Heap)
open MirNormalization14 (project WordInterval)
open MatchRelA3Charset
open NativeAdmission14 (Image)

def receiver (m : Memory) (ptr : Pointer) : Option Slot := do
  if ptr.loan.kind = .shared then
    let r ← NativeLoan14.read m ptr.place.address ptr
    return ⟨r,view ptr.place⟩
  else none

def destination (m : Memory) (dst : Place) : Option Slot := do
  let a ← locate m dst.address dst
  if a.stack = [] then
    let r ← a.payload
    return ⟨r,view dst⟩
  else none

def run (op : Op) (mem : Heap) (m : Memory) (l r : Pointer) (dst : Place) : Option Heap := do
  let a ← receiver m l
  let b ← receiver m r
  let d ← destination m dst
  binary op mem a b d

def agrees (p : CharsetAdmission12.Program) (op : Op) (xs ys zs : List Interval) : Prop :=
  match op with
  | .union => p.union.val.run xs ys = some (.ok zs)
  | .intersect => p.intersect.val.run xs ys = some (.ok zs)
  | .subtract => p.subtract.val.run xs ys = .ok zs

theorem execution {mem m l r dst op out} (p : CharsetAdmission12.Program)
    (ran : run op mem m l r dst = some out) :
    ∃ a b d xs ys zs,
      receiver m l = some a ∧ receiver m r = some b ∧ destination m dst = some d ∧
      values mem a = some xs ∧ values mem b = some ys ∧
      values out a = some xs ∧ values out b = some ys ∧ values out d = some zs ∧
      agrees p op xs ys zs := by
  simp only [run,Bind.bind,Option.bind_eq_some_iff] at ran
  obtain ⟨a,ha,b,hb,d,hd,call⟩ := ran
  unfold binary at call
  split at call
  · cases hl : NativeSet14.read mem a.region a.place with
    | none => rw [NativeBinary14.refuse_left hl] at call; contradiction
    | some xs =>
      cases hr : NativeSet14.read mem b.region b.place with
      | none => rw [NativeBinary14.refuse_right hl hr] at call; contradiction
      | some ys =>
        have wl := NativeSet14.width hl
        have wr := NativeSet14.width hr
        obtain ⟨l',r'⟩ := NativeBinary14.sources_preserved hl hr call
        refine ⟨a,b,d,xs.map project,ys.map project,_,ha,hb,hd,?_,?_,?_,?_,
          NativeBinary14.projected_read hl hr call,?_⟩
        · simp [values,fetch,hl]
        · simp [values,fetch,hr]
        · simp [values,fetch,l']
        · simp [values,fetch,r']
        · cases op with
          | union =>
            rw [agrees,p.union_exact,pinned_union_exact _ _ (by simp only [List.length_map]; omega)]
            rfl
          | intersect =>
            rw [agrees,p.intersect_exact,pinned_intersect_exact _ _ (by simp only [List.length_map]; omega)
              (by simp only [List.length_map]; omega)]
            rfl
          | subtract => rw [agrees,p.subtract_exact,pinned_subtract_exact]; rfl
  · contradiction

def checked (rows : List String) (op : Op) (mem : Heap) (m : Memory) (l r : Pointer)
    (dst : Place) : Option Heap := do
  let _ ← NativeAdmission14.load rows
  run op mem m l r dst

theorem checked_agreement {rows mem m l r dst op out}
    (ran : checked rows op mem m l r dst = some out) :
    ∃ im a b d xs ys zs, NativeAdmission14.load rows = some im ∧
      receiver m l = some a ∧ receiver m r = some b ∧ destination m dst = some d ∧
      values mem a = some xs ∧ values mem b = some ys ∧
      values out a = some xs ∧ values out b = some ys ∧ values out d = some zs ∧
      agrees im.program op xs ys zs := by
  obtain ⟨im,loaded,call⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨a,b,d,xs,ys,zs,proof⟩ := execution im.program call
  exact ⟨im,a,b,d,xs,ys,zs,loaded,proof⟩

theorem failed_image {rows} (failed : NativeAdmission14.load rows = none)
    (op : Op) (mem : Heap) (m : Memory) (l r : Pointer) (dst : Place) :
    checked rows op mem m l r dst = none := by simp [checked,failed]

theorem expired {m l} (bad : NativeLoan14.read m l.place.address l = none)
    (op : Op) (mem : Heap) (r : Pointer) (dst : Place) : run op mem m l r dst = none := by
  have miss : receiver m l = none := by unfold receiver; split <;> simp [bad]
  simp [run,miss]

def copySet (mem : Heap) (m : Memory) (ptr : Pointer) (dst : Place) : Option Heap := do
  let src ← receiver m ptr
  let d ← destination m dst
  if apart src d then
    let xs ← fetch mem src
    NativeSet14.publish mem d.region d.place xs
  else none

theorem copied {mem m ptr dst out} (ran : copySet mem m ptr dst = some out) :
    ∃ a d xs, receiver m ptr = some a ∧ destination m dst = some d ∧ apart a d ∧
      fetch mem a = some xs ∧ fetch out a = some xs ∧ fetch out d = some xs := by
  simp only [copySet,Bind.bind,Option.bind_eq_some_iff] at ran
  obtain ⟨a,ha,d,hd,rest⟩ := ran
  split at rest
  · rename_i sep
    obtain ⟨xs,read,pub⟩ := Option.bind_eq_some_iff.mp rest
    refine ⟨a,d,xs,ha,hd,sep,read,?_,NativeSet14.published pub⟩
    apply NativeBinary14.preserved _ sep read
    intro q head data
    have le : xs.length ≤ d.region.capacity := (NativeSet14.read_spec (NativeSet14.published pub)).2.2.1.1
    exact NativeSet14.frame pub q head (by omega)
  · contradiction

theorem linked_dot (im : Image rows) {mem m src dst mode nl t d out result}
    (ran : NativeDomain14.dot mem m src dst mode nl t d = some (out,result)) (k : Nat) :
    CharsetAny13.run (CharsetAny13.linkedCalls im.program) im.dot.code.val mode nl (9+k) 0 {} =
      values out result := by
  rw [im.dot.linked, NativeDomain14.dot_exact ran]

end RegexRel.SourceMatch.Trust.NativeTransfer14
