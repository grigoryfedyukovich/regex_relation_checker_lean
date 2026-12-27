module

public import RegexRel.SourceMatch.Trust.NativeConstants14
public import RegexRel.SourceMatch.Trust.NativeBinary14
public import RegexRel.SourceMatch.Trust.NativeConstruct14
public import RegexRel.RustCharsetAlphabet

/-! Materialize scalar domains and use exactly the returned allocation as
an operand. The false arm of dot uses the singleton constructor on another
disjoint allocation. The true arm returns the domain itself. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeDomain14

open MirIntervalBytes14 (Heap)
open MirNormalization14 (WordInterval project)
open NativeSet14 (Region View)
open NativeNormalize14 (Memory view registered)
open NativeLoan14 (Place)
open NativeBinary14 (separate)
open RustCharsetPrimitives (alphabetIntervals)
open RustCharsetAlphabet (newline dotIntervals)

structure Slot where
  region : Region
  place : View

def fetch (mem : Heap) (s : Slot) := NativeSet14.read mem s.region s.place
def values (mem : Heap) (s : Slot) := (fetch mem s).map (List.map project)
def apart (a b : Slot) := separate a.region a.place b.region b.place
instance (a b : Slot) : Decidable (apart a b) := by unfold apart; infer_instance

def make (mem : Heap) (m : Memory) (src dst : Place) (mode : Alphabet) : Option (Heap × Slot) := do
  let (out,after) ← NativeConstants14.run mem m src dst (.alphabet mode)
  let r ← registered after dst
  return (out,⟨r,view dst⟩)

theorem domain_value {mem m src dst mode out u} (made : make mem m src dst mode = some (out,u)) :
    values out u = some (alphabetIntervals mode) := by
  simp only [make,Bind.bind,Option.bind_eq_some_iff,Pure.pure,Option.some.injEq] at made
  obtain ⟨⟨h,after⟩,ran,r,reg,eq⟩ := made
  cases eq
  obtain ⟨_,xs,got,proj⟩ := NativeConstants14.output ran
  simp [NativeNormalize14.read,reg] at got
  simp [values,fetch,got,proj,NativeConstants14.expected]

def binary (op : NativeBinary14.Op) (mem : Heap) (a b d : Slot) : Option Heap :=
  if apart a b ∨ (a.region = b.region ∧ a.place = b.place) then
    NativeBinary14.run op mem a.region a.place b.region b.place d.region d.place
  else none

theorem binary_result {op mem a b d out xs ys} (left : values mem a = some xs)
    (right : values mem b = some ys) (ran : binary op mem a b d = some out) :
    values out d = some (NativeBinary14.projected op xs ys) := by
  obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp left
  obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp right
  unfold binary at ran
  split at ran
  · exact NativeBinary14.projected_read hl hr ran
  · contradiction

def applyDomain (clip : Bool) (mem : Heap) (u input d : Slot) : Option Heap :=
  if clip then binary .intersect mem input u d else binary .subtract mem u input d

theorem applied {mem m src dst mode h u input d out xs} (clip : Bool)
    (made : make mem m src dst mode = some (h,u)) (source : values h input = some xs)
    (ran : applyDomain clip h u input d = some out) :
    values out d = some (if clip then RustCharsetAlphabet.clipped mode xs
      else RustCharsetAlphabet.complement mode xs) := by
  cases clip
  · exact binary_result (op := .subtract) (domain_value made) source ran
  · exact binary_result (op := .intersect) source (domain_value made) ran

structure Temp where
  owner : Nat
  address : MirBox14.Usize
  target : View

def Temp.slot (t : Temp) : Slot := ⟨NativeConstruct14.allocation t.owner t.address,t.target⟩

def valid (mem : Heap) (t : Temp) : Prop :=
  MirBox14.admissible MirIntervalBytes14.layout (MirBox14.pointer (MirBox14.fresh t.owner t.address)) = true ∧
  t.address.val+8 ≤ 2^64 ∧ MirIntervalBytes14.vacant mem t.address.val = true ∧
  NativeSet14.Ready mem t.slot.region t.target 1

instance (mem : Heap) (t : Temp) : Decidable (valid mem t) := by unfold valid; infer_instance

theorem newline_exact {mem u t xs} (ok : valid mem t) (sep : apart u t.slot)
    (read : values mem u = some xs) :
    ∃ h, NativeConstruct14.singleton mem t.owner t.address t.target newline = some h ∧
      values h u = some xs ∧ values h t.slot = some (RustCharsetPrimitives.singleton newline) := by
  obtain ⟨a,b,c,ready⟩ := ok
  obtain ⟨items,got,rfl⟩ := Option.map_eq_some_iff.mp read
  let x := MirCharsetConstruct14.endpoints newline newline
  let h := NativeSet14.install mem t.slot.region t.target [x]
  have pub : NativeSet14.publish mem t.slot.region t.target [x] = some h := NativeSet14.publish_exact ready
  have keep : fetch h u = some items := by
    apply NativeBinary14.preserved _ sep got
    intro q head data
    exact NativeSet14.frame pub q head data
  refine ⟨h,?_,by simp [values,keep],?_⟩
  · unfold NativeConstruct14.singleton
    rw [MirIntervalBytes14.singletonPack_exact _ _ _ _ a b c]
    exact if_pos_ready ready
  · have one : fetch h t.slot = some [x] := NativeSet14.published pub
    rw [values,one]; rfl
where
  if_pos_ready (ready : NativeSet14.Ready mem t.slot.region t.target 1) :
      NativeConstruct14.finishHeader mem
        (MirIntervalBytes14.writeInterval mem t.address.val (MirCharsetConstruct14.endpoints newline newline))
        t.slot.region t.target =
      some (NativeSet14.install mem t.slot.region t.target [MirCharsetConstruct14.endpoints newline newline]) := by
    unfold NativeConstruct14.finishHeader
    rw [ite_eq_left ready]
    rfl

def dot (mem : Heap) (m : Memory) (src dst : Place) (mode : Alphabet) (nl : Bool)
    (t : Temp) (d : Slot) : Option (Heap × Slot) := do
  let (h,u) ← make mem m src dst mode
  if nl then return (h,u)
  else if valid h t ∧ apart u t.slot then
    let k ← NativeConstruct14.singleton h t.owner t.address t.target newline
    let out ← binary .subtract k u t.slot d
    return (out,d)
  else none

theorem dot_exact {mem m src dst mode nl t d out result}
    (ran : dot mem m src dst mode nl t d = some (out,result)) :
    values out result = some (dotIntervals mode nl) := by
  unfold dot at ran
  obtain ⟨⟨h,u⟩,made,rest⟩ := Option.bind_eq_some_iff.mp ran
  have domain := domain_value made
  cases nl
  · simp only [Bool.false_eq_true,↓reduceIte] at rest
    split at rest
    · rename_i ready
      obtain ⟨k,single,left,right⟩ := newline_exact ready.1 ready.2 domain
      simp only [single,Bind.bind,Option.bind_some,Option.bind_eq_some_iff,Pure.pure,Option.some.injEq] at rest
      obtain ⟨z,call,eq⟩ := rest
      cases eq
      exact binary_result left right call
    · contradiction
  · cases rest
    exact domain

end RegexRel.SourceMatch.Trust.NativeDomain14
