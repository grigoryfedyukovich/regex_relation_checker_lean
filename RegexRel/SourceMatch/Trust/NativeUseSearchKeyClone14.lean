module

public import RegexRel.SourceMatch.Trust.NativeUseSearchKeyStore14
public import RegexRel.SourceRelation.Checked.CapturedKeys14

/-! A single key owns one vector. The product Clone body allocates and
copies two independent vector payloads in field order. Both clones
leave the original descriptors readable through the call. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchKeyClone14

open NativeDomainOwners14 (State)
open NativeNormalize14 (disjoint)
open NativeUseSearchKey14 (At KeyByte SubsetByte)
open NativeUseSearchKeyStore14 (Legal Outside)
open NativeUseSearchSubset14 (SubsetAt)
open RustSearchMachine (Query Key)
open VecHeader14 (Header)
open SourceRelation.Checked.CapturedKeys14 (Image Program)

structure Layout where
  base : Nat
  firstData : Nat
  secondData : Nat

def left (layout : Layout) (len : Nat) : Header := ⟨len,layout.firstData,len⟩

def right (layout : Layout) (len : Nat) : Header := ⟨len,layout.secondData,len⟩

structure ProductRoom (layout : Layout) (a b : List Nat) : Prop where
  first : Legal layout.base (left layout a.length)
  second : Legal (layout.base+24) (right layout b.length)
  firstPayload : disjoint layout.firstData (8*a.length) (layout.base+24) 24
  secondPayload : disjoint layout.secondData (8*b.length) layout.base 24
  buffers : disjoint layout.firstData (8*a.length) layout.secondData (8*b.length)

def Room (layout : Layout) : (query : Query) → Key query → Prop
  | .single _, ids => Legal layout.base (left layout ids.length)
  | .product _ _ _, (a,b) => ProductRoom layout a b

def Apart (layout : Layout) : (query : Query) → Key query → Nat → Prop
  | .single _, ids, p => Outside layout.base (left layout ids.length) p
  | .product _ _ _, (a,b), p =>
      Outside layout.base (left layout a.length) p ∧
        Outside (layout.base+24) (right layout b.length) p

theorem left_retained {s : State} {l : Layout} {a b : List Nat}
    (room : ProductRoom l a b)
    (header : VecHeader14.read s.bytes l.base = some (left l a.length))
    {p : Nat} (found : SubsetByte s l.base p) :
    Outside (l.base+24) (right l b.length) p := by
  have apart₁ := room.firstPayload
  have apart₂ := room.secondPayload
  have apart₃ := room.buffers
  unfold Outside right disjoint at *
  dsimp only at *
  rcases found with ⟨lo,hi⟩ | ⟨h,loaded,lo,hi⟩
  · omega
  · cases Option.some.inj (loaded.symm.trans header)
    simp only [left] at lo hi
    omega

/-- The two derived field projections select the two inline descriptors.
    The clone service takes fresh buffer addresses as its allocation reply. -/
def clone (program : Program) (s : State) (source : Nat) (dest : Layout) : Query → Option State
  | .single _ => do
    guard (program.uClone == 0)
    NativeUseSearchKeyStore14.clone s source dest.base dest.firstData
  | .product _ _ _ => do
    guard (program.pCloneL == 0 ∧ program.pCloneR == 1)
    let first ← NativeUseSearchKeyStore14.clone s source dest.base dest.firstData
    NativeUseSearchKeyStore14.clone first (source+24) (dest.base+24) dest.secondData

theorem clone_exact {rows : List String} (im : Image rows) {s : State} {source : Nat}
    {dest : Layout} {query : Query} {key : Key query}
    (present : At query s source key) (room : Room dest query key)
    (disjointSource : ∀ p, KeyByte query s source p → Apart dest query key p) :
    ∃ t, clone im.program s source dest query = some t ∧
      At query t dest.base key ∧ At query t source key ∧ t.owners = s.owners ∧
      ∀ p, Apart dest query key p → t.bytes p = s.bytes p := by
  cases query with
  | single g =>
    obtain ⟨t,ran,copy,owners,frame⟩ := NativeUseSearchKeyStore14.clone_exact present room
    refine ⟨t,?_,copy,NativeUseSearchKey14.subset_frame present (fun p live => frame p (disjointSource p live)),
      owners,frame⟩
    simp [clone,im.exactProgram,SourceRelation.Checked.CapturedKeys14.canonical,ran,guard]
  | product kind left right =>
    obtain ⟨a,b⟩ := key
    obtain ⟨oldA,oldB⟩ := present
    obtain ⟨middle,ranA,newA,ownersA,frameA⟩ := NativeUseSearchKeyStore14.clone_exact oldA room.first
    have aHeader := NativeUseSearchKeyStore14.clone_header oldA ranA
    have oldB' := NativeUseSearchKey14.subset_frame oldB (fun p live => frameA p (disjointSource p (Or.inr live)).1)
    obtain ⟨t,ranB,newB,ownersB,frameB⟩ := NativeUseSearchKeyStore14.clone_exact oldB' room.second
    have doneA := NativeUseSearchKey14.subset_frame newA (fun p live => frameB p (left_retained room aHeader live))
    have frame (p : Nat) (safe : Apart dest (.product kind left right) (a,b) p) :
        t.bytes p = s.bytes p := (frameB p safe.2).trans (frameA p safe.1)
    refine ⟨t,?_,⟨doneA,newB⟩,?_,ownersB.trans ownersA,frame⟩
    · simp [clone,im.exactProgram,SourceRelation.Checked.CapturedKeys14.canonical,ranA,ranB,guard]
    · exact ⟨NativeUseSearchKey14.subset_frame oldA (fun p live => frame p (disjointSource p (Or.inl live))),
        NativeUseSearchKey14.subset_frame oldB (fun p live => frame p (disjointSource p (Or.inr live)))⟩

def publish (s : State) (dest : Layout) : (query : Query) → Key query → Option State
  | .single _, ids => NativeUseSearchKeyStore14.publish s dest.base dest.firstData ids.length ids
  | .product _ _ _, (a,b) => do
    let first ← NativeUseSearchKeyStore14.publish s dest.base dest.firstData a.length a
    NativeUseSearchKeyStore14.publish first (dest.base+24) dest.secondData b.length b

def Bounded : (query : Query) → Key query → Prop
  | .single _, ids => ∀ id ∈ ids, id < 2^64
  | .product _ _ _, (a,b) => (∀ id ∈ a, id < 2^64) ∧ (∀ id ∈ b, id < 2^64)

theorem publish_exact {s : State} {dest : Layout} {query : Query} {key : Key query}
    (room : Room dest query key) (fits : Bounded query key) :
    ∃ t, publish s dest query key = some t ∧ At query t dest.base key ∧
      t.owners = s.owners ∧ ∀ p, Apart dest query key p → t.bytes p = s.bytes p := by
  cases query with
  | single g => exact NativeUseSearchKeyStore14.publish_exact room fits
  | product kind left right =>
    obtain ⟨a,b⟩ := key
    obtain ⟨middle,ranA,newA,ownersA,frameA⟩ := NativeUseSearchKeyStore14.publish_exact room.first fits.1
    obtain ⟨t,ranB,newB,ownersB,frameB⟩ := NativeUseSearchKeyStore14.publish_exact (s := middle) room.second fits.2
    have aHeader := NativeUseSearchKeyStore14.publish_header ranA
    refine ⟨t,by simp [publish,ranA,ranB],?_,ownersB.trans ownersA,?_⟩
    · exact ⟨NativeUseSearchKey14.subset_frame newA (fun p live => frameB p (left_retained room aHeader live)),
        newB⟩
    · exact fun p safe => (frameB p safe.2).trans (frameA p safe.1)

end RegexRel.SourceMatch.Trust.NativeUseSearchKeyClone14
