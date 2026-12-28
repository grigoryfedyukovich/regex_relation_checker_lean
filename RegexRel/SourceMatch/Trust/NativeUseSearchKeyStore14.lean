module

public import RegexRel.SourceMatch.Trust.NativeUseSearchKey14

/-! Publish a vector of NFA state IDs and clone its initialized bytes.
The clone reads the old prefix before installing a descriptor for a
different reservation. Its empty prefix uses no payload bytes. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchKeyStore14

open MirIntervalBytes14 (Byte Heap readBytes writeBytes)
open NativeDomainOwners14 (State)
open NativeNormalize14 (disjoint)
open NativeUseSearchKey14 (SubsetByte)
open NativeUseSearchMemory14 (SameBytes read_split write_split copied_read)
open NativeUseSearchSubset14 (SubsetAt)
open VecHeader14 (Header encodeWord)

def pack : List Nat → List Byte
  | [] => []
  | id::ids => encodeWord id ++ pack ids

theorem pack_size (ids : List Nat) : (pack ids).length = 8*ids.length := by
  induction ids with
  | nil => rfl
  | cons id ids ih => simp [pack,encodeWord,ih]; omega

theorem payload {bytes : Heap} {base : Nat} {ids : List Nat}
    (items : ∀ i id, ids[i]? = some id →
      readBytes bytes (base+8*i) 8 = some (encodeWord id)) :
    readBytes bytes base (8*ids.length) = some (pack ids) := by
  induction ids generalizing base with
  | nil => rfl
  | cons id ids ih =>
    have head : readBytes bytes base 8 = some (encodeWord id) := by simpa using items 0 id rfl
    have tail : readBytes bytes (base+8) (8*ids.length) = some (pack ids) := by
      apply ih
      intro i v got
      simpa [show (base+8)+8*i = base+8*(i+1) by omega] using items (i+1) v got
    rw [show 8*(id::ids).length = 8+8*ids.length by simp; omega,read_split,head,tail]
    rfl

theorem packed_word {bytes : Heap} {base i id : Nat} {ids : List Nat}
    (selected : ids[i]? = some id) :
    readBytes (writeBytes bytes base (pack ids)) (base+8*i) 8 = some (encodeWord id) := by
  induction ids generalizing bytes base i with
  | nil => simp at selected
  | cons first ids ih =>
    rw [pack,write_split]
    cases i with
    | zero =>
      have eq : first = id := Option.some.inj selected
      subst id
      let core := writeBytes bytes base (encodeWord first)
      have kept : SameBytes core (writeBytes core (base+8) (pack ids)) base 8 := by
        intro p _ hi
        exact MirIntervalBytes14.write_noninterference _ _ _ _ (Or.inl hi)
      change readBytes (writeBytes core (base+8) (pack ids)) base 8 = _
      rw [kept.read_bytes]
      exact MirIntervalBytes14.read_written _ _ _
    | succ i =>
      have got : ids[i]? = some id := selected
      simpa [encodeWord,show base+8*(i+1)=base+8+8*i by omega] using
        (ih (base := base+8) (bytes := writeBytes bytes base (encodeWord first)) got)

def Legal (base : Nat) (h : Header) : Prop :=
  0 < base ∧ base % 8 = 0 ∧ base+24 ≤ 2^64 ∧ h.legal ∧ h.data % 8 = 0 ∧
    disjoint base 24 h.data (8*h.capacity)

instance (base : Nat) (h : Header) : Decidable (Legal base h) := by
  unfold Legal disjoint
  infer_instance

def write (s : State) (base : Nat) (h : Header) (data : List Byte) : State :=
  ⟨writeBytes (VecHeader14.write s.bytes base h) h.data data,s.owners⟩

def Outside (base : Nat) (h : Header) (p : Nat) : Prop :=
  (p < base ∨ base+24 ≤ p) ∧ (p < h.data ∨ h.data+8*h.capacity ≤ p)

theorem frame {s : State} {base p : Nat} {h : Header} {data : List Byte}
    (fit : data.length ≤ 8*h.capacity) (outside : Outside base h p) :
    (write s base h data).bytes p = s.bytes p := by
  change writeBytes (VecHeader14.write s.bytes base h) h.data data p = s.bytes p
  rw [MirIntervalBytes14.write_noninterference _ _ _ _ (by have e := outside.2; omega)]
  exact VecHeader14.write_outside _ _ _ _ outside.1

theorem header_exact {s : State} {base : Nat} {h : Header} {data : List Byte}
    (legal : Legal base h) (fit : data.length ≤ 8*h.capacity) :
    VecHeader14.read (write s base h data).bytes base = some h := by
  obtain ⟨positive,aligned,bound,shape,_,apart⟩ := legal
  let hdr := VecHeader14.write s.bytes base h
  have range : disjoint h.data data.length base 24 := by
    unfold disjoint at *
    omega
  have same : SameBytes hdr (write s base h data).bytes base 24 :=
    NativeUseSearchMemory14.write_frame range
  exact same.read_header.trans (VecHeader14.read_write _ _ _ positive aligned bound shape)

def publish (s : State) (base data capacity : Nat) (ids : List Nat) : Option State := do
  let h : Header := ⟨capacity,data,ids.length⟩
  guard (Legal base h ∧ ids.all (fun id => decide (id < 2^64)))
  return write s base h (pack ids)

theorem publish_exact {s : State} {base data capacity : Nat} {ids : List Nat}
    (legal : Legal base ⟨capacity,data,ids.length⟩)
    (width : ∀ id ∈ ids, id < 2^64) :
    ∃ next, publish s base data capacity ids = some next ∧ SubsetAt next base ids ∧
      next.owners = s.owners ∧
      ∀ p, Outside base ⟨capacity,data,ids.length⟩ p → next.bytes p = s.bytes p := by
  let h : Header := ⟨capacity,data,ids.length⟩
  have bounded : ids.all (fun id => decide (id < 2^64)) = true := by
    simpa only [List.all_eq_true,decide_eq_true_eq] using width
  have fit : (pack ids).length ≤ 8*h.capacity := by
    rw [pack_size]
    exact Nat.mul_le_mul_left _ legal.2.2.2.1.1
  refine ⟨write s base h (pack ids),by
    simp only [publish,h,legal,bounded,and_self,guard,ite_eq_left trivial]
    rfl,?_,rfl,
    fun _ outside => frame fit outside⟩
  refine ⟨⟨h,header_exact legal fit,legal.2.2.2.2.1,rfl,?_⟩⟩
  intro i id selected
  exact ⟨packed_word selected,width id (List.mem_of_getElem? selected)⟩

theorem publish_header {s t : State} {base data capacity : Nat} {ids : List Nat}
    (ran : publish s base data capacity ids = some t) :
    VecHeader14.read t.bytes base = some ⟨capacity,data,ids.length⟩ := by
  unfold publish at ran
  obtain ⟨_,ok,rest⟩ := Option.bind_eq_some_iff.mp ran
  have accepted : Legal base ⟨capacity,data,ids.length⟩ ∧
      ids.all (fun id => decide (id < 2^64)) = true := by
    simpa [guard] using ok
  cases rest
  exact header_exact accepted.1 (by rw [pack_size]; exact Nat.mul_le_mul_left _ accepted.1.2.2.2.1.1)

def clone (s : State) (source target data : Nat) : Option State := do
  let h ← VecHeader14.read s.bytes source
  guard (h.data % 8 = 0)
  let bytes ← readBytes s.bytes h.data (8*h.len)
  let next : Header := ⟨h.len,data,h.len⟩
  guard (Legal target next)
  return write s target next bytes

theorem clone_exact {s : State} {source target data : Nat} {ids : List Nat}
    (held : SubsetAt s source ids)
    (legal : Legal target ⟨ids.length,data,ids.length⟩) :
    ∃ next, clone s source target data = some next ∧ SubsetAt next target ids ∧
      next.owners = s.owners ∧
      ∀ p, Outside target ⟨ids.length,data,ids.length⟩ p → next.bytes p = s.bytes p := by
  obtain ⟨h,loaded,aligned,size,items⟩ := held.words
  have copied : readBytes s.bytes h.data (8*h.len) = some (pack ids) := by
    rw [size]
    exact payload (fun i id selected => (items i id selected).1)
  let dest : Header := ⟨ids.length,data,ids.length⟩
  have image := copied
  rw [size] at image
  have fit : (pack ids).length ≤ 8*dest.capacity := by simp [pack_size,dest]
  refine ⟨write s target dest (pack ids),
    by simp [clone,loaded,aligned,image,size,legal,guard,dest],?_,rfl,
    fun _ away => frame fit away⟩
  refine ⟨⟨dest,header_exact legal fit,legal.2.2.2.2.1,rfl,?_⟩⟩
  intro i id selected
  have inside : 8*i+8 ≤ 8*h.len := by
    have index := (List.getElem?_eq_some_iff.mp selected).1
    omega
  obtain ⟨word,within⟩ := items i id selected
  exact ⟨(copied_read (dst := VecHeader14.write s.bytes target dest) copied inside).trans word,within⟩

theorem clone_header {s t : State} {source target data : Nat} {ids : List Nat}
    (held : SubsetAt s source ids) (ran : clone s source target data = some t) :
    VecHeader14.read t.bytes target = some ⟨ids.length,data,ids.length⟩ := by
  obtain ⟨h,loaded,aligned,size,items⟩ := held.words
  have copied : readBytes s.bytes h.data (8*h.len) = some (pack ids) := by
    rw [size]
    exact payload (fun i id selected => (items i id selected).1)
  rw [size] at copied
  have framed : Legal target ⟨ids.length,data,ids.length⟩ ∧
      write s target ⟨ids.length,data,ids.length⟩ (pack ids) = t := by
    by_cases legal : Legal target ⟨ids.length,data,ids.length⟩
    · exact ⟨legal,by simpa [clone,loaded,aligned,copied,size,guard,legal] using ran⟩
    · simp [clone,loaded,aligned,copied,size,guard,legal] at ran
  rw [← framed.2]
  exact header_exact framed.1 (by simp [pack_size])

theorem clone_retains_source {s t : State} {source target data : Nat} {ids : List Nat}
    (held : SubsetAt s source ids) (legal : Legal target ⟨ids.length,data,ids.length⟩)
    (ran : clone s source target data = some t)
    (separate : ∀ p, SubsetByte s source p → Outside target ⟨ids.length,data,ids.length⟩ p) :
    SubsetAt t source ids ∧ SubsetAt t target ids := by
  obtain ⟨next,ran',copy,_,frame⟩ := clone_exact held legal
  cases Option.some.inj (ran.symm.trans ran')
  exact ⟨NativeUseSearchKey14.subset_frame held (fun p live => frame p (separate p live)),copy⟩

end RegexRel.SourceMatch.Trust.NativeUseSearchKeyStore14
