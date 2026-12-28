module

public import RegexRel.SourceMatch.Trust.NativeUseSearchQueueStore14

/-! A spare-capacity `VecDeque::push_back` writes the previously
unoccupied ring slot, then updates the length on the same heap. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchQueuePush14

open NativeUseSearchQueue14 (Layout Descriptor At WordAt Legal)
open NativeUseSearchQueueStore14 (headAddress lenAddress Writable slot_inside word_frame)
open MirIntervalBytes14 (Heap writeBytes)
open NativeNormalize14 (disjoint)

def Room (l : Layout) (q : Descriptor) : Prop :=
  q.len < q.capacity ∧ q.head < q.capacity ∧ Writable l q ∧
    disjoint (l.base+l.dataOffset) 8 q.data (8*q.capacity) ∧
    disjoint (l.base+l.capOffset) 8 q.data (8*q.capacity)

instance (l : Layout) (q : Descriptor) : Decidable (Room l q) := by
  unfold Room
  infer_instance

def extended (q : Descriptor) : Descriptor := {q with len := q.len+1}

def publish (bytes : Heap) (l : Layout) (q : Descriptor) (node : Nat) : Heap :=
  writeBytes (writeBytes bytes (q.position q.len) (VecHeader14.encodeWord node))
    (lenAddress l) (VecHeader14.encodeWord (q.len+1))

def push (bytes : Heap) (l : Layout) (node : Nat) : Option (Descriptor × Heap) := do
  let q ← NativeUseSearchQueue14.read bytes l
  guard (Room l q ∧ node < 2^64)
  return (extended q,publish bytes l q node)

theorem layout64_room {base : Nat} {q : Descriptor}
    (aligned : base % 8 = 0) (fits : base+32 ≤ 2^64)
    (apart : disjoint base 32 q.data (8*q.capacity))
    (cap : q.len < q.capacity) (head : q.head < q.capacity) :
    Room (NativeUseSearchQueueStore14.layout64 base) q := by
  refine ⟨cap,head,NativeUseSearchQueueStore14.layout64_writable aligned fits apart,?_,?_⟩
  all_goals
    simp only [NativeUseSearchQueueStore14.layout64,Nat.add_zero]
    unfold disjoint at apart ⊢
    omega

theorem frames {bytes : Heap} {l : Layout} {q : Descriptor} {node p : Nat}
    (data : p < q.position q.len ∨ q.position q.len+8 ≤ p)
    (len : p < lenAddress l ∨ lenAddress l+8 ≤ p) :
    publish bytes l q node p = bytes p := by
  unfold publish
  rw [MirIntervalBytes14.write_noninterference _ _ _ _ (by simpa [VecHeader14.encodeWord] using len)]
  exact MirIntervalBytes14.write_noninterference _ _ _ _ (by simpa [VecHeader14.encodeWord] using data)

theorem separate_positions {q : Descriptor} {i j : Nat}
    (left : i < q.capacity) (right : j < q.capacity) (distinct : i ≠ j) :
    disjoint (q.position i) 8 (q.position j) 8 := by
  have different : (q.head+i)%q.capacity ≠ (q.head+j)%q.capacity := by
    intro same
    rw [Nat.add_mod_eq_ite,Nat.add_mod_eq_ite,Nat.mod_eq_of_lt left,Nat.mod_eq_of_lt right] at same
    by_cases wi : q.capacity ≤ q.head % q.capacity + i <;>
      by_cases wj : q.capacity ≤ q.head % q.capacity + j <;> simp only [wi,wj,ite_true,ite_false] at same <;> omega
  unfold disjoint NativeUseSearchQueue14.Descriptor.position
  omega

theorem outside_range {a b width p : Nat} (apart : disjoint a 8 b width)
    (first : b ≤ p) (last : p < b+width) : p < a ∨ a+8 ≤ p := by
  unfold disjoint at apart
  omega

theorem outside_old_word {q : Descriptor} {address p : Nat}
    (cap : 0 < q.capacity) (apart : disjoint address 8 q.data (8*q.capacity))
    (first : address ≤ p) (last : p < address+8) :
    p < q.position q.len ∨ q.position q.len+8 ≤ p := by
  obtain ⟨lo,hi⟩ := slot_inside cap q.len
  unfold disjoint at apart
  omega

theorem push_some {bytes l q pending} (held : At bytes l q pending)
    {node : Nat} (space : Room l q) (value : node < 2^64) :
    push bytes l node = some (extended q,publish bytes l q node) ∧
    At (publish bytes l q node) l (extended q) (pending ++ [node]) := by
  have ⟨short,_,writable,bufferData,bufferCap⟩ := space
  have ⟨_,_,_,_,headLen,_,_,lenData,lenCap,headBuffer,lenBuffer⟩ := writable
  have cap : 0 < q.capacity := Nat.zero_lt_of_lt short
  have newLen : q.len+1 < 2^64 := (Nat.succ_le_of_lt short).trans_lt held.capacity.within
  have lenWritten : WordAt (publish bytes l q node) (lenAddress l) (q.len+1) :=
    ⟨MirIntervalBytes14.read_written _ _ _,newLen⟩
  have length : (extended q).len = (pending++[node]).length := by
    simp [extended,held.length]
  have legal : Legal (extended q) :=
    ⟨Nat.succ_le_of_lt short,held.legal.2.1,held.legal.2.2.1,fun _ => space.2.1⟩
  change node < 18446744073709551616 at value
  refine ⟨by simp [push,NativeUseSearchQueue14.read_exact held,guard,space,value],
    ⟨?_,?_,?_,lenWritten,legal,length,?_⟩⟩
  · exact word_frame held.data (fun _ lo hi =>
      frames (outside_old_word cap bufferData lo hi) (outside_range lenData lo hi))
  · exact word_frame held.capacity (fun _ lo hi =>
      frames (outside_old_word cap bufferCap lo hi) (outside_range lenCap lo hi))
  · exact word_frame held.head (fun p lo hi =>
      frames (outside_old_word cap headBuffer lo hi) (by
        change headAddress l ≤ p at lo
        change p < headAddress l+8 at hi
        unfold disjoint at headLen
        omega))
  · intro i item selected
    change WordAt (publish bytes l q node) (q.position i) item
    by_cases earlier : i < pending.length
    · have slot : i < q.len := held.length.symm ▸ earlier
      rw [List.getElem?_append_left earlier] at selected
      have apart := separate_positions short (slot.trans short) (Nat.ne_of_gt slot)
      have ⟨lo,hi⟩ := slot_inside cap i
      exact word_frame (held.entries i item selected) (fun _ first last =>
        frames (outside_range apart first last) (outside_range lenBuffer (lo.trans first) (last.trans_le hi)))
    · have found : i = q.len := by
        have enough := (List.getElem?_eq_some_iff.mp selected).1
        simp only [List.length_append,List.length_singleton,← held.length] at enough earlier
        omega
      subst i
      have same : item = node := by
        rwa [held.length,List.getElem?_append_right (by omega),Nat.sub_self,List.getElem?_cons_zero,
          Option.some.injEq,eq_comm] at selected
      subst item
      have word : WordAt (writeBytes bytes (q.position q.len) (VecHeader14.encodeWord node))
          (q.position q.len) node := ⟨MirIntervalBytes14.read_written _ _ _,value⟩
      have ⟨lo,hi⟩ := slot_inside cap q.len
      apply word_frame word
      intro p a b
      apply MirIntervalBytes14.write_noninterference
      change p < lenAddress l ∨ lenAddress l+8 ≤ p
      exact outside_range lenBuffer (lo.trans a) (b.trans_le hi)

end RegexRel.SourceMatch.Trust.NativeUseSearchQueuePush14
