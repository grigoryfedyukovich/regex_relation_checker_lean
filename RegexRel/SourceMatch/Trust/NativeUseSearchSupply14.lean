module

public import RegexRel.SourceMatch.Trust.NativeUseSearchKey14
public import RegexRel.SourceMatch.Trust.NativeUseSearchQueueStore14

/-! The selected search arguments come from two independent storage
reads. The deque chooses the node ID. The `IntoIter<char>` service reads
the initialized prefix of the representative vector at its current index. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchSupply14

open MirIntervalBytes14 (Heap readBytes encode32)
open NativeDomainOwners14 (State)
open NativeUseSearchMemory14 (SameBytes)
open NativeUseSearchQueue14 (Descriptor)
open NativeUseSearchQueueStore14 (layout64 Writable)
open RustSearchMachine (Query)
open RustSearchStorage (Store Node nodeAt StoreWF)

structure Current where
  state : State
  id : Nat

def take (s : State) (queue : Nat) : Option (Option Current) := do
  let popped ← NativeUseSearchQueueStore14.pop s.bytes (layout64 queue)
  return popped.map (fun r => ⟨⟨r.bytes,s.owners⟩,r.node⟩)

structure QueueAt (s : State) (queue : Nat) (ids : List Nat) : Prop where
  ring : ∃ q, NativeUseSearchQueue14.At s.bytes (layout64 queue) q ids ∧ Writable (layout64 queue) q

theorem take_empty {s : State} {queue : Nat} (held : QueueAt s queue []) :
    take s queue = some none := by
  obtain ⟨q,ring,_⟩ := held.ring
  simp [take,NativeUseSearchQueueStore14.pop_empty ring]

theorem writable_after {q : Descriptor} {queue : Nat}
    (room : Writable (layout64 queue) q) : Writable (layout64 queue) q.after := room

theorem take_some {s : State} {queue id : Nat} {rest : List Nat}
    (held : QueueAt s queue (id::rest)) :
    ∃ current, take s queue = some (some current) ∧ current.id = id ∧
      QueueAt current.state queue rest ∧ current.state.owners = s.owners ∧
      ∀ p, NativeUseSearchQueueStore14.Outside (layout64 queue) p → current.state.bytes p = s.bytes p := by
  obtain ⟨q,ring,space⟩ := held.ring
  obtain ⟨ran,next⟩ := NativeUseSearchQueueStore14.pop_some ring space
  exact ⟨⟨⟨NativeUseSearchQueueStore14.store s.bytes (layout64 queue) q.after,s.owners⟩,id⟩,
    by simp [take,ran],rfl,⟨⟨_,next,writable_after space⟩⟩,rfl,
    fun _ away => NativeUseSearchQueueStore14.store_frame away⟩

/-- The queue invariant makes indexing the node vector legal. The
    unrelated bytes of the selected key remain available after the pop. -/
theorem take_current {query : Query} {s : State} {queue table id : Nat} {rest : List Nat}
    {store : Store query} {reserve : RustSearchStorage.Reserve}
    (pending : store.queue = id::rest) (wf : StoreWF reserve store none)
    (held : QueueAt s queue store.queue) (nodes : NativeUseSearchKey14.TableAt s table store)
    (separate : ∀ p, NativeUseSearchKey14.TableByte query s table p →
      NativeUseSearchQueueStore14.Outside (layout64 queue) p) :
    ∃ current node, take s queue = some (some current) ∧ current.id = id ∧
      nodeAt store id = some node ∧
      NativeUseSearchKey14.TableAt current.state table store ∧
      NativeUseSearchKey14.fromNode query current.state table current.id = some node.key ∧
      QueueAt current.state queue rest ∧ current.state.owners = s.owners ∧
      ∀ p, NativeUseSearchQueueStore14.Outside (layout64 queue) p → current.state.bytes p = s.bytes p := by
  have inside : id < store.nodes.length := wf.queued id (by simp [pending])
  have picked : nodeAt store id = some store.nodes[id] := List.getElem?_eq_getElem inside
  obtain ⟨current,ran,isId,next,owners,frame⟩ := take_some (pending ▸ held)
  have still := NativeUseSearchKey14.table_frame nodes (fun p occurs => frame p (separate p occurs))
  exact ⟨current,_,ran,isId,picked,still,isId.symm ▸ NativeUseSearchKey14.from_node still picked,
    next,owners,frame⟩

def scalar (bytes : Heap) (address : Nat) : Option Scalar :=
  (NativeReceiverBytesLayout14.readScalar bytes address).map RustDebugChar.ofChar

theorem scalar_exact {bytes : Heap} {address : Nat} {letter : Scalar}
    (loaded : readBytes bytes address 4 = some (encode32 (MirInterval14.scalarWord letter))) :
    scalar bytes address = some letter := by
  have eq : MirInterval14.scalarWord letter =
      NativeReceiverBytesLayout14.scalarWord (RustDebugChar.toChar letter) := Fin.ext rfl
  rw [eq] at loaded
  simp [scalar,NativeReceiverBytesLayout14.readScalar_exact _ _ _ loaded]

def next (s : State) (vec cursor : Nat) : Option (Option (Scalar × Nat)) := do
  let h ← VecHeader14.read s.bytes vec
  if cursor < h.len then
    let letter ← scalar s.bytes (h.data+4*cursor)
    return some (letter,cursor+1)
  else if cursor = h.len then return none
  else none

structure LettersAt (s : State) (vec : Nat) (letters : List Scalar) : Prop where
  image : ∃ h, VecHeader14.read s.bytes vec = some h ∧ h.len = letters.length ∧
    ∀ i letter, letters[i]? = some letter →
      readBytes s.bytes (h.data+4*i) 4 = some (encode32 (MirInterval14.scalarWord letter))

theorem next_exact {s : State} {vec : Nat} {letters : List Scalar} (held : LettersAt s vec letters)
    (cursor : Nat) :
    next s vec cursor =
      if cursor ≤ letters.length then some (letters[cursor]?.map (fun c => (c,cursor+1))) else none := by
  obtain ⟨h,loaded,size,payload⟩ := held.image
  cases found : letters[cursor]? with
  | none =>
    have beyond := (List.getElem?_eq_none_iff.mp found)
    by_cases atEnd : cursor = letters.length
    · simp [next,loaded,size,atEnd]
    · have tooFar : ¬cursor ≤ letters.length := by omega
      simp [next,loaded,size,atEnd,tooFar,Nat.not_lt_of_ge beyond]
  | some c =>
    have within := (List.getElem?_eq_some_iff.mp found).1
    simp [next,loaded,size,within,within.le,scalar_exact (payload cursor c found)]

def LetterByte (s : State) (vec p : Nat) : Prop :=
  (vec ≤ p ∧ p < vec+24) ∨
    ∃ h, VecHeader14.read s.bytes vec = some h ∧ h.data ≤ p ∧ p < h.data+4*h.len

theorem letters_frame {s t : State} {vec : Nat} {letters : List Scalar}
    (held : LettersAt s vec letters)
    (same : ∀ p, LetterByte s vec p → t.bytes p = s.bytes p) :
    LettersAt t vec letters := by
  obtain ⟨h,loaded,size,payload⟩ := held.image
  have headerSame : SameBytes s.bytes t.bytes vec 24 := fun p lo hi => same p (Or.inl ⟨lo,hi⟩)
  refine ⟨⟨h,headerSame.read_header.trans loaded,size,?_⟩⟩
  intro i letter found
  have inside : i < h.len := size.symm ▸ (List.getElem?_eq_some_iff.mp found).1
  have wordSame : SameBytes s.bytes t.bytes (h.data+4*i) 4 := by
    intro p lo hi
    exact same p (Or.inr ⟨h,loaded,by omega,by omega⟩)
  exact wordSame.read_bytes.trans (payload i letter found)

end RegexRel.SourceMatch.Trust.NativeUseSearchSupply14
