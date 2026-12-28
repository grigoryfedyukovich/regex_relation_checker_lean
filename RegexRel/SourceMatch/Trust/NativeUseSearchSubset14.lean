module

public import RegexRel.SourceMatch.Trust.NativeDomainOwners14
public import RegexRel.SourceMatch.Trust.NativeReceiverBytesLayout14

/-! Reads an initialized Vec of NFA state IDs from the shared heap. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchSubset14

open NativeDomainOwners14 (State)

def readIds (bytes : MirIntervalBytes14.Heap) : (count pos : Nat) → Option (List Nat)
  | 0, _ => some []
  | n+1, pos => do
    let id ← NativeReceiverBytesLayout14.readWord bytes pos
    let rest ← readIds bytes n (pos+8)
    return id::rest

def subset (s : State) (header : Nat) : Option (List Nat) := do
  let h ← VecHeader14.read s.bytes header
  guard (h.data % 8 == 0)
  readIds s.bytes h.len h.data

structure SubsetAt (s : State) (header : Nat) (ids : List Nat) : Prop where
  words : ∃ h, VecHeader14.read s.bytes header = some h ∧ h.data % 8 = 0 ∧ h.len = ids.length ∧
    ∀ i id, ids[i]? = some id →
      MirIntervalBytes14.readBytes s.bytes (h.data+8*i) 8 = some (VecHeader14.encodeWord id) ∧ id < 2^64

theorem readIds_exact {bytes : MirIntervalBytes14.Heap} {ids : List Nat} {pos : Nat}
    (loaded : ∀ i id, ids[i]? = some id →
      MirIntervalBytes14.readBytes bytes (pos+8*i) 8 = some (VecHeader14.encodeWord id) ∧ id < 2^64) :
    readIds bytes ids.length pos = some ids := by
  induction ids generalizing pos with
  | nil => rfl
  | cons id rest ih =>
    have first := loaded 0 id rfl
    have found : NativeReceiverBytesLayout14.readWord bytes pos = some id := by
      have word : MirIntervalBytes14.readBytes bytes pos 8 = some (VecHeader14.encodeWord id) := by
        simpa using first.1
      simp [NativeReceiverBytesLayout14.readWord,word,VecHeader14.word_roundtrip id first.2]
    have more j next (get : rest[j]? = some next) :
        MirIntervalBytes14.readBytes bytes (pos+8+8*j) 8 = some (VecHeader14.encodeWord next) ∧
          next < 2^64 := by
      have cell := loaded (j+1) next get
      rwa [show pos+8*(j+1) = pos+8+8*j by omega] at cell
    simp [readIds,found,ih more]

theorem subset_exact {s : State} {header : Nat} {ids : List Nat} (present : SubsetAt s header ids) :
    subset s header = some ids := by
  obtain ⟨h,loaded,align,length,items⟩ := present.words
  simp [subset,guard,loaded,align,length,readIds_exact items]

end RegexRel.SourceMatch.Trust.NativeUseSearchSubset14
