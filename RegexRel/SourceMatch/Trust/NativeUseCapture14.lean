module

public import RegexRel.SourceMatch.Trust.NativeUsePredicate14
public import RegexRel.SourceMatch.Trust.NativeJointGraphHeap14

/-! The candidate scalar occupies four fresh bytes only for the duration
of Iterator::any. Erasing the local restores the old byte heap, while the
registry retains all loan generations produced by the callbacks. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseCapture14

open NativeParserStore14 (Arena)
open NativeDomainOwners14 (State)
open NativeUseBorrow14 (Restored)
open NativeUseBoundary14 (Labels)
open NativeJointGraphHeap14 (alter refresh)
open NativeNormalize14 (registered)
open NativeLoan14 (Place)
open NativeSuffix14 (header nextIndex nextIndex_above)
open NativeReceiverBytesLayout14 (scalarWord)
open MirIntervalBytes14 (encode32 readBytes writeBytes)
open RustDebugChar (toChar ofChar)

def address (a : Arena) := header (nextIndex a.limit)

def stage (a : Arena) (c : Char) : Arena :=
  alter a (writeBytes a.u.bytes (address a) (encode32 (scalarWord c))) (address a+4)

theorem installed {a : Arena} (v : a.Valid) (c : Char) :
    (stage a c).Valid ∧
    (∀ p ∈ a.kept, (stage a c).u.read p = a.u.read p) ∧
    readBytes (stage a c).u.bytes (address a) 4 = some (encode32 (scalarWord c)) := by
  have hi : a.limit ≤ address a := nextIndex_above _
  have width : (encode32 (scalarWord c)).length = 4 := rfl
  obtain ⟨valid,kept⟩ := refresh (a := a) (tip := address a+4)
    (bytes := writeBytes a.u.bytes (address a) (encode32 (scalarWord c))) v
    (by omega) (fun j high => MirIntervalBytes14.write_noninterference _ _ _ _ (.inr (by omega)))
    (fun p mem r reg j atByte => MirIntervalBytes14.write_noninterference _ _ _ _ (.inl (by
      by_contra after
      exact v.fence.outside (q := j) p mem r reg (by omega) atByte)))
  exact ⟨valid,kept,MirIntervalBytes14.read_written _ _ (encode32 (scalarWord c))⟩

theorem marked {a : Arena} {ps xs} (v : a.Valid) (ls : Labels a ps xs) (c : Char) :
    Labels (stage a c) ps xs := by
  have same := (installed v c).2.1
  induction ls with
  | nil => exact .nil
  | cons h _ ih =>
    exact .cons ⟨h.member,h.owned,(same _ h.member).trans h.loaded,h.normalized,h.fits⟩ ih

theorem absent {a : Arena} (v : a.Valid) {p : Place} (miss : p ∉ a.kept) :
    registered a.u.owners p = none := by
  cases reg : registered a.u.owners p with
  | none => rfl
  | some r =>
    obtain ⟨alloc,located,_⟩ := NativeHeapGuard14.locate_registered reg
    obtain ⟨found,id⟩ := NativeLoan14.locate_sound located
    exact False.elim (miss (id ▸ v.exact.slot found))

theorem restore {a : Arena} {t : State} {c : Char} (v : a.Valid)
    (post : Restored (stage a c).u t a.kept (address a+4)) :
    Restored a.u ⟨a.u.bytes,t.owners⟩ a.kept a.limit := by
  have valid := (installed v c).1
  have carried := NativeJointRestore14.carries (a := stage a c) valid post
  have reg (p : Place) : registered t.owners p = registered a.u.owners p := by
    by_cases mem : p ∈ a.kept
    · exact NativeJointRestore14.region (a := stage a c) valid post p mem
    · exact (absent carried.valid mem).trans (absent v mem).symm
  have heap := NativeHeapGuard14.preserve (out := a.u.bytes) v.heap post.heap.registry
    (fun p _ => reg p) (fun _ _ _ _ _ _ => rfl)
  have memory (q : Nat) (high : a.limit ≤ q) : t.owners.atAddress q = none := by
    apply carried.valid.missing
    intro listed
    obtain ⟨p,mem,eq⟩ := List.mem_map.mp listed
    obtain ⟨r,_,whereAt,_⟩ := v.heap.live p mem
    have bound := (v.fence.bounds p mem r whereAt).1
    omega
  refine ⟨rfl,post.counter,post.future,heap,
    ⟨memory,v.fence.bytes,fun p mem r held => v.fence.bounds p mem r ((reg p).symm.trans held)⟩,
    fun q => ?_,post.unborrowed,fun ptr live => ?_⟩
  · simp [State.read,State.slot,reg]
  · have alive := (post.otherLoans ptr live).1
    refine ⟨alive,?_⟩
    rw [NativeSharedState14.readShared_eq alive,NativeSharedState14.readShared_eq live]
    simp [NativeNormalize14.read,reg]

def test (a : Arena) (ps : List Place) (letter : Scalar) : Option (Bool × State) := do
  guard (address a+4 ≤ 2^64)
  let (bit,t) ← NativeUsePredicate14.any (address a) ps (stage a (toChar letter)).u
  return (bit,⟨a.u.bytes,t.owners⟩)

theorem test_exact {a : Arena} {ps xs} (v : a.Valid) (ls : Labels a ps xs)
    (space : address a+4 ≤ 2^64) (letter : Scalar) :
    ∃ t, test a ps letter = some (xs.any (fun x => RustIntervals.test x.val letter),t) ∧
      Restored a.u t a.kept a.limit := by
  obtain ⟨valid,_,loaded⟩ := installed v (toChar letter)
  obtain ⟨t,ran,post⟩ := NativeUsePredicate14.tested valid (marked v ls _) loaded
  rw [RustDebugChar.ofChar_toChar] at ran
  exact ⟨_,by simp only [test,guard,ite_eq_left space]; simp [ran],restore (c := toChar letter) v post⟩

end RegexRel.SourceMatch.Trust.NativeUseCapture14
