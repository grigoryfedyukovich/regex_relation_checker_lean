module

public import RegexRel.SourceMatch.Trust.NativeClassReuse14
public import RegexRel.SourceMatch.Trust.NativeClassNormal14

/-! Connect the returned class to the captured partition predicate. The
operand decoded under the real result loan is normalized by construction.
The query can also occur after a later class has returned. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassAccess14

open NativeClassReplay14 (Image Caller Ready)
open NativeClassEnd14 (ReturnedClass)
open NativeClassOutcome14 (Reached)
open NativeClassScan14 (InputCell)
open NativeClassDeliver14 (Delivered)
open NativeClassReuse14 (Held)
open NativeClassSurvivors14 (state Restored)
open NativeSharedState14 (readShared)
open NativeFrameGuard14 (LiveShared)
open NativeLoan14 (Pointer)
open MirNormalization14 (project)
open MatchRelB2MirEndpoint (Address)
open MirPaid14 (Meter)
open MirBorrow14 (Ref)
open ClassUnionStorage (ready)
open RustIntervals (test)

variable {im : Image raw manifest} {a : Address} {r : Ref} {start owner : Nat} {c : Caller} {m : Meter}
  {input : String} {mode : Alphabet} {last : InputCell} {stop : Nat} {d : Delivered}

theorem projection (valid : Ready c)
    (history : Reached im m a r start owner c input mode (.ok last stop d)) :
    ∃ rows, d.out.state.read d.result = some rows ∧ ready rows := by
  obtain ⟨head,out,v,room,success,live,_,_,_,_,post⟩ := history
  have shape := NativeClassNormal14.ready im a r start _ owner false head m c valid
    (NativeClassReserve14.fit _ _ _ _ _ _ _ _ _ room) success live.valid.read
  refine ⟨_,post.read,?_⟩
  unfold NativeAlphabetGrowthEntry14.value
  split
  · obtain ⟨b,n,_⟩ := RustCharsetAlphabet.clipped_contract mode _ shape.1 shape.2
    exact ⟨b,n⟩
  · obtain ⟨b,n,_⟩ := RustCharsetAlphabet.complement_contract mode _ shape.1 shape.2
    exact ⟨b,n⟩

def lookup (s : NativeDomainOwners14.State) (ptr : Pointer) (letter : Scalar) :=
  NativeMember14.contains s.bytes s.owners ptr.place.address ptr letter

theorem member {s : NativeDomainOwners14.State} {ptr : Pointer} {rows : List Interval}
    (active : LiveShared s.owners ptr)
    (val : (readShared s.bytes s.owners ptr).map (List.map project) = some rows)
    (normal : ready rows) (letter : Scalar) :
    (lookup s ptr letter).map Prod.fst = some (test rows letter) ∧
      ((lookup s ptr letter).map Prod.fst = some true ↔
        ∃ i, i ∈ rows ∧ i.contains letter = true) := by
  obtain ⟨_,_,replied⟩ := NativeClassReuse14.access active val letter
  rw [lookup,replied,Option.map_some]
  exact ⟨rfl,by rw [Option.some.injEq]; exact RustIntervals.test_normalized_iff _ _ normal.2⟩

theorem retained {ptr : Pointer} {next : Caller} {result : ReturnedClass}
    (valid : Ready c) (history : Reached im m a r start owner c input mode (.ok last stop d))
    (held : Held c d ptr next) (later : Restored next result) (letter : Scalar) :
    ∃ rows, d.out.state.read d.result = some rows ∧ ready rows ∧
      LiveShared (state result).owners ptr ∧
      (lookup (state result) ptr letter).map Prod.fst = some (test rows letter) ∧
      ((lookup (state result) ptr letter).map Prod.fst = some true ↔
        ∃ i, i ∈ rows ∧ i.contains letter = true) := by
  obtain ⟨rows,read,shape⟩ := projection valid history
  have present : ptr.place ∈ next.kept := by rw [held.place,held.kept]; simp
  obtain ⟨active,same⟩ := later.loans.shared present held.live
  exact ⟨rows,read,shape,active,member (s := state result) active
    (by rw [same,held.view,read]) shape letter⟩

end RegexRel.SourceMatch.Trust.NativeClassAccess14
