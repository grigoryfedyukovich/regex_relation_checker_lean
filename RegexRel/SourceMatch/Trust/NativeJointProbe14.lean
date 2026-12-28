module

public import RegexRel.SourceMatch.Trust.NativeJointEmpty14

/-! The same label on the same heap serves an arbitrary sequence of
membership tests after the transition emptiness branch. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointProbe14

open NativeDomainOwners14 (State releaseLocal)
open NativeLoan14 (Place Pointer borrow)
open NativeClassEntry14 (Owned)
open NativeMemberQuery14 (query many issued)
open NativeJointScoped14 (Back closing)
open NativeParserStore14 (Arena)
open NativeUseBorrow14 (Scoped)

def probe (s : State) (p : Place) (letters : List Scalar) : Option (List Bool × State) := do
  let (ptr,m) ← borrow s.owners p.address p .shared
  let (answers,next) ← many ptr ⟨s.bytes,m⟩ letters
  let t ← releaseLocal next ptr
  return (answers,t)

theorem tested {a : Arena} {p : Place} {rows : List Interval} (letters : List Scalar)
    (v : a.Valid) (tracked : p ∈ a.kept) (own : Owned a.u.owners p)
    (read : a.u.read p = some rows) (norm : RustIntervals.Normalized rows) :
    ∃ t, probe a.u p letters = some (letters.map (RustIntervals.test rows),t) ∧
      Back a t p ∧ t.read p = some rows ∧ Owned t.owners p ∧
      ∃ ptr m, borrow a.u.owners p.address p .shared = some (ptr,m) ∧
        NativeHistory14.Expired t.owners ptr ∧
        ∃ alloc, m.atAddress p.address = some alloc ∧
          ∀ i, i < issued rows letters →
            NativeHistory14.Expired t.owners (NativeMemberQuery14.child ptr (alloc.nextLoan+i)) := by
  obtain ⟨ptr,m,opened,place,ready,single,_,other⟩ :=
    NativeUseBorrow14.open_exact v.heap v.fence tracked own read norm
  obtain ⟨q,ran,next,effect⟩ := NativeMemberQuery14.repeated ready letters
  obtain ⟨t,released,closed⟩ := NativeMemberUse14.close next
    (NativeMemberUse14.still_single single effect)
  have back := closing v opened effect released other closed.frame closed.heap closed.fence
  obtain ⟨alloc,found,_,expired⟩ := effect.retired
  refine ⟨t,?_,back,?_,place ▸ closed.owned,ptr,m,opened,closed.retired,alloc,
    place ▸ found,fun i hi => (expired i hi).later closed.future⟩
  · simp [probe,opened,ran,released]
  · simpa [State.read,State.slot,back.regions,back.bytes] using read

end RegexRel.SourceMatch.Trust.NativeJointProbe14
