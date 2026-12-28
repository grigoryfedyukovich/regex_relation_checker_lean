module

public import RegexRel.SourceMatch.Trust.NativeJointEdge14
public import RegexRel.SourceMatch.Trust.NativeUseScan14

/-! Transport the derived transition record into the actual membership
caller and bind the work-list effect to its decoded target. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointWorker14

open NativeDomainOwners14 (releaseLocal)
open NativeLoan14 (borrow)
open NativeJointEdge14 (Installed Linked edge)
open NativeJointScoped14 (Back replace closing)
open NativeJointCursor14 (Active)
open NativeJointLabel14 (Label)
open NativeMemberQuery14 (query)
open NativeUseAdvance14 (FrameReady At Value visit enter expected consumed)
open NativeVecPayStore14 (State withArena)
open NativeFrame14 (Stack)
open RustNfaClosure (Worklist)

def scalarFrame (base : Nat) (letter : Scalar) : Stack Value := fun k =>
  if k = base+3 then .initialized (.scalar letter) else .vacant

def frame (base : Nat) (letter : Scalar) (addr : Nat) :=
  enter base (scalarFrame base letter) (NativeUseAdvance14.Cursor.next ⟨addr,0,1⟩).1

theorem ready {base cap : Nat} (letter : Scalar) (addr : Nat) (room : base+37 ≤ cap) :
    FrameReady base cap (frame base letter addr) letter ∧
    frame base letter addr (base+20) = .initialized (.yielded (some addr)) := by
  have initial : FrameReady base cap (scalarFrame base letter) letter :=
    ⟨room,by simp [scalarFrame],by simp [scalarFrame,NativeFrame14.Cell.value],
      by simp [scalarFrame,NativeFrame14.Cell.value],by simp [scalarFrame,NativeFrame14.Cell.value]⟩
  exact ⟨initial.enter _,by simp [frame,enter,NativeUseAdvance14.Cursor.next,
    NativeUseAdvance14.put,NativeFrame14.setCell]⟩

theorem closed {a : NativeParserStore14.Arena} {addr p e ptr m c checked t}
    (v : a.Valid) (atEdge : At a.u a.kept addr p e)
    (opened : borrow a.u.owners p.address p .shared = some (ptr,m))
    (ran : query ⟨a.u.bytes,m⟩ ptr c = some (RustNfaStep.labelMatches c e,checked))
    (endLoan : releaseLocal checked ptr = some t) :
    Back a t p := by
  obtain ⟨q,u,start,_,pre,single,_,other⟩ :=
    NativeUseBorrow14.open_exact v.heap v.fence atEdge.tracked atEdge.owner
      atEdge.bytes atEdge.normalized
  cases Option.some.inj (opened.symm.trans start)
  obtain ⟨mid,actual,next,effect⟩ := NativeMemberQuery14.one pre c
  cases Option.some.inj (ran.symm.trans actual)
  obtain ⟨last,finish,done⟩ := NativeMemberUse14.close next
    (NativeMemberUse14.still_single single effect)
  cases Option.some.inj (endLoan.symm.trans finish)
  exact closing v opened effect endLoan other done.frame done.heap done.fence

def run (plan : AdvancePlan) (base cap slots addr : Nat) (z : Installed)
    (letter : Scalar) (work : Worklist) :=
  visit plan base cap slots z.parts.arena.u (frame base letter addr) work

theorem reached {image : List String} (cert : AdvanceCertificate image)
    {s xs c loans gen x rows norm dst addr o z} {base cap : Nat}
    (link : Linked s xs c loans gen x rows norm dst addr o z)
    (room : base+37 ≤ cap) (slots : Nat) (letter : Scalar) (work : Worklist) :
    ∃ t, run cert.plan base cap slots addr z letter work =
      (expected slots letter (edge rows norm dst) work).map (fun next =>
        ⟨consumed base (frame base letter addr) addr,t,
          if RustIntervals.test rows letter then 16 else 12,next⟩) ∧
      Back z.parts.arena t z.slot ∧
      Active (withArena z.parts (replace z.parts.arena t)) xs c loans gen ∧
      Label (replace z.parts.arena t) x rows ∧
      At t z.parts.arena.kept addr z.slot (edge rows norm dst) := by
  obtain ⟨prepared,item⟩ := ready letter addr room
  have v := link.active.shared.storage.census
  obtain ⟨ptr,m,checked,t,opened,ran,endLoan,post,visited⟩ :=
    NativeUseAdvance14.visit_exact (slots := slots) cert v.heap v.fence link.worker prepared work item
  have back := closed v link.worker opened ran endLoan
  exact ⟨t,visited,back,back.active link.active,⟨link.original.resident,
    post.restored.unborrowed _ link.original.owner,
    (post.restored.reads _).trans link.original.value,norm⟩,link.worker.later post.restored⟩

end RegexRel.SourceMatch.Trust.NativeJointWorker14
