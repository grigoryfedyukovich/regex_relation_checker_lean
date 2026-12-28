module

public import RegexRel.SourceMatch.Trust.NativeAtomClass14

/-! The high-water mark of a returned expression is a concrete field
of the executed machine. Bound it by the input allowance so a subsequent
caller does not need another independent space assumption. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassLimit14

open NativeClassReserve14 (quick total reserve high room fit series)
open NativeClassOutcome14 (normal)
open NativeClassDeliver14 (Delivered mark)
open NativeClassGates14 (index)
open NativeClassReplay14 (Caller Ready Image execute plan fits)
open NativeClassScan14 (InputCell)
open NativeClassWalk14 (Returned Physical)
open NativeClassStep14 (Valid)
open NativeClassJournal14 (run Op)
open NativeClassSpace14 (bound ordered)
open NativeFrame14 (Region)
open NativeLoan14 (Place)
open NativeSuffix14 (nextIndex endAddress)
open MatchRelB2MirEndpoint (Address)
open MirBorrow14 (Ref)
open MirPaid14 (Meter)
open MirPaidClassUnion14 (State)


theorem gate {m : Meter} {cursor start close : Nat} {c : Caller} {w : Physical}
    {mode : Alphabet} {clip : Bool} {d : Delivered} {v : State}
    (rd : NativeClassCost14.physical w.heap.bytes w.heap.owners w.owner = some v)
    (success : (NativeClassGates14.run m cursor c w start close mode clip).output = .ok (some d)) :
    d.limit = mark clip mode v.words (index w mode) := by
  unfold NativeClassGates14.run at success
  obtain ⟨args,_,binary⟩ := normal success
  simp only [NativeClassGates14.binary,rd] at binary
  split at binary
  · cases binary
  · obtain ⟨g,_,ret⟩ := normal binary
    unfold NativeClassGates14.release at ret
    split at ret
    · cases ret
    · generalize MirPaidClassPublish14.endTrace _ _ _ = cuts at ret
      cases first : cuts.find? m.fails with
      | some cut =>
        rw [Journal.stopped _ _ _ cut first] at ret
        contradiction
      | none =>
        rw [Journal.admitted _ _ _ first] at ret
        change Except.ok (NativeClassGates14.consume _ _ _ _ _ _ _ _ _ _) = Except.ok (some d) at ret
        have h := Except.ok.inj ret
        unfold NativeClassGates14.consume at h
        obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp next
        cases done
        rfl

theorem monotone {x y : Nat} (le : x ≤ y) (fuel : Nat) : quick x fuel ≤ quick y fuel := by
  unfold quick NativeClassBound14.extent
  omega

theorem expands (x fuel : Nat) : x ≤ quick x fuel := by
  unfold quick NativeClassBound14.extent
  omega

variable (im : Image raw manifest) (a : Address) (r : Ref) (start fuel owner : Nat)
  (seen : Bool) (cell : InputCell) (m : Meter) (c : Caller)

theorem bounds (ready : Ready c) (budget : quick c.limit fuel < 2^63)
    {out : Returned} {v : State}
    (success : (execute im a r start fuel owner seen cell m c).output = .ok (some out))
    (rd : NativeClassCost14.physical out.machine.heap.bytes out.machine.heap.owners out.machine.owner = some v)
    (mode : Alphabet) (clip : Bool) :
    mark clip mode v.words (index out.machine mode) ≤ quick c.limit fuel := by
  have space := NativeClassReserve14.sufficient im a r start fuel owner seen cell c budget
  obtain ⟨num,sizes⟩ := NativeClassBound14.scanned im.parser im.sets.norm.classes.sh.esc.cls im.esc
    im.sets a r start fuel owner seen cell
  have first := NativeClassBound14.reserve (c.limit+32) 0 _ _ num sizes
  have second := NativeClassReserve14.sum _ sizes
  have space' := fit im a r start fuel owner seen cell c space
  obtain ⟨order,_⟩ := NativeClassWalk14.factor im.parser im.sets.norm.classes.sh.esc.cls
    im.esc a r start im.sets m im.native.member.code.program fuel owner seen ⟨[],0⟩ cell
  obtain ⟨boot,ran,entered,agreement⟩ := NativeClassSeries14.enter (u := c.u) im.native m start owner
    ready.frame ready.slots ready.heap ready.fence order space'
  rw [execute,ran] at success
  dsimp only at success
  rw [NativeClassWalk14.interleave] at success
  rcases agreement with ⟨paid,w,state,done⟩ | ⟨_,_,_,_,_,_,_,_,_,_,stop,_⟩
  · rw [done.actual] at success
    cases success
    have initialSpace : endAddress (nextIndex c.limit) 0 ≤ c.limit+32 := by
      simpa using NativeClassSpace14.allocation c.limit 0
    have initial : Valid c.cap c.f c.kept (NativeClassSeries14.initial c.limit boot c.locals) ⟨[],0⟩ :=
      ⟨entered.loop,entered.fence,entered.physical,ready.slots⟩
    have growth := NativeClassSpace14.mono initialSpace (Nat.le_refl 0)
      (plan im a r start fuel owner seen cell).ops
    obtain ⟨last,count⟩ := series im.native.member m start owner (out := w) initial order
      (growth.trans_lt space') (by rw [done.actual]) rd
    have endLimit := last.trans growth
    simp only [List.length_nil,Nat.zero_add] at count
    apply (high w v mode clip).trans
    unfold quick
    unfold plan at endLimit
    omega
  · rw [stop] at success
    contradiction

end RegexRel.SourceMatch.Trust.NativeClassLimit14
