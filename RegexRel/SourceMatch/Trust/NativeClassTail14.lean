module

public import RegexRel.SourceMatch.Trust.NativeClassExit14
public import RegexRel.SourceMatch.Trust.NativeClassStepFrame14
public import RegexRel.SourceMatch.Trust.NativeClassReturn14

/-! Show the five destination locals are available when a class exits.
Only the incoming parser frame needs the vacancy certificate. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassTail14

open NativeClassReplay14 (Caller Ready Image execute plan fits)
open NativeClassScan14 (InputCell)
open NativeClassWalk14 (Returned)
open NativeClassStep14 (Valid)
open NativeClassJournal14 (run Op)
open NativeClassSpace14 (bound ordered)
open NativeClassStepFrame14 (locals)
open NativeFrame14 (Region)
open NativeLoan14 (Place)
open NativeSuffix14 (nextIndex endAddress)
open MatchRelB2MirEndpoint (Address)
open MirBorrow14 (Ref)
open MirPaid14 (Meter)
open MirPaidClassUnion14 (State)

theorem series (im : NativeClassRange14.Image raw manifest) (m : Meter) (cursor owner : Nat)
    {cap : Nat} {f : Region} {kept : List Place} {w out : NativeClassStep14.Machine}
    {v : State} {xs : List Op}
    (good : Valid cap f kept w v) (order : ordered xs)
    (space : bound w.limit v.words.length xs < 2^63)
    (normal : (run m cursor cap f kept xs w).output = .ok (some out)) :
    ∀ j, ∀ (_mem : j ∈ locals), out.stack (f.base+j) = w.stack (f.base+j) := by
  induction xs generalizing w v owner with
  | nil =>
    cases normal
    exact fun _ _ => rfl
  | cons x xs ih =>
    have room := NativeClassSpace14.room (old := v) m space
    have orderedX := order x (by simp)
    by_cases yes : x.cost v ≤ m.bytes
    · obtain ⟨next,t,native,step,_,valid,limit,_,_⟩ :=
        NativeClassStep14.succeeds im cursor (owner+16) good orderedX room yes
      have length := NativeClassSpace14.length (code := im.code) (old := v) (x := x) room.size step
      have tailSpace := NativeClassSpace14.rest (old := v)
        (next := MirPaidClassUnion14.after x.item v x.incoming t) space length
      rw [← limit] at tailSpace
      rw [run,native] at normal
      change (run m cursor cap f kept xs next).output = .ok (some out) at normal
      have after := ih (owner+19) valid (fun y h => order y (List.mem_cons_of_mem _ h)) tailSpace normal
      have same := NativeClassStepFrame14.preserved im good orderedX room yes native
      exact fun j h => (after j h).trans (same j h)
    · obtain ⟨denied,_⟩ := NativeClassStep14.denied im cursor (owner+16) good orderedX room
        (Nat.lt_of_not_ge yes)
      rw [run,denied] at normal
      contradiction

def vacant (c : Caller) : Prop :=
  ∀ j, ∀ (_mem : j ∈ locals), (c.s (c.f.base+j)).value = none

variable (im : Image raw manifest) (a : Address) (r : Ref) (start fuel owner : Nat)
  (seen : Bool) (cell : InputCell) (m : Meter) (c : Caller)

theorem stack (ready : Ready c) (space : fits im a r start fuel owner seen cell c)
    {out : Returned}
    (success : (execute im a r start fuel owner seen cell m c).output = .ok (some out)) :
    ∀ j, ∀ (_mem : j ∈ locals), out.machine.stack (c.f.base+j) = c.s (c.f.base+j) := by
  obtain ⟨ordered,_⟩ := NativeClassWalk14.factor im.parser im.sets.norm.classes.sh.esc.cls
    im.esc a r start im.sets m im.native.member.code.program fuel owner seen ⟨[],0⟩ cell
  obtain ⟨boot,ran,entered,agreement⟩ := NativeClassSeries14.enter (u := c.u) im.native m start owner
    ready.frame ready.slots ready.heap ready.fence ordered space
  rw [execute,ran] at success
  dsimp only at success
  rw [NativeClassWalk14.interleave] at success
  rcases agreement with ⟨paid,w,v,done⟩ | ⟨_,_,_,_,_,_,_,_,_,_,stop,_⟩
  · rw [done.actual] at success
    cases success
    have room : endAddress (nextIndex c.limit) 0 ≤ c.limit+32 := by
      simpa using NativeClassSpace14.allocation c.limit 0
    have initial : Valid c.cap c.f c.kept (NativeClassSeries14.initial c.limit boot c.locals) ⟨[],0⟩ :=
      ⟨entered.loop,entered.fence,entered.physical,ready.slots⟩
    have prior := series im.native.member m start owner (out := w) initial ordered
      ((NativeClassSpace14.mono room (Nat.le_refl 0) _).trans_lt space) (by rw [done.actual])
    intro j hj
    exact (prior j hj).trans (entered.locals _ (by simp [locals] at hj; omega))
  · rw [stop] at success
    contradiction

theorem locals_ready (ready : Ready c) (space : fits im a r start fuel owner seen cell c)
    (slots : vacant c) {out : Returned}
    (success : (execute im a r start fuel owner seen cell m c).output = .ok (some out)) :
    NativeClassReturn14.Locals c.cap c.f out.machine.stack out.machine.owner := by
  obtain ⟨_,⟨_,hist⟩,_⟩ := NativeClassExit14.returned im a r start fuel owner seen cell m c ready space success
  have same := stack im a r start fuel owner seen cell m c ready space success
  refine ⟨ready.frame.within,le_trans (by decide : 31 ≤ 95) ready.frame.slots,
    hist.valid.loop.idle.owner,?_⟩
  intro j hj
  rw [same j hj]
  exact slots j hj

end RegexRel.SourceMatch.Trust.NativeClassTail14
