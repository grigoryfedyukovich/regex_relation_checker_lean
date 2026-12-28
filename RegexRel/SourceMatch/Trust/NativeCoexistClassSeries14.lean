module

public import RegexRel.SourceMatch.Trust.NativeCoexistClassMembers14
public import RegexRel.SourceMatch.Trust.NativeClassSurvivors14

/-! Start the accumulator outside the caller's complete arena and carry
its suffix location through every admitted class member. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCoexistClassSeries14

open NativeCoexist14 (Keeps)
open NativeCoexistClassSuffix14 (Owner)
open NativeClassReplay14 (Caller Image Ready)
open NativeDomainOwners14 (State)
open NativeClassStep14 (Valid)
open NativeClassJournal14 (Op)
open NativeClassSpace14 (bound ordered)
open NativeSuffix14 (nextIndex endAddress)

structure Through (cut : Nat) (before : State) (w : NativeClassStep14.Machine) : Prop where
  bytes : Keeps cut before.bytes w.heap.bytes
  owner : Owner cut w.heap.owners w.owner
  enclosed : cut ≤ w.limit

theorem Through.next {cut before w next} (start : Through cut before w)
    (step : Through cut w.heap next) : Through cut before next :=
  ⟨start.bytes.trans step.bytes,step.owner,step.enclosed⟩

theorem journal {raw manifest} (im : NativeClassRange14.Image raw manifest)
    {cut before cap f kept w v xs result} (m : MirPaid14.Meter) (cursor owner : Nat)
    (valid : Valid cap f kept w v) (initial : Through cut before w)
    (order : ordered xs) (space : bound w.limit v.words.length xs < 2^63)
    (ran : (NativeClassJournal14.run m cursor cap f kept xs w).output = .ok (some result)) :
    Through cut before result := by
  induction xs generalizing w v owner with
  | nil => cases ran; exact initial
  | cons x xs ih =>
    have room := NativeClassSpace14.room (old := v) m space
    have orderedX := order x (by simp)
    by_cases yes : x.cost v ≤ m.bytes
    · obtain ⟨next,t,native,step,_,valid,frontier,_,_⟩ :=
        NativeClassStep14.succeeds im cursor (owner+16) valid orderedX room yes
      have length := NativeClassSpace14.length (code := im.code) (old := v) (x := x) room.size step
      have tailSpace := NativeClassSpace14.rest (old := v)
        (next := MirPaidClassUnion14.after x.item v x.incoming t) space length
      rw [← frontier] at tailSpace
      have output := congrArg Journal.Receipt.output native
      obtain ⟨frame,active,enclosed⟩ := NativeCoexistClassMembers14.member_step im
        (w := w) (valid := by assumption) initial.owner initial.enclosed orderedX room yes output
      rw [NativeClassJournal14.run,native] at ran
      change (NativeClassJournal14.run m cursor cap f kept xs next).output = _ at ran
      exact ih (owner+19) valid (initial.next ⟨frame,active,enclosed⟩)
        (fun q member => order q (List.mem_cons_of_mem _ member)) tailSpace ran
    · obtain ⟨failed,_⟩ := NativeClassStep14.denied im cursor (owner+16) valid orderedX room
        (Nat.lt_of_not_ge yes)
      rw [NativeClassJournal14.run,failed] at ran
      contradiction

theorem replayed {raw manifest} {im : Image raw manifest} {cut : Nat}
    {a r start fuel owner seen cell m} {c : Caller} {out}
    (ready : Ready c) (enclosed : cut ≤ c.limit)
    (space : NativeClassReplay14.fits im a r start fuel owner seen cell c)
    (ran : (NativeClassReplay14.execute im a r start fuel owner seen cell m c).output = .ok (some out)) :
    Through cut c.u out.machine := by
  obtain ⟨order,_⟩ := NativeClassWalk14.factor im.parser im.sets.norm.classes.sh.esc.cls
    im.esc a r start im.sets m im.native.member.code.program fuel owner seen ⟨[],0⟩ cell
  obtain ⟨boot,started,entered,agreement⟩ := NativeClassSeries14.enter (u := c.u) im.native m start owner
    ready.frame ready.slots ready.heap ready.fence order space
  obtain ⟨bytes,active,bound⟩ := NativeCoexistClassSuffix14.boot enclosed started
  rw [NativeClassReplay14.execute,started] at ran
  dsimp only at ran
  rw [NativeClassWalk14.interleave] at ran
  rcases agreement with ⟨paid,w,v,done⟩ | ⟨_,_,_,_,_,_,_,_,_,_,failed,_⟩
  · rw [done.actual] at ran
    cases ran
    have cap : endAddress (nextIndex c.limit) 0 ≤ c.limit+32 :=
      NativeClassSpace14.allocation c.limit 0
    have startValid : Valid c.cap c.f c.kept (NativeClassSeries14.initial c.limit boot c.locals) ⟨[],0⟩ :=
      ⟨entered.loop,entered.fence,entered.physical,ready.slots⟩
    exact journal im.native.member m start owner startValid ⟨bytes,active,bound⟩ order
      ((NativeClassSpace14.mono cap (Nat.le_refl 0) _).trans_lt space) (congrArg Journal.Receipt.output done.actual)
  · rw [failed] at ran
    contradiction

end RegexRel.SourceMatch.Trust.NativeCoexistClassSeries14
