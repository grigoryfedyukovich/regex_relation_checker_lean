module

public import RegexRel.SourceMatch.Trust.NativeClassKept14
public import RegexRel.SourceMatch.Trust.NativeClassOutcome14

/-! An unrelated caller loan can stay live across the whole class,
including either normal exit. The conclusion identifies the complete
allocation entry and the native words at every tracked place. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassSurvivors14

open NativeClassEnd14 (ReturnedClass)
open NativeDomainOwners14 (State)
open NativeHistory14 (Future)
open NativeSuffix14 (Fence)
open NativeClassOutcome14 (Reached)
open NativeLoan14 (Pointer)
open NativeFrameGuard14 (LiveShared)
open NativeSharedState14 (readShared)
open MirCursor14 (Cursor)
open RegexSourceLanguage (Policy)

open NativeClassReplay14 (Caller Ready Image execute plan fits)
open NativeClassScan14 (InputCell)
open NativeClassWalk14 (Returned)
open NativeClassStep14 (Valid)
open NativeClassJournal14 (run Op)
open NativeClassSpace14 (bound ordered)
open NativeClassKept14 (Kept)
open NativeFrame14 (Region)
open NativeLoan14 (Place)
open NativeSuffix14 (nextIndex endAddress)
open MatchRelB2MirEndpoint (Address)
open MirBorrow14 (Ref read)
open MirPaid14 (Meter)


theorem series (im : NativeClassRange14.Image raw manifest) (m : Meter) (cursor owner : Nat)
    {cap : Nat} {f : Region} {kept : List Place} {w out : NativeClassStep14.Machine}
    {v : MirPaidClassUnion14.State} {xs : List Op}
    (good : Valid cap f kept w v) (order : ordered xs)
    (space : bound w.limit v.words.length xs < 2^63)
    (normal : (run m cursor cap f kept xs w).output = .ok (some out)) :
    Kept w.heap out.heap kept := by
  induction xs generalizing w v owner with
  | nil =>
    cases normal
    exact Kept.refl _ _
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
      have same := NativeClassKept14.preserved im good orderedX room yes native
      exact same.trans after
    · obtain ⟨denied,_⟩ := NativeClassStep14.denied im cursor (owner+16) good orderedX room
        (Nat.lt_of_not_ge yes)
      rw [run,denied] at normal
      contradiction

variable (im : Image raw manifest) (a : Address) (r : Ref) (start fuel owner : Nat)
  (seen : Bool) (cell : InputCell) (m : Meter) (c : Caller)

theorem survivors (ready : Ready c) (space : fits im a r start fuel owner seen cell c)
    {out : Returned}
    (success : (execute im a r start fuel owner seen cell m c).output = .ok (some out)) :
    Kept c.u out.machine.heap c.kept := by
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
    have first : Kept c.u ⟨boot.bytes,boot.memory⟩ c.kept :=
      ⟨entered.survivingAllocations,entered.survivingReads⟩
    exact first.trans prior
  · rw [stop] at success
    contradiction

def state : ReturnedClass → NativeDomainOwners14.State
  | .error _ cleaned => cleaned.state
  | .ok _ _ delivered => delivered.out.state

def mark : ReturnedClass → Nat
  | .error _ cleaned => cleaned.limit
  | .ok _ _ delivered => delivered.limit

def owners (c : Caller) : ReturnedClass → List Place
  | .error .. => c.kept
  | .ok _ _ d => d.result :: c.kept

structure Restored (c : Caller) (result : ReturnedClass) : Prop where
  future : Future c.u.owners (state result).owners
  heap : NativeHeapGuard14.Valid (state result).bytes (state result).owners (owners c result)
  fence : Fence (state result).bytes (state result).owners (owners c result) (mark result)
  loans : Kept c.u (state result) c.kept

private theorem words {s t : NativeDomainOwners14.State} {q : Place} (same : t.read q = s.read q) :
    NativeNormalize14.read t.bytes t.owners q = NativeNormalize14.read s.bytes s.owners q := by
  rw [NativeDomainOwners14.State.read_words,NativeDomainOwners14.State.read_words] at same
  cases a : NativeNormalize14.read t.bytes t.owners q <;>
    cases b : NativeNormalize14.read s.bytes s.owners q <;> simp_all
  exact NativeClassCost14.words_eq same

theorem restores (ready : Ready c) {input : String} {mode : Alphabet} {result : ReturnedClass}
    (history : Reached im m a r start owner c input mode result) : Restored c result := by
  obtain ⟨head,out,v,space,success,live,exit⟩ := history
  have kept := survivors im a r start _ owner false head m c ready
    (NativeClassReserve14.fit _ _ _ _ _ _ _ _ _ space) success
  cases result with
  | error fault cleaned =>
    obtain ⟨_,effect⟩ := exit
    have endKept : Kept out.machine.heap cleaned.state c.kept := ⟨effect.allocations,effect.reads⟩
    have fence := effect.fence
    rw [← effect.limit] at fence
    exact ⟨live.future.trans effect.future,effect.heap,fence,kept.trans endKept⟩
  | ok last stop d =>
    obtain ⟨_,_,_,_,effect⟩ := exit
    have endKept : Kept out.machine.heap d.out.state c.kept :=
      ⟨effect.remaining,fun q mem => words (effect.reads q mem)⟩
    exact ⟨effect.future,effect.heap,effect.fence,kept.trans endKept⟩

theorem shared (ready : Ready c) (slots : NativeClassTail14.vacant c)
    {s : Cursor Policy} (live : read cell r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : MirCursorModel14.Related s) (width : s.input.utf8ByteSize < 2^64) (position : s.pos = start+1)
    (space : NativeClassReserve14.quick c.limit (s.input.toList.length+1) < 2^63) {result : ReturnedClass}
    (ran : (NativeClassParser14.run im m a r start owner cell c).output = .ok (some result))
    {ptr : Pointer} (member : ptr.place ∈ c.kept)
    (borrow : LiveShared c.u.owners ptr) :
    Restored c result ∧ LiveShared (state result).owners ptr ∧
      readShared (state result).bytes (state result).owners ptr =
        readShared c.u.bytes c.u.owners ptr := by
  have reached := NativeClassOutcome14.reached im m a r start owner cell c s ready slots
    live exclusive related width position space ran
  have endState := restores im a r start owner m c ready reached
  exact ⟨endState,endState.loans.shared member borrow⟩

end RegexRel.SourceMatch.Trust.NativeClassSurvivors14
