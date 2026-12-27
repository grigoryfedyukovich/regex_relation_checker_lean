module

public import RegexRel.SourceMatch.Trust.NativeClassJournal14

/-! Begin the physical iterator from the pinned empty call, on a possibly
nonempty caller heap. A common image supplies the empty call, the range
branches, checked union calls, and the typed program. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassSeries14

open NativeFrame14 (Region Stack)
open NativeSetCall14 (Value)
open NativeLoan14 (Place)
open NativeClassCleanup14 (Aggregates)
open NativeSuffix14 (nextIndex endAddress Fence)
open NativeClassJournal14 (Op Agrees)
open NativeDomainOwners14 (State)
open NativeClassSpace14 (bound ordered)
open MirPaid14 (Meter Exec)

structure Image (raw : ByteArray) (manifest : String) where
  member : NativeClassRange14.Image raw manifest
  entry : NativeClassBoot14.Input (member.cleanup.update.calls.raw.capture.image.splitOn "\n")

def initial (limit : Nat) (r : NativeClassBoot14.Result) (locals : Aggregates) :
    NativeClassStep14.Machine :=
  ⟨⟨r.bytes,r.memory⟩,r.owner,r.stack,locals,endAddress (nextIndex limit) 0⟩

def run (m : Meter) (cursor cap : Nat) (f : Region) (s : Stack Value) (locals : Aggregates)
    (u : State) (kept : List Place) (limit : Nat) (xs : List Op) : Exec NativeClassStep14.Machine :=
  match NativeClassBoot14.run cap f s u.bytes u.owners (nextIndex limit) with
  | some r => NativeClassJournal14.run m cursor cap f kept xs (initial limit r locals)
  | none => MirPaid14.lift none

variable {cap limit : Nat} {f : Region} {s : Stack Value} {locals : Aggregates}
  {u : State} {kept : List Place} {xs : List Op}

theorem enter (im : Image raw manifest) (m : Meter) (cursor owner : Nat)
    (frame : NativeClassBoot14.ReadyFrame cap f s)
    (slots : NativeRangeFinish14.vacant f locals)
    (heap : NativeHeapGuard14.Valid u.bytes u.owners kept)
    (fence : Fence u.bytes u.owners kept limit)
    (order : ordered xs)
    (space : bound (limit+32) 0 xs < 2^63) :
    ∃ r, NativeClassBoot14.run cap f s u.bytes u.owners (nextIndex limit) = some r ∧
      NativeClassBoot14.Returned cap f s u.bytes u.owners kept (nextIndex limit) r ∧
      Agrees m cursor cap f kept im.member.code.program owner (initial limit r locals) ⟨[],0⟩ xs := by
  have room : endAddress (nextIndex limit) 0 ≤ limit+32 := by
    simpa using NativeClassSpace14.allocation limit 0
  have fits := (NativeClassSpace14.mono room (Nat.le_refl 0) xs).trans_lt space
  have bootstrap := (NativeClassSpace14.above _ 0 xs).trans_lt fits
  obtain ⟨_,_,r,ran,boot⟩ := NativeClassBoot14.pinned_succeeds im.entry frame heap fence
    (NativeClassStep14.space_of_end bootstrap)
  exact ⟨r,ran,boot,NativeClassJournal14.agree im.member m cursor owner
    ⟨boot.loop,boot.fence,boot.physical,slots⟩ order fits⟩

theorem history (im : Image raw manifest) (m : Meter) (cursor owner : Nat)
    (frame : NativeClassBoot14.ReadyFrame cap f s)
    (slots : NativeRangeFinish14.vacant f locals)
    (heap : NativeHeapGuard14.Valid u.bytes u.owners kept)
    (fence : Fence u.bytes u.owners kept limit)
    (order : ordered xs)
    (space : bound (limit+32) 0 xs < 2^63) :
    let actual := run m cursor cap f s locals u kept limit xs
    let model := NativeClassJournal14.typed m cursor im.member.code.program owner xs ⟨[],0⟩
    actual.admitted = model.admitted ∧
      (∀ h, actual.output = .error h ↔ model.output = .error h) ∧ actual.output ≠ .ok none := by
  obtain ⟨r,ran,_,relation⟩ := enter im m cursor owner frame slots heap fence order space
  dsimp only
  rw [run,ran]
  exact NativeClassJournal14.exact_history relation

theorem returned (im : Image raw manifest) (m : Meter) (cursor owner : Nat)
    (frame : NativeClassBoot14.ReadyFrame cap f s)
    (slots : NativeRangeFinish14.vacant f locals)
    (heap : NativeHeapGuard14.Valid u.bytes u.owners kept)
    (fence : Fence u.bytes u.owners kept limit)
    (order : ordered xs)
    (space : bound (limit+32) 0 xs < 2^63)
    {out : NativeClassStep14.Machine}
    (normal : (run m cursor cap f s locals u kept limit xs).output = .ok (some out)) :
    ∃ v, (NativeClassJournal14.typed m cursor im.member.code.program owner xs ⟨[],0⟩).output =
      .ok (some v) ∧ NativeClassStep14.Valid cap f kept out v ∧
      NativeHistory14.Future u.owners out.heap.owners ∧
      out.heap.owners.nextId = u.owners.nextId + 1 + NativeClassJournal14.issued xs ∧
      (run m cursor cap f s locals u kept limit xs).admitted.length = xs.length := by
  obtain ⟨r,ran,boot,relation⟩ := enter im m cursor owner frame slots heap fence order space
  simp only [run,ran] at normal ⊢
  rcases relation with ⟨paid,fin,v,done⟩ | ⟨_,_,_,_,_,_,_,_,_,_,failed,_⟩
  · rw [done.actual] at normal
    cases normal
    refine ⟨v,by rw [done.model],done.valid,boot.future.trans done.future,?_,?_⟩
    · rw [done.count]
      exact congrArg (· + NativeClassJournal14.issued xs) boot.nextId
    · rw [done.actual]
      exact done.events
  · rw [failed] at normal
    contradiction

end RegexRel.SourceMatch.Trust.NativeClassSeries14
