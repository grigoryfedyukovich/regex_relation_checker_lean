module

public import RegexRel.SourceMatch.Trust.NativeSnapshotMember14

/-! The first member refusal is located by the same metered walk that
produces the erased receipt. Its accepted prefix and all evaluated
operand owners follow from the caller's census. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeSnapshotReplay14

open NativeCensusRegistry14 (Exact)
open NativeClassReplay14 (Caller Ready Image execute fits plan)
open NativeClassJournal14 (Op)
open NativeClassStep14 (Machine)
open NativeClassSpace14 (bound ordered)
open MirPaid14 (Meter)
open NativeClassRefusalMember14 (Cut AtGate)
open NativeClassRefusalCapture14 (members replay)
open NativeSnapshotMember14 (snapshot)

theorem journal {m : Meter} {start w v ops halt} (owner : Nat) {c : Caller}
    (im : NativeClassRange14.Image raw manifest)
    (valid : NativeClassStep14.Valid c.cap c.f c.kept w v)
    (exactly : Exact w.heap.owners (w.owner :: c.kept))
    (order : ordered ops) (space : bound w.limit v.words.length ops < 2^63)
    (ran : (NativeClassJournal14.run m start c.cap c.f c.kept ops w).output = .error halt) :
    ∃ pre x rest paid atPrefix, ops = pre ++ x :: rest ∧
      NativeClassJournal14.run m start c.cap c.f c.kept pre w = ⟨paid,.ok (some atPrefix)⟩ ∧
      NativeClassJournal14.run m start c.cap c.f c.kept ops w = ⟨paid,.error halt⟩ ∧
      ∃ cut : Cut c atPrefix x, AtGate c atPrefix x cut ∧
        NativeClassRefusalMember14.Valid c atPrefix x cut ∧
        (members m start c ops w).live = some (snapshot cut) ∧
        NativeClassStep14.advance m start c.cap c.f atPrefix x c.kept = ⟨[],.error halt⟩ := by
  induction ops generalizing w v owner with
  | nil => cases ran
  | cons x xs ih =>
    have room := NativeClassSpace14.room (old := v) m space
    have orderedX := order x (by simp)
    by_cases yes : x.cost v ≤ m.bytes
    · obtain ⟨next,t,native,step,_,nextValid,limit,_,_⟩ :=
        NativeClassStep14.succeeds im start (owner+16) valid orderedX room yes
      have length := NativeClassSpace14.length (code := im.code) (old := v) (x := x) room.size step
      have tailSpace := NativeClassSpace14.rest (old := v)
        (next := MirPaidClassUnion14.after x.item v x.incoming t) space length
      rw [← limit] at tailSpace
      have nativeOutput := congrArg Journal.Receipt.output native
      have nextCensus := (NativeClassCensusStep14.advanced exactly
        (by rw [valid.loop.idle.owner]; rfl) nativeOutput).1
      rw [NativeClassJournal14.run, native] at ran
      change (NativeClassJournal14.run m start c.cap c.f c.kept xs next).output = _ at ran
      obtain ⟨pre,y,rest,paid,prefixState,decomp,executed,stopped,cut,atGate,census,captured,stoppedStep⟩ :=
        ih (owner+19) nextValid nextCensus (fun z hz => order z (List.mem_cons_of_mem _ hz)) tailSpace ran
      refine ⟨x::pre,y,rest,x.event start v::paid,prefixState,by rw [decomp]; rfl,?_,?_,cut,atGate,census,?_,stoppedStep⟩
      · rw [NativeClassJournal14.run,native]
        change (NativeClassJournal14.run m start c.cap c.f c.kept pre next).prepend [_] = _
        rw [executed]
        rfl
      · rw [NativeClassJournal14.run,native]
        change (NativeClassJournal14.run m start c.cap c.f c.kept xs next).prepend [_] = _
        rw [stopped]
        rfl
      · simpa [members, NativeClassRefusalCapture14.bind, native] using captured
    · obtain ⟨cut, atGate, census, captured, stopped⟩ :=
        NativeSnapshotMember14.denied im (owner+16) valid exactly orderedX room (Nat.lt_of_not_ge yes)
      rw [NativeClassJournal14.run, stopped] at ran
      cases ran
      exact ⟨[],x,xs,[],w,rfl,rfl,by rw [NativeClassJournal14.run,stopped]; rfl,cut,atGate,census,by simpa [members, NativeClassRefusalCapture14.bind, stopped] using captured,stopped⟩

theorem denied {im : Image raw manifest} {a r start fuel owner cell m c halt}
    (ready : Ready c) (exactly : Exact c.u.owners c.kept)
    (space : fits im a r start fuel owner false cell c)
    (ran : (execute im a r start fuel owner false cell m c).output = .error halt) :
    ∃ pre x rest paid w, (plan im a r start fuel owner false cell).ops = pre ++ x :: rest ∧
      NativeClassExit14.prefixRun m start c pre = ⟨paid,.ok (some w)⟩ ∧
      execute im a r start fuel owner false cell m c = ⟨paid,.error halt⟩ ∧
      ∃ cut : Cut c w x, AtGate c w x cut ∧
        NativeClassRefusalMember14.Valid c w x cut ∧
        (replay im a r start fuel owner cell m c).live = some (snapshot cut) ∧
        NativeClassStep14.advance m start c.cap c.f w x c.kept = ⟨[],.error halt⟩ := by
  let xs := (plan im a r start fuel owner false cell).ops
  obtain ⟨orderedOps,_⟩ := NativeClassWalk14.factor im.parser im.sets.norm.classes.sh.esc.cls
    im.esc a r start im.sets m im.native.member.code.program fuel owner false ⟨[],0⟩ cell
  change ordered xs at orderedOps
  have room : NativeSuffix14.endAddress (NativeSuffix14.nextIndex c.limit) 0 ≤ c.limit+32 := by
    simpa using NativeClassSpace14.allocation c.limit 0
  have budget := (NativeClassSpace14.mono room (Nat.le_refl 0) xs).trans_lt space
  have bootRoom := (NativeClassSpace14.above _ 0 xs).trans_lt budget
  obtain ⟨_,_,boot,initialized,entered⟩ := NativeClassBoot14.pinned_succeeds im.native.entry
    ready.frame ready.heap ready.fence (NativeClassStep14.space_of_end bootRoom)
  rw [execute,initialized] at ran ⊢
  dsimp only at ran ⊢
  rw [NativeClassWalk14.interleave] at ran ⊢
  let initial := NativeClassSeries14.initial c.limit boot c.locals
  have initialValid : NativeClassStep14.Valid c.cap c.f c.kept initial ⟨[],0⟩ :=
    ⟨entered.loop,entered.fence,entered.physical,ready.slots⟩
  have exactBoot : Exact initial.heap.owners (initial.owner :: c.kept) :=
    NativeClassCensusStep14.boot exactly initialized
  change (MirPaid14.bind (NativeClassJournal14.run m start c.cap c.f c.kept xs initial) _).output = _ at ran
  cases receipt : (NativeClassJournal14.run m start c.cap c.f c.kept xs initial).output with
  | ok value =>
    rw [MirPaid14.bind, Journal.Receipt.bind, receipt] at ran
    cases value <;> cases ran
  | error cause =>
    have failure : cause = halt := by
      simpa [MirPaid14.bind, Journal.Receipt.bind, receipt] using ran
    subst cause
    obtain ⟨pre,x,rest,paid,w,split,executed,stopped,cut,atGate,census,captured,stoppedStep⟩ :=
      journal owner im.native.member initialValid exactBoot orderedOps budget receipt
    refine ⟨pre,x,rest,paid,w,split,?_,?_,cut,atGate,census,?_,stoppedStep⟩
    · rw [NativeClassExit14.prefixRun,NativeClassSeries14.run,initialized]
      exact executed
    · change MirPaid14.bind (NativeClassJournal14.run m start c.cap c.f c.kept xs initial) _ = _
      rw [stopped]
      rfl
    · have output : (members m start c xs initial).receipt.output = .error halt := by
        rw [NativeClassRefusalCapture14.members_receipt, stopped]
      simpa [replay, initialized, xs, initial, NativeClassRefusalCapture14.bind, output] using captured

end RegexRel.SourceMatch.Trust.NativeSnapshotReplay14
