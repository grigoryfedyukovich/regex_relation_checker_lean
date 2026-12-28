module

public import RegexRel.SourceMatch.Trust.NativeClassCensusStep14
public import RegexRel.SourceMatch.Trust.NativeClassExit14

/-! The class replay threads a complete allocation census through an
arbitrary accepted member sequence. On a resource refusal, the accepted
prior still has its exact census at the preceding accumulator cut. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassCensusReplay14

open NativeCensusRegistry14 (Exact)
open NativeClassExit14 (Live)
open NativeClassReplay14 (Caller Image Ready execute fits plan)
open NativeClassWalk14 (Returned)
open NativeClassStep14 (Machine)
open NativeClassJournal14 (Op)

theorem journal {meter cursor cap f kept ops w out}
    (exactly : Exact w.heap.owners (w.owner :: kept))
    (slot : w.stack (f.base+9) = .initialized (.owned w.owner))
    (ran : (NativeClassJournal14.run meter cursor cap f kept ops w).output = .ok (some out)) :
    Exact out.heap.owners (out.owner :: kept) := by
  induction ops generalizing w with
  | nil =>
    change Except.ok (some w) = Except.ok (some out) at ran
    cases ran
    exact exactly
  | cons x xs ih =>
    unfold NativeClassJournal14.run at ran
    obtain ⟨middle, first, tail⟩ := NativeClassOutcome14.normal ran
    obtain ⟨present, next⟩ := NativeClassCensusStep14.advanced exactly (by rw [slot]; rfl) first
    exact ih present next tail

private theorem boot_slot {cap f s bytes m index out}
    (ran : NativeClassBoot14.run cap f s bytes m index = some out) :
    out.stack (f.base+9) = .initialized (.owned out.owner) := by
  unfold NativeClassBoot14.run at ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, installed, same⟩ := Option.bind_eq_some_iff.mp ran
  cases same
  obtain ⟨_, _, next⟩ := NativeFrame14.init_storage installed
  simp [next, NativeFrame14.setCell]

theorem prefixRun {meter cursor c ops out}
    (exactly : Exact c.u.owners c.kept)
    (ran : (NativeClassExit14.prefixRun meter cursor c ops).output = .ok (some out)) :
    Exact out.heap.owners (out.owner :: c.kept) := by
  unfold NativeClassExit14.prefixRun NativeClassSeries14.run at ran
  split at ran
  · rename_i boot started
    exact journal (NativeClassCensusStep14.boot exactly started) (boot_slot started) ran
  · cases ran

theorem ran_exact {im : Image raw manifest} {a r start fuel owner seen cell m c out}
    (exactly : Exact c.u.owners c.kept)
    (ran : (execute im a r start fuel owner seen cell m c).output = .ok (some out)) :
    Exact out.machine.heap.owners (out.machine.owner :: c.kept) := by
  unfold execute at ran
  split at ran
  · cases ran
  · rename_i boot started
    rw [NativeClassWalk14.interleave] at ran
    obtain ⟨_, prior, tail⟩ := NativeClassOutcome14.normal ran
    cases tail
    exact journal (NativeClassCensusStep14.boot exactly started) (boot_slot started) prior

structure Complete (c : Caller) (ops : List Op) (w : NativeClassStep14.Machine)
    (v : MirPaidClassUnion14.State) : Prop where
  live : Live c ops w v
  heap : NativeCensus14.Valid w.heap.bytes w.heap.owners (w.owner :: c.kept) w.limit

theorem Complete.ofLive {c ops w v}
    (live : Live c ops w v) (exactly : Exact w.heap.owners (w.owner :: c.kept)) :
    Complete c ops w v :=
  ⟨live, ⟨live.valid.loop.heap, live.valid.fence, exactly⟩⟩

theorem returned {im : Image raw manifest} {a r start fuel owner seen cell m c out}
    (ready : Ready c) (exactly : Exact c.u.owners c.kept)
    (space : fits im a r start fuel owner seen cell c)
    (ran : (execute im a r start fuel owner seen cell m c).output = .ok (some out)) :
    ∃ v, Complete c (plan im a r start fuel owner seen cell).ops out.machine v := by
  obtain ⟨_, ⟨v, live⟩, _⟩ := NativeClassExit14.returned im a r start fuel owner seen cell m c ready space ran
  exact ⟨v, Complete.ofLive live (ran_exact exactly ran)⟩

theorem refused {im : Image raw manifest} {a r start fuel owner seen cell m c h}
    (ready : Ready c) (exactly : Exact c.u.owners c.kept)
    (space : fits im a r start fuel owner seen cell c)
    (ran : (execute im a r start fuel owner seen cell m c).output = .error h) :
    ∃ pre x rest paid w v, (plan im a r start fuel owner seen cell).ops = pre ++ x :: rest ∧
      NativeClassExit14.prefixRun m start c pre = ⟨paid, .ok (some w)⟩ ∧ Complete c pre w v ∧
      paid.length = pre.length ∧ m.bytes < x.cost v ∧
      NativeClassStep14.advance m start c.cap c.f w x c.kept = ⟨[], .error h⟩ ∧
      execute im a r start fuel owner seen cell m c = ⟨paid, .error h⟩ := by
  obtain ⟨pre, x, rest, paid, w, v, steps, prior, live, count, short, denied, stopped⟩ :=
    NativeClassExit14.refused im a r start fuel owner seen cell m c ready space ran
  have same := Except.error.inj ((congrArg Journal.Receipt.output stopped).symm.trans ran)
  exact ⟨pre, x, rest, paid, w, v, steps, prior,
    Complete.ofLive live (prefixRun exactly (congrArg Journal.Receipt.output prior)),
    count, short, by simpa only [same] using denied, by simpa only [same] using stopped⟩

end RegexRel.SourceMatch.Trust.NativeClassCensusReplay14
