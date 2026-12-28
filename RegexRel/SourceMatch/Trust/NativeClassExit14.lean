module

public import RegexRel.SourceMatch.Trust.NativeClassBound14

/-! Recover the live machine and its exact history after a paid scan.
Both a closing bracket and a diagnostic carry the last physical owner.
A denied charge instead exposes the state immediately before that member. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassExit14

open NativeClassScan14 (InputCell)
open NativeClassWalk14 (Returned)
open NativeClassReplay14 (Caller Ready Image execute plan fits)
open NativeClassStep14 (Valid)
open NativeClassJournal14 (Op issued)
open MatchRelB2MirEndpoint (Address)
open MirBorrow14 (Ref read)
open MirPaid14 (Meter Exec)
open MirPaidClassUnion14 (State)

structure Live (c : Caller) (ops : List Op) (w : NativeClassStep14.Machine) (v : State) : Prop where
  valid : Valid c.cap c.f c.kept w v
  future : NativeHistory14.Future c.u.owners w.heap.owners
  count : w.heap.owners.nextId = c.u.owners.nextId + 1 + issued ops

theorem contents {c : Caller} {ops : List Op} {w : NativeClassStep14.Machine} {v : State} (live : Live c ops w v) :
    NativeNormalize14.read w.heap.bytes w.heap.owners w.owner = some v.words ∧
    ∃ region, NativeNormalize14.registered w.heap.owners w.owner = some region ∧
      region.capacity = v.capacity := by
  obtain ⟨region,words,reg,_,rd⟩ := NativeHeapGuard14.live_read live.valid.loop.heap
    (p := w.owner) (by simp)
  have same := Option.some.inj ((NativeClassCost14.physical_eq reg rd).symm.trans live.valid.read)
  subst v
  exact ⟨rd,region,reg,rfl⟩

variable (im : Image raw manifest) (a : Address) (r : Ref) (start fuel owner : Nat)
  (seen : Bool) (cell : InputCell) (m : Meter) (c : Caller)

def prefixRun (m : Meter) (start : Nat) (c : Caller) (xs : List Op) :=
  NativeClassSeries14.run m start c.cap c.f c.s c.locals c.u c.kept c.limit xs

def stopped (m : Meter) (start : Nat) (c : Caller) (xs : List Op) (out : Exec Returned) : Prop :=
  ∃ pre x rest paid w v, xs = pre ++ x :: rest ∧
    prefixRun m start c pre = ⟨paid,.ok (some w)⟩ ∧ Live c pre w v ∧ paid.length = pre.length ∧
    m.bytes < x.cost v ∧
    let halt : Journal.Halt := ⟨x.event start v, .member start :: m.parents⟩
    NativeClassStep14.advance m start c.cap c.f w x c.kept = ⟨[],.error halt⟩ ∧
      out = ⟨paid,.error halt⟩

theorem casesOfRun (ready : Ready c) (space : fits im a r start fuel owner seen cell c) :
    let steps := plan im a r start fuel owner seen cell
    let out := execute im a r start fuel owner seen cell m c
    (∃ paid w v, out = ⟨paid,.ok (some ⟨w,steps.exit⟩)⟩ ∧ Live c steps.ops w v ∧
      paid.length = steps.ops.length) ∨ stopped m start c steps.ops out := by
  obtain ⟨ordered,_⟩ := NativeClassWalk14.factor im.parser im.sets.norm.classes.sh.esc.cls
    im.esc a r start im.sets m im.native.member.code.program fuel owner seen ⟨[],0⟩ cell
  obtain ⟨boot,ran,entered,agreement⟩ := NativeClassSeries14.enter (u := c.u) im.native m start owner
    ready.frame ready.slots ready.heap ready.fence ordered space
  dsimp only [plan]
  rw [execute,ran]
  dsimp only
  rw [NativeClassWalk14.interleave]
  rcases agreement with ⟨paid,w,v,done⟩ | ⟨pre,x,rest,paid,w,v,split,done,short,refuse,stop,_⟩
  · left
    refine ⟨paid,w,v,?_,⟨done.valid,entered.future.trans done.future,?_⟩,done.events⟩
    · rw [done.actual]
      simp only [MirPaid14.bind,Journal.Receipt.bind,Journal.Receipt.prepend,NativeClassWalk14.finish,
        MirPaid14.pure,Journal.Receipt.pure,List.append_nil]
    · rw [done.count]
      exact congrArg (· + _) entered.nextId
  · right
    refine ⟨pre,x,rest,paid,w,v,split,?_,⟨done.valid,entered.future.trans done.future,?_⟩,
      done.events,short,refuse,?_⟩
    · rw [prefixRun,NativeClassSeries14.run,ran]
      exact done.actual
    · rw [done.count]
      exact congrArg (· + _) entered.nextId
    · rw [stop]
      rfl

theorem returned (ready : Ready c) (space : fits im a r start fuel owner seen cell c) {out : Returned}
    (success : (execute im a r start fuel owner seen cell m c).output = .ok (some out)) :
    out.exit = (plan im a r start fuel owner seen cell).exit ∧
      (∃ v, Live c (plan im a r start fuel owner seen cell).ops out.machine v) ∧
      (execute im a r start fuel owner seen cell m c).admitted.length =
        (plan im a r start fuel owner seen cell).ops.length := by
  rcases casesOfRun im a r start fuel owner seen cell m c ready space with
    ⟨paid,w,v,done,hist,n⟩ | ⟨_,_,_,_,_,_,_,_,_,_,_,_,denied⟩
  · rw [done] at success ⊢
    cases success
    exact ⟨rfl,⟨v,hist⟩,n⟩
  · rw [denied] at success
    contradiction

theorem refused (ready : Ready c) (space : fits im a r start fuel owner seen cell c) {h : Journal.Halt}
    (failure : (execute im a r start fuel owner seen cell m c).output = .error h) :
    stopped m start c (plan im a r start fuel owner seen cell).ops
      (execute im a r start fuel owner seen cell m c) := by
  rcases casesOfRun im a r start fuel owner seen cell m c ready space with
    ⟨paid,w,v,done,hist,n⟩ | halt
  · rw [done] at failure
    contradiction
  · exact halt

end RegexRel.SourceMatch.Trust.NativeClassExit14
