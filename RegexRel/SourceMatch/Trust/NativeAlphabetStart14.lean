module

public import RegexRel.SourceMatch.Trust.NativeClassStep14
public import RegexRel.SourceMatch.Trust.NativeAlphabetHeld14
public import RegexRel.SourceMatch.Trust.NativeAlphabetCost14

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeAlphabetStart14

open NativeDomainOwners14 (State vacant domainLocal borrowLocal localFrame ownLocal borrowLocalFrom)
open NativeAlphabetHeld14 (Arguments Ready Borrowed)
open NativeAlphabetCost14 (Staged)
open NativeLoan14 (Place Pointer borrow)
open NativeNormalize14 (registered)
open NativeSharedState14 (readShared)
open NativeSuffix14 (nextIndex header)
open NativeDotDomain14 (layout capacity mark)
open MirPaid14 (Exec Meter)
open NativeFrame14 (Region)

def finish (state : State) (d : Place) (accLoan : Pointer) (clip : Bool) : Option Arguments := do
  let frame ← ownLocal vacant (domainLocal clip) d
  let frame ← NativeFrame14.init 10 localFrame frame 1 (.shared accLoan)
  let (ready, frame, domainLoan) ← borrowLocalFrom state frame (domainLocal clip) (borrowLocal clip)
  return ⟨ready, frame, d, accLoan, domainLoan⟩

structure Result where
  state : State
  accLoan : Pointer
  rawLength : Nat
  rawCapacity : Nat
  journal : Exec Arguments

/-- The paid domain result is the only entry into the domain-loan continuation. -/
def run (m : Meter) (cursor : Nat) (w : NativeClassStep14.Machine) (mode : Alphabet) (clip : Bool) : Option Result := do
  let (arg, owners) ← borrow w.heap.owners w.owner.address w.owner .shared
  let cost ← NativeAlphabetCost14.runBorrowed m cursor ⟨w.heap.bytes, owners⟩ arg mode
    (nextIndex w.limit)
  let result := cost.execution
  match result.journal.output with
  | .error halt =>
    return ⟨result.state, arg, cost.rawLength, cost.rawCapacity, ⟨result.journal.admitted, .error halt⟩⟩
  | .ok none =>
    return ⟨result.state, arg, cost.rawLength, cost.rawCapacity, ⟨result.journal.admitted, .ok none⟩⟩
  | .ok (some d) =>
    let args ← finish result.state d arg clip
    return ⟨args.state, arg, cost.rawLength, cost.rawCapacity, ⟨result.journal.admitted, .ok (some args)⟩⟩

private theorem unprotect {s after : State} {p d : Place} {mode : Alphabet} {index : Nat}
    (built : NativeDomainOwners14.make s (layout mode index) mode (some p) = some (after, d)) :
    NativeDomainOwners14.make s (layout mode index) mode none = some (after, d) := by
  unfold NativeDomainOwners14.make at built ⊢
  obtain ⟨⟨src, one⟩, first, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨⟨dst, two⟩, second, built⟩ := Option.bind_eq_some_iff.mp built
  dsimp only at built
  split at built
  · simpa [first, second, Option.all] using built
  · contradiction

private structure Bridge (w : NativeClassStep14.Machine) (old : MirPaidClassUnion14.State)
    (kept : List Place) (mode : Alphabet) (clip : Bool) (args : Arguments)
    (ptr : Pointer) (m : NativeNormalize14.Memory) (after scratch : State) (d src : Place)
    (r : NativeSet14.Region) : Prop where
  prepared : NativeAlphabetHeld14.prepare w.heap w.owner mode (nextIndex w.limit) clip = some args
  ready : Ready w.heap w.owner kept mode (nextIndex w.limit) clip args
  borrowed : borrow w.heap.owners w.owner.address w.owner .shared = some (ptr, m)
  active : Borrowed w.heap w.owner (w.owner :: kept) w.limit ptr m
  reg : registered m ptr.place = some r
  read : readShared w.heap.bytes m ptr = some old.words
  raw : r.capacity = old.capacity
  domain : NativeDotDomain14.Receipt ⟨w.heap.bytes, m⟩ (w.owner :: kept) mode (nextIndex w.limit) after d
  staged : Staged ⟨w.heap.bytes, m⟩ after mode (nextIndex w.limit) d scratch src
  finished : finish after d ptr clip = some args

private theorem bridge {cap : Nat} {f : Region} {kept : List Place} {w : NativeClassStep14.Machine}
    {old : MirPaidClassUnion14.State} {mode : Alphabet} {clip : Bool} (valid : NativeClassStep14.Valid cap f kept w old)
    (room : mark mode (nextIndex w.limit) ≤ 2^64) :
    ∃ args ptr m after scratch d src r, Bridge w old kept mode clip args ptr m after scratch d src r := by
  have above := NativeSuffix14.nextIndex_above w.limit
  have pos := NativeSuffix14.nextIndex_positive w.limit
  obtain ⟨args, prep, ready⟩ := NativeAlphabetHeld14.succeeds (mode := mode) (clip := clip)
    valid.loop valid.fence above pos room
  have cut := prep
  unfold NativeAlphabetHeld14.prepare at cut
  obtain ⟨⟨ptr, m⟩, borrowed, cut⟩ := Option.bind_eq_some_iff.mp cut
  obtain ⟨⟨after, d⟩, made, continuation⟩ := Option.bind_eq_some_iff.mp cut
  obtain ⟨p', m', ran, active⟩ := NativeAlphabetHeld14.borrow_owned valid.loop.owner valid.loop.heap
    valid.fence (by simp)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (borrowed.symm.trans ran))
  obtain ⟨after', d', built, domain⟩ := NativeDotDomain14.succeeds (s := ⟨w.heap.bytes, m⟩)
    active.heap active.fence above pos room
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((unprotect made).symm.trans built))
  obtain ⟨scratch, src, staged⟩ := NativeAlphabetCost14.staged built
  have physical := valid.read
  unfold NativeClassCost14.physical at physical
  obtain ⟨r, reg, physical⟩ := Option.bind_eq_some_iff.mp physical
  obtain ⟨xs, read, eq⟩ := Option.bind_eq_some_iff.mp physical
  have fields := MirPaidClassUnion14.State.mk.inj (Option.some.inj eq)
  refine ⟨args, ptr, m, after, scratch, d, src, r, prep, ready, borrowed, active, ?_, ?_, fields.2,
    domain, staged, continuation⟩
  · rw [active.place, active.regions]
    exact reg
  · rw [active.read, read, fields.1]

private theorem Bridge.run_cost {w old kept mode clip args ptr owners after scratch d src r}
    (b : Bridge w old kept mode clip args ptr owners after scratch d src r) (m : Meter) (cursor : Nat) :
    NativeAlphabetCost14.runBorrowed m cursor ⟨w.heap.bytes, owners⟩ ptr mode (nextIndex w.limit) =
      some ⟨old.words.length, old.capacity,
        NativeAlphabetCost14.run m cursor old.capacity ⟨w.heap.bytes, owners⟩ mode (nextIndex w.limit)⟩ := by
  rw [← b.raw]
  exact NativeAlphabetCost14.borrowed_exact m cursor mode (nextIndex w.limit) b.reg b.read

/-- Sufficient funds reach the same continuation and exact frame as the
held-accumulator alphabet call on the original live heap. -/
theorem succeeds {cap : Nat} {f : Region} {kept : List Place} {w : NativeClassStep14.Machine}
    {old : MirPaidClassUnion14.State} {mode : Alphabet} {clip : Bool}
    (m : Meter) (cursor typedOwner : Nat) (valid : NativeClassStep14.Valid cap f kept w old)
    (room : mark mode (nextIndex w.limit) ≤ 2^64)
    (fits : 8 * (old.capacity + capacity mode + capacity mode) ≤ m.bytes) :
    ∃ args : Arguments, NativeAlphabetHeld14.prepare w.heap w.owner mode (nextIndex w.limit) clip = some args ∧
      Ready w.heap w.owner kept mode (nextIndex w.limit) clip args ∧
      run m cursor w mode clip = some ⟨args.state, args.accLoan, old.words.length, old.capacity,
        ⟨MirPaidClassPublish14.domainTrace cursor old.capacity mode, .ok (some args)⟩⟩ ∧
      MirPaidClassPublish14.domain m cursor typedOwner old.capacity mode =
        ⟨MirPaidClassPublish14.domainTrace cursor old.capacity mode,
          .ok (some (MirBorrow14.fresh (typedOwner + 3) (MirAlphabet14.scalarIntervals mode)))⟩ := by
  obtain ⟨args, ptr, owners, after, scratch, d, src, r, b⟩ := bridge (mode := mode) (clip := clip) valid room
  have paid := NativeAlphabetCost14.accepts b.staged m cursor old.capacity fits
  have agreement := NativeAlphabetCost14.agrees b.staged m cursor old.capacity typedOwner
  rw [paid] at agreement
  refine ⟨args, b.prepared, b.ready, ?_, ?_⟩
  · have arg : args.accLoan = ptr := by
      have finished := b.finished
      unfold finish at finished
      obtain ⟨_, _, finished⟩ := Option.bind_eq_some_iff.mp finished
      obtain ⟨_, _, finished⟩ := Option.bind_eq_some_iff.mp finished
      obtain ⟨⟨_, _, _⟩, _, eq⟩ := Option.bind_eq_some_iff.mp finished
      cases eq
      rfl
    simp [run, b.borrowed, b.run_cost, paid, b.finished, arg]
  · cases h : MirPaidClassPublish14.domain m cursor typedOwner old.capacity mode with
    | mk admitted output =>
      rw [h] at agreement
      obtain ⟨admittedEq, outputEq⟩ := agreement
      exact congrArg₂ Journal.Receipt.mk admittedEq.symm outputEq.symm
private theorem copy_future {s scratch : State} {mode : Alphabet} {index : Nat} {src : Place}
    (copied : NativeAlphabetCost14.copy s mode index = some (scratch, src)) :
    NativeHistory14.Future s.owners scratch.owners := by
  unfold NativeAlphabetCost14.copy at copied
  obtain ⟨⟨p, intermediate⟩, reserved, copied⟩ := Option.bind_eq_some_iff.mp copied
  obtain ⟨items, _, copied⟩ := Option.bind_eq_some_iff.mp copied
  obtain ⟨bytes, _, eq⟩ := Option.bind_eq_some_iff.mp copied
  cases eq
  unfold NativeDomainOwners14.reserve at reserved
  split at reserved
  · contradiction
  · obtain ⟨⟨q, m⟩, allocated, eq⟩ := Option.bind_eq_some_iff.mp reserved
    cases eq
    exact NativeHistory14.allocated allocated

structure Denied (w : NativeClassStep14.Machine) (old : MirPaidClassUnion14.State) (mode : Alphabet)
    (m : Meter) (cursor typedOwner : Nat) (out : Result) : Prop where
  journal : ∃ halt : Journal.Halt,
    out.journal.output = .error halt ∧
    (MirPaidClassPublish14.domain m cursor typedOwner old.capacity mode).output = .error halt
  admitted : out.journal.admitted =
    (MirPaidClassPublish14.domain m cursor typedOwner old.capacity mode).admitted
  rawLength : out.rawLength = old.words.length
  rawCapacity : out.rawCapacity = old.capacity
  accPlace : out.accLoan.place = w.owner
  live : NativeFrameGuard14.LiveShared out.state.owners out.accLoan
  read : readShared out.state.bytes out.state.owners out.accLoan = some old.words
  future : NativeHistory14.Future w.heap.owners out.state.owners
  beforeCopy : m.bytes < 8 * (old.capacity + capacity mode) → out.state.bytes = w.heap.bytes
  afterCopy : 8 * (old.capacity + capacity mode) ≤ m.bytes →
    ∃ src : Place, src.address = header (nextIndex w.limit) ∧
      NativeNormalize14.read out.state.bytes out.state.owners src = some (MirAlphabet14.scalarIntervals mode)

/-- Both denial cuts return the live heap at the accepted prefix. The
accumulator remains readable and the copied scratch is visible once
its request was admitted. -/
theorem denied {cap : Nat} {f : Region} {kept : List Place} {w : NativeClassStep14.Machine}
    {old : MirPaidClassUnion14.State} {mode : Alphabet} {clip : Bool}
    (m : Meter) (cursor typedOwner : Nat) (valid : NativeClassStep14.Valid cap f kept w old)
    (room : mark mode (nextIndex w.limit) ≤ 2^64)
    (short : m.bytes < 8 * (old.capacity + capacity mode + capacity mode)) :
    ∃ out : Result, run m cursor w mode clip = some out ∧ Denied w old mode m cursor typedOwner out := by
  obtain ⟨args, ptr, owners, after, scratch, d, src, r, b⟩ := bridge (mode := mode) (clip := clip) valid room
  let cost := NativeAlphabetCost14.run m cursor old.capacity ⟨w.heap.bytes, owners⟩ mode (nextIndex w.limit)
  obtain ⟨paid, output⟩ := NativeAlphabetCost14.agrees b.staged m cursor old.capacity typedOwner
  have preserved := NativeAlphabetCost14.preserves_borrowed b.domain b.staged b.active.fence
    (NativeSuffix14.nextIndex_above _) (by rw [b.active.place]; simp) b.active.live b.reg b.read m cursor
  rw [b.raw] at preserved
  have proved :
      (∃ halt : Journal.Halt, cost.journal.output = .error halt) ∧
      NativeHistory14.Future w.heap.owners cost.state.owners ∧
      (m.bytes < 8 * (old.capacity + capacity mode) → cost.state.bytes = w.heap.bytes) ∧
      (8 * (old.capacity + capacity mode) ≤ m.bytes → ∃ x : Place, x.address = header (nextIndex w.limit) ∧
        NativeNormalize14.read cost.state.bytes cost.state.owners x = some (MirAlphabet14.scalarIntervals mode)) := by
    by_cases early : m.bytes < 8 * (old.capacity + capacity mode)
    · unfold cost
      rw [NativeAlphabetCost14.copy_denied m cursor old.capacity _ mode _ early]
      exact ⟨⟨_, rfl⟩, b.active.future, fun _ => rfl, fun h => False.elim (by omega)⟩
    · unfold cost
      rw [NativeAlphabetCost14.reserve_denied b.staged m cursor old.capacity (Nat.le_of_not_gt early) short]
      exact ⟨⟨_, rfl⟩, b.active.future.trans (copy_future b.staged.copied), fun h => False.elim (early h),
        fun _ => ⟨src, b.staged.source, b.staged.loaded⟩⟩
  obtain ⟨⟨halt, denied⟩, future, before, afterCut⟩ := proved
  let out : Result := ⟨cost.state, ptr, old.words.length, old.capacity, ⟨cost.journal.admitted, .error halt⟩⟩
  refine ⟨out, ?_, ⟨⟨halt, rfl, ?_⟩, paid, rfl, rfl, b.active.place, preserved.1, preserved.2,
    future, before, afterCut⟩⟩
  · simp only [run, b.borrowed, Bind.bind, Option.bind_some, b.run_cost]
    change (match cost.journal.output with | .error h => _ | .ok none => _ | .ok (some a) => _) = _
    rw [denied]
    rfl
  · change cost.journal.output.map _ = _ at output
    rw [denied] at output
    exact output.symm

end RegexRel.SourceMatch.Trust.NativeAlphabetStart14
