module

public import RegexRel.SourceMatch.Trust.NativeRangeBranch14
public import RegexRel.SourceMatch.Trust.NativeRangeFinish14

/-! Literal range member from an idle class accumulator to the back edge.
The decoded values at 34 and 53 choose the branch and constructor arguments.
The two endpoint owners remain live through the charge. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassRange14

open NativeClassUpdate14 (Result)
open NativeClassCleanup14 (Aggregates)
open NativeClassEntry14 (Loop)
open NativeClassCost14 (physical)
open NativeDomainOwners14 (State)
open NativeRangeRequest14 (token)
open NativeFrame14 (Region Stack)
open NativeSetCall14 (Value)
open NativeLoan14 (Place)
open NativeSuffix14 (Fence Space nextIndex)
open NativeClassEndpoints14 (markAfter Prepared)
open NativeRangeFinish14 (vacant Closed index paid)
open MirPaid14 (Meter)
open MirCharsetConstruct14 (endpoints)

structure Image (raw : ByteArray) (manifest : String) where
  cleanup : NativeClassCleanup14.Image raw manifest
  branch : NativeRangeBranch14.Image (cleanup.update.calls.raw.capture.image.splitOn "\n")
  code : ClassCompilation.Image cleanup.update.calls.raw.capture.image

def run (meter : Meter) (cursor cap : Nat) (f : Region) (s : Stack Value)
    (locals : Aggregates) (limit : Nat) (lo hi : Scalar) (a b : Nat × Nat)
    (u : State) (p : Place) (kept : List Place) : MirPaid14.Exec (Result × Aggregates) :=
  match NativeClassEndpoints14.prepare limit f locals lo hi a b u.bytes u.owners p kept with
  | none => MirPaid14.lift none
  | some out =>
    match NativeRangeBranch14.ordered f out.locals with
    | none => MirPaid14.lift none
    | some (x,y) => paid meter cursor cap f s out kept limit x y

def mark (limit : Nat) := NativeRangeSuffix14.mark (index limit)

def resultMark (limit : Nat) (old : MirPaidClassUnion14.State) :=
  NativeRangeCost14.bound (index limit) old

variable {cap limit : Nat} {f : Region} {s : Stack Value} {p : Place} {u : State}
  {locals : Aggregates} {kept : List Place} {lo hi : Scalar} {old : MirPaidClassUnion14.State}
  {a b : Nat × Nat}

theorem above (limit : Nat) : markAfter (markAfter limit) ≤ mark limit := by
  rw [mark,NativeRangeSuffix14.mark_eq,index]
  exact (NativeSuffix14.nextIndex_above _).trans (Nat.le_add_right _ _)

theorem branch (im : Image raw manifest) (loop : Loop cap f s u.bytes u.owners p kept)
    (fence : Fence u.bytes u.owners (p :: kept) limit)
    (empty : vacant f locals) (a b : Nat × Nat) (order : lo.val ≤ hi.val)
    (room : mark limit ≤ 2^64) (meter : Meter) (cursor : Nat) :
    ∃ out, Prepared cap f s limit locals lo hi a b u.bytes u.owners p kept out ∧
      (∃ mid, NativeFrame14.init cap f locals 34 out.first = some mid ∧
        NativeFrame14.init cap f mid 53 out.second = some out.locals) ∧
      NativeRangeBranch14.run f out.locals = some (.constructor lo hi,[49,52,53,57]) ∧
      run meter cursor cap f s locals limit lo hi a b u p kept =
        paid meter cursor cap f s out kept limit lo hi := by
  obtain ⟨out,e⟩ := NativeClassEndpoints14.prepare_bounded loop fence lo hi a b locals
    ((above _).trans room)
  obtain ⟨ordered,path,_⟩ := im.branch.reaches e order
  exact ⟨out,e,e.installation empty.2 empty.1,path,by rw [run,e.ran]; simp only [ordered]⟩

theorem reversed (loop : Loop cap f s u.bytes u.owners p kept)
    (fence : Fence u.bytes u.owners (p :: kept) limit)
    (locals : Aggregates) (a b : Nat × Nat) (order : hi.val < lo.val)
    (room : markAfter (markAfter limit) ≤ 2^64) (meter : Meter) (cursor : Nat) :
    ∃ out, Prepared cap f s limit locals lo hi a b u.bytes u.owners p kept out ∧
      NativeRangeBranch14.run f out.locals = some (.reversed lo hi,[49,52,53,56]) ∧
      run meter cursor cap f s locals limit lo hi a b u p kept = MirPaid14.lift none := by
  obtain ⟨out,e⟩ := NativeClassEndpoints14.prepare_bounded loop fence lo hi a b locals room
  obtain ⟨path,skip⟩ := NativeRangeBranch14.reversed e.bound e.firstLiteral e.secondLiteral order
  exact ⟨out,e,path,by rw [run,e.ran]; simp only [skip]⟩

theorem succeeds (im : Image raw manifest) (loop : Loop cap f s u.bytes u.owners p kept)
    (fence : Fence u.bytes u.owners (p :: kept) limit)
    (read : physical u.bytes u.owners p = some old)
    (empty : vacant f locals) (a b : Nat × Nat) (order : lo.val ≤ hi.val)
    (meter : Meter) (cursor owner : Nat)
    (room : Space (mark limit) (nextIndex (mark limit)) (old.words.length+1))
    (fits : MirPaidClassUnion14.peak (token lo hi) old [endpoints lo hi] ≤ meter.bytes) :
    ∃ r remaining typed,
      run meter cursor cap f s locals limit lo hi a b u p kept =
        ⟨[MirPaidClassUnion14.cut cursor (token lo hi) old [endpoints lo hi]], .ok (some (r,remaining))⟩ ∧
      MirClassFold14.step im.code.program owner old.words (token lo hi) [endpoints lo hi] = some typed ∧
      MirPaidClassUnion14.step meter im.code.program cursor owner old (token lo hi) [endpoints lo hi] =
        ⟨[MirPaidClassUnion14.cut cursor (token lo hi) old [endpoints lo hi]],
          .ok (some (MirPaidClassUnion14.after (token lo hi) old [endpoints lo hi] typed))⟩ ∧
      Closed cap f u p kept limit old lo hi r remaining typed := by
  obtain ⟨out,e,_,_,eq⟩ := branch im loop fence empty a b order
    (room.forward.trans room.endpoint) meter cursor
  obtain ⟨r,rem,t,native,typed,receipt,closed,_⟩ :=
    NativeRangeFinish14.succeeds (u := u) e read order im.cleanup im.code meter cursor owner room fits
  exact ⟨r,rem,t,eq.trans native,typed,receipt,closed⟩

theorem denied (im : Image raw manifest) (loop : Loop cap f s u.bytes u.owners p kept)
    (fence : Fence u.bytes u.owners (p :: kept) limit)
    (read : physical u.bytes u.owners p = some old)
    (empty : vacant f locals) (a b : Nat × Nat) (order : lo.val ≤ hi.val)
    (meter : Meter) (cursor owner : Nat)
    (room : mark limit ≤ 2^64) (size : 8 * (old.words.length+1) < 2^63)
    (short : meter.bytes < MirPaidClassUnion14.peak (token lo hi) old [endpoints lo hi]) :
    let event := MirPaidClassUnion14.cut cursor (token lo hi) old [endpoints lo hi]
    let halt : Journal.Halt := ⟨event, .member cursor :: meter.parents⟩
    run meter cursor cap f s locals limit lo hi a b u p kept = ⟨[],.error halt⟩ ∧
    MirPaidClassUnion14.step meter im.code.program cursor owner old (token lo hi) [endpoints lo hi] =
      ⟨[],.error halt⟩ := by
  obtain ⟨out,e,_,_,eq⟩ := branch im loop fence empty a b order room meter cursor
  rw [eq]
  exact NativeRangeFinish14.denied (u := u) e read order meter im.code.program cursor owner room size short

end RegexRel.SourceMatch.Trust.NativeClassRange14
