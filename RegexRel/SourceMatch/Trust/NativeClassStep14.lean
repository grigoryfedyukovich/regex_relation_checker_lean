module

public import RegexRel.SourceMatch.Trust.NativeClassRange14
public import RegexRel.SourceMatch.Trust.NativeClassRequests14
public import RegexRel.SourceMatch.Trust.NativeClassBoot14

/-! A single native back edge, parametrized by a decoded member. The two
branches expose one invariant and exactly the same typed reservation cut.
A denied step requires storage only for operands already evaluated. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassStep14

open NativeFrame14 (Region Stack)
open NativeSetCall14 (Value)
open NativeLoan14 (Place)
open NativeClassCleanup14 (Aggregates)
open NativeClassEntry14 (Loop)
open NativeClassCost14 (physical)
open NativeSuffix14 (Fence Space nextIndex endAddress)
open NativeDomainOwners14 (State)
open MirNormalization14 (WordInterval)
open MirCharsetConstruct14 (endpoints)
open MirPaid14 (Meter Exec)
open RegexSourceLanguage (ClassToken ClassItem)

inductive Member where
  | unit (tok : ClassToken) (words : List WordInterval)
  | range (l r : ClassToken) (lo hi : Scalar) (a b : Nat × Nat)

def Member.item : Member → ClassItem
  | .unit tok _ => .unit tok
  | .range l r .. => .range l r

def Member.incoming : Member → List WordInterval
  | .unit _ words => words
  | .range _ _ lo hi .. => [endpoints lo hi]

def Member.ordered : Member → Prop
  | .unit .. => True
  | .range _ _ lo hi .. => lo.val ≤ hi.val

def Member.issued : Member → Nat
  | .unit .. => 2
  | .range .. => 5

def Member.before (limit : Nat) : Member → Nat
  | .unit tok words => NativeClassRequests14.itemMark limit tok words
  | .range .. => NativeClassRange14.mark limit

def Member.after (limit : Nat) (old : MirPaidClassUnion14.State) (x : Member) : Nat :=
  endAddress (nextIndex (x.before limit)) (old.words.length+x.incoming.length)

def Member.cost (x : Member) (old : MirPaidClassUnion14.State) : Nat :=
  MirPaidClassUnion14.peak x.item old x.incoming

def Member.event (x : Member) (cursor : Nat) (old : MirPaidClassUnion14.State) :=
  MirPaidClassUnion14.cut cursor x.item old x.incoming

/-- Storage side condition for a single member. The journal decides
admission. No output reservation is required when it refuses. -/
structure Room (meter : Meter) (limit : Nat) (old : MirPaidClassUnion14.State) (x : Member) : Prop where
  source : x.before limit < 2^63
  size : 8*(old.words.length+x.incoming.length) < 2^63
  admitted : x.cost old ≤ meter.bytes → x.after limit old < 2^63

structure Machine where
  heap : State
  owner : Place
  stack : Stack Value
  locals : Aggregates
  limit : Nat

structure Valid (cap : Nat) (f : Region) (kept : List Place)
    (w : Machine) (old : MirPaidClassUnion14.State) : Prop where
  loop : Loop cap f w.stack w.heap.bytes w.heap.owners w.owner kept
  fence : Fence w.heap.bytes w.heap.owners (w.owner :: kept) w.limit
  read : physical w.heap.bytes w.heap.owners w.owner = some old
  vacant : NativeRangeFinish14.vacant f w.locals

def next (r : NativeClassUpdate14.Result) (locals : Aggregates) (limit : Nat) : Machine :=
  ⟨⟨r.bytes,r.memory⟩,r.owner,r.stack,locals,limit⟩

def advance (meter : Meter) (cursor cap : Nat) (f : Region) (w : Machine) (x : Member)
    (kept : List Place) : Exec Machine :=
  match physical w.heap.bytes w.heap.owners w.owner with
  | none => MirPaid14.lift none
  | some old =>
    let mark := x.after w.limit old
    match x with
    | .unit tok words =>
      MirPaid14.bind (NativeClassRequests14.run meter cursor cap f w.stack w.limit tok words
        w.heap.bytes w.heap.owners w.owner kept)
        (fun out => MirPaid14.pure (next out w.locals mark))
    | .range _ _ lo hi a b =>
      MirPaid14.bind (NativeClassRange14.run meter cursor cap f w.stack w.locals w.limit
        lo hi a b w.heap w.owner kept)
        (fun (out,rem) => MirPaid14.pure (next out rem mark))

variable {cap cursor owner limit : Nat} {f : Region} {kept : List Place}
  {w : Machine} {old : MirPaidClassUnion14.State} {x : Member} {meter : Meter}

theorem space_of_end {n : Nat} (fits : endAddress (nextIndex limit) n < 2^63) :
    Space limit (nextIndex limit) n := by
  unfold endAddress at fits
  apply Space.atNext
  · omega
  · unfold endAddress; omega
  · omega

theorem Room.dest (room : Room meter limit old x) (yes : x.cost old ≤ meter.bytes) :
    Space (x.before limit) (nextIndex (x.before limit)) (old.words.length+x.incoming.length) :=
  space_of_end (room.admitted yes)

theorem succeeds (im : NativeClassRange14.Image raw manifest) (cursor owner : Nat)
    (valid : Valid cap f kept w old) (order : x.ordered)
    (room : Room meter w.limit old x) (yes : x.cost old ≤ meter.bytes) :
    ∃ actual typed,
      advance meter cursor cap f w x kept = ⟨[x.event cursor old],.ok (some actual)⟩ ∧
      MirClassFold14.step im.code.program owner old.words x.item x.incoming = some typed ∧
      MirPaidClassUnion14.step meter im.code.program cursor owner old x.item x.incoming =
        ⟨[x.event cursor old],.ok (some (MirPaidClassUnion14.after x.item old x.incoming typed))⟩ ∧
      Valid cap f kept actual (MirPaidClassUnion14.after x.item old x.incoming typed) ∧
      actual.limit = x.after w.limit old ∧
      NativeHistory14.Future w.heap.owners actual.heap.owners ∧
      actual.heap.owners.nextId = w.heap.owners.nextId + x.issued := by
  cases x with
  | unit tok words =>
    obtain ⟨out,t,native,step,paid,obs,loop,fence,future,counter,_⟩ :=
      NativeClassRequests14.succeeds im.cleanup.update im.code meter cursor owner tok words
        valid.loop valid.fence valid.read (space_of_end room.source) (room.dest yes) yes
    refine ⟨next out w.locals (NativeClassRequests14.resultMark w.limit tok words old),t,?_,
      step,paid,⟨loop,fence,obs,valid.vacant⟩,rfl,future,counter⟩
    rw [advance,valid.read]
    simp only [native]
    rfl
  | range l r lo hi a b =>
    obtain ⟨out,rem,t,native,step,paid,closed⟩ :=
      NativeClassRange14.succeeds (u := w.heap) (lo := lo) (hi := hi)
        im valid.loop valid.fence valid.read valid.vacant a b order meter cursor owner
        (room.dest yes) yes
    refine ⟨next out rem (NativeClassRange14.resultMark w.limit old),t,?_,step,paid,
      ⟨closed.loop,closed.fence,closed.observed,closed.stack⟩,rfl,closed.future,closed.counter⟩
    rw [advance,valid.read]
    simp only [native]
    rfl

theorem denied (im : NativeClassRange14.Image raw manifest) (cursor owner : Nat)
    (valid : Valid cap f kept w old) (order : x.ordered)
    (room : Room meter w.limit old x) (short : meter.bytes < x.cost old) :
    let halt : Journal.Halt := ⟨x.event cursor old, .member cursor :: meter.parents⟩
    advance meter cursor cap f w x kept = ⟨[],.error halt⟩ ∧
    MirPaidClassUnion14.step meter im.code.program cursor owner old x.item x.incoming =
      ⟨[],.error halt⟩ := by
  cases x with
  | unit tok words =>
    obtain ⟨_,_,_,_,native,typed,_⟩ := NativeClassRequests14.denied meter im.code.program cursor
      owner tok words valid.loop valid.fence valid.read (space_of_end room.source) room.size short
    refine ⟨?_,typed⟩
    rw [advance,valid.read]
    simp only [native]
    rfl
  | range l r lo hi a b =>
    obtain ⟨native,typed⟩ := NativeClassRange14.denied (u := w.heap) (lo := lo) (hi := hi)
      im valid.loop valid.fence valid.read valid.vacant a b order meter cursor owner
      (Nat.le_trans (Nat.le_of_lt room.source) (by decide)) room.size short
    refine ⟨?_,typed⟩
    rw [advance,valid.read]
    simp only [native]
    rfl

end RegexRel.SourceMatch.Trust.NativeClassStep14
