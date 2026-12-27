module

public import RegexRel.SourceMatch.Trust.NativeClassWalk14

/-! Replace the union phase of the paid cursor walk. The typed scanner
still owns the cursor. The native machine carries every class owner,
operand, loan and reservation. On a normal walk read out the final
physical accumulator before returning to the typed continuation. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassReplay14

open NativeClassScan14 (InputCell terminal)
open NativeClassWalk14 (Physical Returned scan walk)
open NativeFrame14 (Region Stack)
open NativeSetCall14 (Value)
open NativeClassCleanup14 (Aggregates)
open NativeLoan14 (Place)
open NativeDomainOwners14 (State)
open NativeClassCost14 (physical)
open MirPaidClassWalk14 (Walked Entered)
open MirPaid14 (Meter Exec lift)
open MatchRelB2MirEndpoint (Address)
open MirBorrow14 (Ref read)
open ParserSites (Result)
open NativeSuffix14 (nextIndex)

structure Image (raw : ByteArray) (manifest : String) where
  native : NativeClassSeries14.Image raw manifest
  sets : CharsetMatch.Image native.member.cleanup.update.calls.raw.capture.image
  parser : ClassAdmission12.Image (Artifact.rows native.member.cleanup.update.calls.raw.capture.image)
  esc : EscapeCursor13.Image (Artifact.rows native.member.cleanup.update.calls.raw.capture.image)

def load (raw : ByteArray) (manifest : String) : Option (Image raw manifest) := do
  let calls ← NativeSetCall14.load raw manifest
  let update ← NativeClassUpdate14.checkContinuations calls
  let cleanup ← NativeClassCleanup14.check update
  let text := cleanup.update.calls.raw.capture.image
  let rows := text.splitOn "\n"
  let branch ← NativeRangeBranch14.load rows
  let sets ← CharsetMatch.decode text
  let entry ← NativeClassBoot14.load rows
  let parser ← ClassAdmission12.load (Artifact.rows text)
  let esc ← EscapeCursor13.load (Artifact.rows text)
  return ⟨⟨⟨cleanup,branch,sets.norm.classes⟩,entry⟩,sets,parser,esc⟩

structure Caller where
  cap : Nat
  f : Region
  s : Stack Value
  locals : Aggregates
  u : State
  kept : List Place
  limit : Nat

structure Ready (c : Caller) : Prop where
  frame : NativeClassBoot14.ReadyFrame c.cap c.f c.s
  slots : NativeRangeFinish14.vacant c.f c.locals
  heap : NativeHeapGuard14.Valid c.u.bytes c.u.owners c.kept
  fence : NativeSuffix14.Fence c.u.bytes c.u.owners c.kept c.limit

def observe (out : Returned) : Exec (Result Walked) :=
  let w := out.machine
  MirPaid14.bind (lift (physical w.heap.bytes w.heap.owners w.owner)) (terminal out.exit)

variable (im : Image raw manifest) (a : Address) (r : Ref) (start fuel owner : Nat)
  (seen : Bool) (cell : InputCell) (m : Meter) (c : Caller)

def plan := scan im.parser im.sets.norm.classes.sh.esc.cls im.esc a r start fuel owner seen cell

def execute : Exec Returned :=
  match NativeClassBoot14.run c.cap c.f c.s c.u.bytes c.u.owners (nextIndex c.limit) with
  | none => lift none
  | some out =>
    walk im.parser im.sets.norm.classes.sh.esc.cls im.esc a r start m c.cap c.f c.kept
      fuel owner seen (NativeClassSeries14.initial c.limit out c.locals) cell

def fits : Prop :=
  NativeClassSpace14.bound (c.limit+32) 0 (plan im a r start fuel owner seen cell).ops < 2^63

theorem walk_eq (ready : Ready c) (space : fits im a r start fuel owner seen cell c) :
    MirPaid14.bind (execute im a r start fuel owner seen cell m c) observe =
      MirPaidClassWalk14.walk m im.parser im.sets.norm.classes.sh.esc.cls im.esc
        im.native.member.code.program a r start fuel owner seen ⟨[],0⟩ cell := by
  obtain ⟨ordered,model⟩ := NativeClassWalk14.factor im.parser im.sets.norm.classes.sh.esc.cls
    im.esc a r start im.sets m im.native.member.code.program fuel owner seen ⟨[],0⟩ cell
  obtain ⟨boot,ran,_,agreement⟩ := NativeClassSeries14.enter (u := c.u) im.native m start owner
    ready.frame ready.slots ready.heap ready.fence ordered space
  rw [model,execute,ran]
  dsimp only
  rw [NativeClassWalk14.interleave]
  dsimp only [NativeClassWalk14.projected]
  rcases agreement with ⟨paid,w,v,done⟩ | ⟨_,_,_,_,_,_,_,_,_,_,stop,halt⟩
  · rw [done.actual,done.model]
    have decoded := done.valid.read
    simp only [MirPaid14.bind,Journal.Receipt.bind,Journal.Receipt.prepend,NativeClassWalk14.finish,
      MirPaid14.pure,Journal.Receipt.pure,observe,decoded,lift,List.append_nil,List.nil_append]
  · rw [stop,halt]
    rfl

def afterOpen (im : Image raw manifest) (m : Meter) (a : Address) (r : Ref) (start owner : Nat)
    (cell : InputCell) (c : Caller) : Exec (Result Entered) :=
  MirPaid14.bind (lift (read cell r)) fun s =>
  MirPaid14.bind (lift (MirClassHead14.negate im.parser im.sets.norm.classes.sh.esc.cls cell r)) fun head =>
  MirPaid14.bind (MirPaid14.bind (execute im a r start (s.input.toList.length+1) owner false head.cell m c)
    observe) (fun x => MirPaid14.pure (x.map (fun result => ⟨head.chosen,result⟩)))

def sufficient (im : Image raw manifest) (a : Address) (r : Ref) (start owner : Nat)
    (cell : InputCell) (c : Caller) : Prop :=
  ∀ s, read cell r = some s → ∀ head,
    MirClassHead14.negate im.parser im.sets.norm.classes.sh.esc.cls cell r = some head →
    fits im a r start (s.input.toList.length+1) owner false head.cell c

theorem afterOpen_eq (ready : Ready c) (space : sufficient im a r start owner cell c) :
    afterOpen im m a r start owner cell c =
    MirPaidClassWalk14.afterOpen m im.parser im.sets.norm.classes.sh.esc.cls im.esc
      im.native.member.code.program a r start owner cell := by
  rw [afterOpen,MirPaidClassWalk14.afterOpen]
  cases rc : read cell r with
  | none => simp
  | some s =>
    cases nh : MirClassHead14.negate im.parser im.sets.norm.classes.sh.esc.cls cell r with
    | none => simp
    | some head =>
      simp only [MirPaid14.lift_some]
      rw [walk_eq im a r start _ owner false head.cell m c ready (space s rc head nh)]
      rfl

end RegexRel.SourceMatch.Trust.NativeClassReplay14
