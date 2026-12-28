module

public import RegexRel.SourceMatch.Trust.NativeClassRefusal14

/-! A refusal-aware evaluator exposes the native state behind the same
paid receipt. The journal is unchanged by observation. Growth reports
the byte heap and registry projection for the current buffer, including
its epoch. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassRefusalCapture14

open NativeClassReplay14 (Caller Image)
open NativeClassStep14 (Member Machine)
open NativeClassEnd14 (ReturnedClass)
open NativeFrame14 (Stack)
open NativeDomainOwners14 (State)
open NativeLoan14 (Place)
open MirPaid14 (Exec Meter lift)
open NativeSuffix14 (header data nextIndex endAddress)

structure Snapshot where
  state : State
  places : List Place
  limit : Nat

structure Observed (α : Type) where
  receipt : Exec α
  live : Option Snapshot

def plain (r : Exec α) : Observed α := ⟨r,none⟩

def bind (r : Observed α) (k : α → Observed β) : Observed β :=
  match r.receipt.output with
  | .error h => ⟨⟨r.receipt.admitted,.error h⟩,r.live⟩
  | .ok none => ⟨(lift none).prepend r.receipt.admitted,none⟩
  | .ok (some a) =>
    let next := k a
    ⟨next.receipt.prepend r.receipt.admitted,next.live⟩

theorem bind_receipt (r : Observed α) (k : α → Observed β) :
    (bind r k).receipt = MirPaid14.bind r.receipt (fun a => (k a).receipt) := by
  rcases r with ⟨⟨paid, result | option⟩, live⟩
  · rfl
  · cases option <;> rfl

def member (c : Caller) (w : NativeClassStep14.Machine) : NativeClassStep14.Member → Option Snapshot
  | .unit token words => do
    let (q,bytes,owners) ← NativeClassRequests14.prepare w.limit token words w.heap.bytes w.heap.owners
      w.owner c.kept
    return ⟨⟨bytes,owners⟩,q :: w.owner :: c.kept,NativeClassRequests14.itemMark w.limit token words⟩
  | .range _ _ lo hi a b => do
    let endpoints ← NativeClassEndpoints14.prepare w.limit c.f w.locals lo hi a b
      w.heap.bytes w.heap.owners w.owner c.kept
    let (l,h) ← NativeRangeBranch14.ordered c.f endpoints.locals
    let i := NativeRangeFinish14.index w.limit
    let kept := endpoints.second.owner :: endpoints.first.owner :: c.kept
    let (frame,after) ← NativeEarlyClass14.prepare c.cap c.f w.stack
      ⟨endpoints.bytes,endpoints.memory⟩ kept (NativeRangeSuffix14.layout i) l h
    let .owned q ← (frame (c.f.base + NativeClassUpdate14.Kind.range.itemOwner)).value | none
    return ⟨after,q :: w.owner :: kept,NativeRangeSuffix14.mark i⟩

def members (m : Meter) (cursor : Nat) (c : Caller) :
    List NativeClassStep14.Member → NativeClassStep14.Machine → Observed NativeClassStep14.Machine
  | [], w => plain (MirPaid14.pure w)
  | x :: xs, w =>
    let one := NativeClassStep14.advance m cursor c.cap c.f w x c.kept
    let observed : Observed NativeClassStep14.Machine :=
      ⟨one,match one.output with | .error _ => member c w x | .ok _ => none⟩
    bind observed (members m cursor c xs)

theorem members_receipt (m : Meter) (cursor : Nat) (c : Caller) (ops : List NativeClassStep14.Member)
    (w : NativeClassStep14.Machine) :
    (members m cursor c ops w).receipt = NativeClassJournal14.run m cursor c.cap c.f c.kept ops w := by
  induction ops generalizing w with
  | nil => rfl
  | cons _ _ ih =>
    simp only [members, bind_receipt, NativeClassJournal14.run]
    congr 1
    funext next
    exact ih next

def domain (w : NativeClassStep14.Machine) (c : Caller) (mode : Alphabet)
    (r : NativeAlphabetStart14.Result) : Option Snapshot := do
  match r.journal.output with
  | .error ⟨.close _ ⟨.copyDomain,_⟩,_⟩ => return ⟨r.state,w.owner :: c.kept,w.limit⟩
  | .error ⟨.close _ ⟨.reserveDomain,_⟩,_⟩ =>
    let i := nextIndex w.limit
    let src ← NativeCensusRegistry14.current r.state.owners (header i)
    return ⟨r.state,src :: w.owner :: c.kept,endAddress i (NativeDotDomain14.capacity mode)⟩
  | _ => none

def growing (w : NativeClassStep14.Machine) (c : Caller) (limit : Nat) (args : NativeAlphabetHeld14.Arguments)
    (p : NativeAlphabetGrowth14.Prepared) (g : NativeGrow14.State) : Option Snapshot := do
  let memory ← NativeAlphabetReturn14.publish p g
  return ⟨⟨g.bytes,memory⟩,NativeAlphabetReturn14.resultPlace p g :: w.owner :: args.domain :: c.kept,limit⟩

def binary (m : Meter) (cursor : Nat) (c : Caller) (w : NativeClassStep14.Machine) (start close : Nat)
    (mode : Alphabet) (clip : Bool) (args : NativeAlphabetHeld14.Arguments) :
    Observed NativeClassDeliver14.Delivered :=
  match NativeClassCost14.physical w.heap.bytes w.heap.owners w.owner with
  | none => plain (lift none)
  | some v =>
    let i := NativeClassGates14.index w mode
    let bank := NativeGrowSuffix14.plan (data i) (NativeAlphabetGrowthEntry14.bound clip mode v.words) 0
    let limit := NativeClassDeliver14.mark clip mode v.words i
    match NativeAlphabetGrowth14.prepare clip args.state args.frame c.kept i bank with
    | none => plain (lift none)
    | some p =>
      let pushed := NativeAlphabetJournal14.run m cursor clip p
      let observed : Observed NativeGrow14.State :=
        ⟨pushed.journal, match pushed.journal.output with
         | .error _ => growing w c limit args p pushed.state
         | .ok _ => none⟩
      bind observed fun g =>
        let final := NativeClassGates14.release m cursor c.cap c.f w start close clip args p limit v.capacity g
        ⟨final,match final.output with | .error _ => growing w c limit args p g | .ok _ => none⟩

theorem binary_receipt (m : Meter) (cursor : Nat) (c : Caller) (w : NativeClassStep14.Machine)
    (start close : Nat) (mode : Alphabet) (clip : Bool) (args : NativeAlphabetHeld14.Arguments) :
    (binary m cursor c w start close mode clip args).receipt =
      NativeClassGates14.binary m cursor c w start close mode clip args := by
  cases physically : NativeClassCost14.physical w.heap.bytes w.heap.owners w.owner with
  | none => simp [binary, NativeClassGates14.binary, physically, plain]
  | some v =>
    let i := NativeClassGates14.index w mode
    let bank := NativeGrowSuffix14.plan (data i) (NativeAlphabetGrowthEntry14.bound clip mode v.words) 0
    cases prepared : NativeAlphabetGrowth14.prepare clip args.state args.frame c.kept i bank with
    | none => simp [binary, NativeClassGates14.binary, physically, i, bank, prepared, plain]
    | some p => simp [binary, NativeClassGates14.binary, physically, i, bank, prepared, bind_receipt]

def publish (m : Meter) (cursor : Nat) (c : Caller) (w : NativeClassStep14.Machine) (start close : Nat)
    (mode : Alphabet) (clip : Bool) : Observed NativeClassDeliver14.Delivered :=
  let observed := match NativeAlphabetStart14.run m cursor w mode clip with
    | none => plain (lift none)
    | some r => ⟨r.journal,domain w c mode r⟩
  bind observed (binary m cursor c w start close mode clip)

theorem publish_receipt (m : Meter) (cursor : Nat) (c : Caller) (w : NativeClassStep14.Machine)
    (start close : Nat) (mode : Alphabet) (clip : Bool) :
    (publish m cursor c w start close mode clip).receipt = NativeClassGates14.run m cursor c w start close mode clip := by
  cases ran : NativeAlphabetStart14.run m cursor w mode clip <;>
    simp [publish, NativeClassGates14.run, NativeClassGates14.enter, ran, bind_receipt, plain, binary_receipt]

open NativeClassScan14 (InputCell)
open MirBorrow14 (Ref)
open MirCursor14 (Cursor)
open RegexSourceLanguage (Policy)
open MatchRelB2MirEndpoint (Address)
open RustParserStream (currentOffset)

def finish (m : Meter) (c : Caller) (s : Cursor Policy) (start : Nat) (invert : Bool)
    (out : NativeClassWalk14.Returned) : Observed ReturnedClass :=
  match out.exit with
  | none => plain (lift none)
  | some (.error fault) => plain (lift ((NativeClassAbort14.run c.cap c.f out.machine).map
      (ReturnedClass.error fault)))
  | some (.ok (last,stop)) =>
    bind (publish m start c out.machine (currentOffset s.input start)
      (NativeClassEnd14.closeByte s stop) s.config.alphabet (!invert)) fun delivered =>
        plain (MirPaid14.pure (.ok last stop delivered))

theorem finish_receipt (m : Meter) (c : Caller) (s : Cursor Policy) (start : Nat) (invert : Bool)
    (out : NativeClassWalk14.Returned) :
    (finish m c s start invert out).receipt = NativeClassEnd14.finish m c s start invert out := by
  cases out with
  | mk w exit =>
    cases exit with
    | none => rfl
    | some branch => cases branch <;> simp [finish, NativeClassEnd14.finish, plain, bind_receipt, publish_receipt]

def replay (im : Image raw manifest) (a : Address) (r : Ref) (start fuel owner : Nat)
    (cell : InputCell) (m : Meter) (c : Caller) : Observed NativeClassWalk14.Returned :=
  match NativeClassBoot14.run c.cap c.f c.s c.u.bytes c.u.owners (nextIndex c.limit) with
  | none => plain (lift none)
  | some boot =>
    let plan := NativeClassReplay14.plan im a r start fuel owner false cell
    bind (members m start c plan.ops (NativeClassSeries14.initial c.limit boot c.locals)) fun w =>
      plain (NativeClassWalk14.finish plan.exit w)

theorem replay_receipt (im : Image raw manifest) (a : Address) (r : Ref) (start fuel owner : Nat)
    (cell : InputCell) (m : Meter) (c : Caller) :
    (replay im a r start fuel owner cell m c).receipt = NativeClassReplay14.execute im a r start fuel owner false cell m c := by
  cases ran : NativeClassBoot14.run c.cap c.f c.s c.u.bytes c.u.owners (nextIndex c.limit) with
  | none => simp [replay, NativeClassReplay14.execute, ran, plain]
  | some boot =>
    simp only [replay, NativeClassReplay14.execute, ran, bind_receipt, members_receipt, plain]
    rw [NativeClassWalk14.interleave]
    rfl

def parser (im : Image raw manifest) (m : Meter) (a : Address) (r : Ref) (start owner : Nat)
    (cell : InputCell) (c : Caller) : Observed ReturnedClass :=
  bind (plain (lift (MirBorrow14.read cell r))) fun before =>
  bind (plain (lift (MirClassHead14.negate im.parser im.sets.norm.classes.sh.esc.cls cell r))) fun head =>
  bind (plain (lift (MirBorrow14.read head.cell r))) fun after =>
    bind (replay im a r start (before.input.toList.length+1) owner head.cell m c) (finish m c after start head.chosen)

theorem parser_receipt (im : Image raw manifest) (m : Meter) (a : Address) (r : Ref) (start owner : Nat)
    (cell : InputCell) (c : Caller) :
    (parser im m a r start owner cell c).receipt = NativeClassParser14.run im m a r start owner cell c := by
  simp only [parser, NativeClassParser14.run, NativeClassParser14.walk, bind_receipt, plain,
    replay_receipt, finish_receipt]

def atom (im : NativeAtomClass14.Image raw manifest) (m : Meter) (a : Address) (r : Ref)
    (owner : Nat) (cell : InputCell) (c : Caller) : Observed ReturnedClass :=
  bind (plain (lift (NativeAtomClass14.dispatch im r cell))) fun call =>
    parser im.cls.parser m a r call.start owner call.cell c

theorem atom_receipt (im : NativeAtomClass14.Image raw manifest) (m : Meter) (a : Address) (r : Ref)
    (owner : Nat) (cell : InputCell) (c : Caller) :
    (atom im m a r owner cell c).receipt = NativeAtomClass14.run im m a r owner cell c := by
  simp only [atom, NativeAtomClass14.run, NativeClassPinned14.run, bind_receipt, plain, parser_receipt]

end RegexRel.SourceMatch.Trust.NativeClassRefusalCapture14
