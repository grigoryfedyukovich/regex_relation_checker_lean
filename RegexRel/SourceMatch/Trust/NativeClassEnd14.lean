module

public import RegexRel.SourceMatch.Trust.NativeClassCompare14
public import RegexRel.SourceMatch.Trust.NativeClassAbort14
public import RegexRel.SourceMatch.Trust.NativeClassSpan14

/-! Resolve the terminal edge. Diagnostics return through the common
drop. A closing bracket runs the physical publication, with the actual
byte index of the bracket as the argument to checked addition. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassEnd14

open NativeClassReplay14 (Caller)
open NativeClassExit14 (Live)
open NativeClassWalk14 (Returned)
open NativeClassJournal14 (Op)
open NativeClassDeliver14 (Delivered)
open NativeClassScan14 (InputCell)
open MirPaid14 (Meter Exec lift)
open MirPaidClassUnion14 (State)
open MirPaidClassWalk14 (Walked)
open MirCursor14 (Cursor)
open RegexSourceLanguage (Policy)
open RustParserStream (currentOffset)
open ParserSites (Result Fault)

inductive ReturnedClass where
  | error (fault : Fault) (cleaned : NativeClassAbort14.Result)
  | ok (last : InputCell) (stop : Nat) (delivered : Delivered)

structure View where
  last : InputCell
  stop : Nat
  rows : List Interval

def keep (last : InputCell) (stop : Nat) (rows : List Interval) : Exec (Result View) :=
  MirPaid14.pure (.ok ⟨last,stop,rows⟩)

def view : ReturnedClass → Exec (Result View)
  | .error fault _ => MirPaid14.pure (.error fault)
  | .ok last stop d => MirPaid14.bind (NativeClassCompare14.observe d) (keep last stop)

def closeByte (s : Cursor Policy) (stop : Nat) := currentOffset s.input (stop-1)

def finish (m : Meter) (c : Caller) (s : Cursor Policy) (start : Nat) (invert : Bool)
    (out : Returned) : Exec ReturnedClass :=
  match out.exit with
  | none => lift none
  | some (.error fault) =>
    lift ((NativeClassAbort14.run c.cap c.f out.machine).map (ReturnedClass.error fault))
  | some (.ok (last,stop)) =>
    MirPaid14.bind (NativeClassGates14.run m start c out.machine (currentOffset s.input start)
      (closeByte s stop) s.config.alphabet (!invert)) fun d => MirPaid14.pure (.ok last stop d)

def model (m : Meter) (code : ClassCompilation.Program) (start owner : Nat)
    (mode : Alphabet) (invert : Bool) : Result Walked → Exec (Result View)
  | .error fault => MirPaid14.pure (.error fault)
  | .ok result =>
    MirPaid14.bind (MirPaid14.bind
      (MirPaidClassPublish14.run m code start owner mode invert result.value) NativeClassCompare14.typed)
        (keep result.cell result.stop)

theorem observed (x : Exec Delivered) (last : InputCell) (stop : Nat) :
    MirPaid14.bind (MirPaid14.bind x (fun d => MirPaid14.pure (ReturnedClass.ok last stop d))) view =
      MirPaid14.bind (MirPaid14.bind x NativeClassCompare14.observe) (keep last stop) := by
  rw [NativeClassWalk14.bind_assoc,NativeClassWalk14.bind_assoc]
  simp only [MirPaid14.pure_bind,view]

theorem terminal (m : Meter) (code : ClassCompilation.Image mir) (start owner : Nat)
    (s : Cursor Policy) (invert : Bool) {c : Caller} {ops : List Op}
    {out : Returned} {v : State} (live : Live c ops out.machine v)
    (locals : NativeClassReturn14.Locals c.cap c.f out.machine.stack out.machine.owner)
    (endpoint : ∀ last stop, out.exit = some (.ok (last,stop)) → closeByte s stop+1 < 2^64)
    (room : NativeClassGates14.enough out.machine v s.config.alphabet (!invert)) :
    MirPaid14.bind (finish m c s start invert out) view =
      MirPaid14.bind (NativeClassReplay14.observe out)
        (model m code.program start owner s.config.alphabet invert) := by
  simp only [NativeClassReplay14.observe,live.valid.read,MirPaid14.lift_some,finish]
  cases e : out.exit with
  | none => rfl
  | some result =>
    cases result with
    | error fault =>
      obtain ⟨cleaned,ran,_⟩ := NativeClassAbort14.succeeds live.valid
      rw [ran]
      rfl
    | ok pair =>
      obtain ⟨last,stop⟩ := pair
      rw [observed,NativeClassCompare14.agrees m code start owner live locals (endpoint last stop e) room,
        Bool.not_not]
      rfl

end RegexRel.SourceMatch.Trust.NativeClassEnd14
