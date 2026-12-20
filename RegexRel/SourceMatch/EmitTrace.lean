module

public import RegexRel.SourceMatch.EmitPolicy

/-! The observation here is at the print-call boundary, in invocation
order. An external service describes each call's committed prefix. A
returned call can still have short delivery. A panic records the last
attempted call with no ordinary ExitCode. Panic-hook output and the
operating system's later treatment of buffered data are external. -/

@[expose] public section
namespace RegexRel.SourceMatch.Emit

open MatchRelG3CliControl (OutputChannel)
open MatchCLI (Rule Status Process)

/-- run bb21, bb107, bb125 and main bb20. Each is reached at most once
per Match command, so the service can distinguish every invocation. -/
inductive Site where
  | header | json | text | diagnostic
  deriving DecidableEq, Repr

def Site.channel : Site → OutputChannel
  | .diagnostic => .stderr
  | _ => .stdout

def body (json : Bool) : Site := if json then .json else .text

theorem body_stdout (json : Bool) : (body json).channel = .stdout := by
  cases json <;> rfl

inductive Fault where
  | brokenPipe | otherWrite | panic
  deriving DecidableEq, Repr

/-- A write service models the aggregate result of a single _print or
_eprint call. Counts above frame length saturate at frame length. -/
inductive Receipt where
  | delivered
  | short (count : Nat)
  | abort (why : Fault) (count : Nat)
  deriving DecidableEq, Repr

def Receipt.bytes (frame : ByteArray) : Receipt → ByteArray
  | .delivered => frame
  | .short n | .abort _ n => frame.extract 0 n

def Receipt.fault : Receipt → Option Fault
  | .abort f _ => some f
  | _ => none

abbrev Service := Site → ByteArray → Receipt

def good : Service := fun _ _ => .delivered

inductive Action where
  | write (site : Site) (frame : ByteArray)
  | analyze
  | debugArgs
  | render (json : Bool)
  | policy (rule : Rule) (verdict : Status)

def response (io : Service) : Action → Receipt
  | .write site bytes => io site bytes
  | _ => .delivered

/-- The continuation runs only when the call returns. An unavailable
computation preserves its earlier calls, without a fabricated exit. -/
inductive Script where
  | step (action : Action) (next : Unit → Script)
  | exit (code : UInt8)
  | unavailable

inductive Stop where
  | exit (code : UInt8)
  | abort (why : Fault)
  | unavailable
  deriving DecidableEq, Repr

abbrev Event := Action × Receipt

structure Trace where
  events : List Event
  stop : Stop

def Trace.push (a : Action) (r : Receipt) (t : Trace) : Trace :=
  ⟨(a, r) :: t.events, t.stop⟩

def play (io : Service) : Script → Trace
  | .exit code => ⟨[], .exit code⟩
  | .unavailable => ⟨[], .unavailable⟩
  | .step a k =>
    let r := response io a
    match r.fault with
    | some f => ⟨[(a,r)], .abort f⟩
    | none => Trace.push a r (play io (k ()))

def stream (channel : OutputChannel) : List Event → ByteArray
  | [] => ByteArray.empty
  | (.write site frame,r) :: es =>
    if site.channel = channel then r.bytes frame ++ stream channel es
    else stream channel es
  | _ :: es => stream channel es

def observe (t : Trace) : Option Process :=
  match t.stop with
  | .exit code => some ⟨code, stream .stdout t.events, stream .stderr t.events⟩
  | _ => none

theorem committed_prefix (frame : ByteArray) (r : Receipt) :
    ∃ rest, r.bytes frame ++ rest = frame := by
  cases r with
  | delivered => exact ⟨.empty, ByteArray.append_empty⟩
  | short n | abort _ n =>
    refine ⟨frame.extract (min n frame.size) frame.size, ?_⟩
    change frame.extract 0 n ++ _ = _
    by_cases h : n ≤ frame.size
    · rw [Nat.min_eq_left h, ByteArray.extract_append_extract, Nat.zero_min, Nat.max_eq_right h,
        ByteArray.extract_zero_size]
    · have hh := Nat.le_of_not_ge h
      rw [Nat.min_eq_right hh]
      simpa [Nat.max_eq_left hh] using (ByteArray.extract_zero_max_size (a := frame) (i := n))

theorem short_size (frame : ByteArray) {n : Nat} (h : n < frame.size) :
    (Receipt.bytes frame (.short n)).size = n ∧ Receipt.bytes frame (.short n) ≠ frame := by
  have sz : (Receipt.bytes frame (.short n)).size = n := by
    rw [Receipt.bytes, ByteArray.size_extract, Nat.min_eq_left h.le, Nat.sub_zero]
  refine ⟨sz, fun eq => ?_⟩
  rw [eq] at sz
  exact h.ne sz.symm

theorem receipt_good (a : Action) : response good a = .delivered := by cases a <;> rfl

theorem step_good (a : Action) (k : Unit → Script) :
    play good (.step a k) = Trace.push a .delivered (play good (k ())) := by
  rw [play, receipt_good]
  rfl

theorem step_abort {io : Service} {site : Site} {frame : ByteArray} {f : Fault} {n : Nat}
    (h : io site frame = .abort f n) (k : Unit → Script) :
    play io (.step (.write site frame) k) =
      ⟨[(.write site frame, .abort f n)], .abort f⟩ := by
  rw [play, response, h]
  rfl

theorem abort_no_exit (t : Trace) {f : Fault} (stopped : t.stop = .abort f) :
    observe t = none := by rw [observe, stopped]

theorem step_return {io : Service} {a : Action} (h : (response io a).fault = none)
    (k : Unit → Script) :
    play io (.step a k) = Trace.push a (response io a) (play io (k ())) := by
  rw [play]
  simp only [h]

end RegexRel.SourceMatch.Emit
