module

public import RegexRel.MatchRelA4SerdeEscapes

@[expose] public section
namespace RegexRel.MatchRelA4SerdeWriter

open MatchRelA4SerdeEscapes (escapeTable hexTable)

inductive WriteEvent where
  | opening
  | fragment (bytes : List Nat)
  | escape (original tag : Nat)
  | closing
  deriving DecidableEq

structure ScanPlan where
  prefixOnNonempty : Bool
  suffixOnNonempty : Bool

def tagAt (byte : Nat) : Nat := escapeTable[byte]?.getD 0

def WriteEvent.bytes : WriteEvent → List Nat
  | .opening | .closing => [34]
  | .fragment xs => xs
  | .escape byte tag =>
    if tag = 117 then [92, 117, 48, 48, hexTable[byte / 16]?.getD 0, hexTable[byte % 16]?.getD 0]
    else [92, tag]

def emitRun (onNonempty : Bool) (reversed : List Nat) : List WriteEvent :=
  if (!reversed.isEmpty) == onNonempty then [.fragment reversed.reverse] else []

/-- The reversed accumulator is the bytes traversed since the last
    nonzero escape-table entry. The Rust cursor traverses the same bytes
    without copying that pending fragment. -/
def scan (plan : ScanPlan) : List Nat → List Nat → List WriteEvent
  | pending, [] => emitRun plan.suffixOnNonempty pending
  | pending, byte :: rest =>
    let tag := tagAt byte
    if tag = 0 then scan plan (byte :: pending) rest
    else emitRun plan.prefixOnNonempty pending ++ [.escape byte tag] ++ scan plan [] rest

def frame (plan : ScanPlan) (bytes : List Nat) : List WriteEvent :=
  .opening :: (scan plan [] bytes ++ [.closing])

def runWriter {Err State : Type} (write : State → WriteEvent → Except Err State) :
    State → List WriteEvent → Except Err State
  | state, [] => .ok state
  | state, event :: rest => (write state event).bind fun next => runWriter write next rest

theorem run_writer_append {Err State : Type} (write : State → WriteEvent → Except Err State)
    (state : State) (first last : List WriteEvent) :
    runWriter write state (first ++ last) =
      (runWriter write state first).bind (fun next => runWriter write next last) := by
  induction first generalizing state with
  | nil => rfl
  | cons event rest ih =>
    simp only [List.cons_append, runWriter]
    cases executed : write state event with
    | error fail => rfl
    | ok next => exact ih next

/-- Failure of a writer call propagates immediately. No subsequent callback
    is invoked on the error path. Bytes partially written by the failing
    host call are outside the callback's return value. -/
theorem run_writer_first_error {Err State : Type}
    (write : State → WriteEvent → Except Err State) (state next : State)
    (before after : List WriteEvent) (event : WriteEvent) (err : Err)
    (went : runWriter write state before = .ok next)
    (failed : write next event = .error err) :
    runWriter write state (before ++ event :: after) = .error err := by
  rw [run_writer_append, went]
  change runWriter write next (event :: after) = _
  rw [runWriter, failed]
  rfl

end RegexRel.MatchRelA4SerdeWriter
