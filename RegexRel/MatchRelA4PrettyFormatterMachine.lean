module

public import RegexRel.MatchRelA4SerdeWriterPublish

@[expose] public section
namespace RegexRel.MatchRelA4PrettyFormatter

open MatchJSON (Text lit dec)
open MatchRelA4PrettyJson (JsonValue)
open MatchRelA4SerdeWriter (writerQuoted)

inductive Container where
  | array
  | object
  deriving DecidableEq

structure ContainerPlan where
  opening : Text
  closing : Text
  firstPrefix : Text
  nextPrefix : Text
  closePrefix : Text
  beginHasValue : Bool
  endValueHasValue : Bool
  indentCloseWhenPresent : Bool

structure Plan where
  indentUnit : Text
  array : ContainerPlan
  object : ContainerPlan
  colon : Text

def Plan.container (p : Plan) : Container → ContainerPlan
  | .array => p.array
  | .object => p.object

structure State where
  depth : Nat
  hasValue : Bool
  deriving DecidableEq

def indentChunks (plan : Plan) (depth : Nat) : List Text :=
  List.replicate depth plan.indentUnit

def begin (plan : Plan) (kind : Container) (s : State) : Option (State × Text) :=
  let style := plan.container kind
  if s.depth + 1 < 2^64 then
    some (⟨s.depth + 1, style.beginHasValue⟩, style.opening)
  else none

def beforeChunks (plan : Plan) (kind : Container) (first : Bool) (s : State) : List Text :=
  let style := plan.container kind
  (if first then style.firstPrefix else style.nextPrefix) :: indentChunks plan s.depth

def afterValue (plan : Plan) (kind : Container) (s : State) : State :=
  {s with hasValue := (plan.container kind).endValueHasValue}

def closeChunks (plan : Plan) (kind : Container) (s : State) : Option (State × List Text) :=
  let style := plan.container kind
  match s.depth with
  | 0 => none
  | depth + 1 =>
    let preceding := if s.hasValue == style.indentCloseWhenPresent then
      style.closePrefix :: indentChunks plan depth
      else []
    some (⟨depth, s.hasValue⟩, preceding ++ [style.closing])

def keyChunks (plan : Plan) (key : Option String) : List Text :=
  match key with
  | none => []
  | some name => [writerQuoted name, plan.colon]

/-- Inline the successful Compound::Map sequence/key, value and
    completion schedule. A nested child updates the shared formatter state;
    the parent end-value callback runs after the child completes. -/
def writeEntries (plan : Plan) (kind : Container) (write : State → JsonValue → Option (State × List Text)) :
    List (Option String × JsonValue) → Bool → State → Option (State × List Text)
  | [], _, s => some (s, [])
  | (key, value) :: entries, first, s => do
    let (after, rendered) ← write s value
    let (result, later) ← writeEntries plan kind write entries false (afterValue plan kind after)
    return (result, beforeChunks plan kind first s ++ keyChunks plan key ++ rendered ++ later)

/-- An empty known-length container opens and closes before its Compound
    end callback returns without writing. A nonempty container closes after
    the entries. The ordered chunk list represents both paths. -/
def writeContainer (plan : Plan) (kind : Container)
    (write : State → JsonValue → Option (State × List Text)) (entries : List (Option String × JsonValue))
    (s : State) : Option (State × List Text) := do
  let (started, opening) ← begin plan kind s
  let (inside, fields) ← writeEntries plan kind write entries true started
  let (finished, closing) ← closeChunks plan kind inside
  return (finished, [opening] ++ fields ++ closing)

/-- The object and sequence callbacks operate on one formatter depth and
    one has-value bit. A parent value-completion callback resets that bit
    after a nested child returns. -/
def writeValue (plan : Plan) : Nat → State → JsonValue → Option (State × List Text)
  | 0, s, _ => some (s, [])
  | _ + 1, s, .null => some (s, [lit "null"])
  | _ + 1, s, .string value => some (s, [writerQuoted value])
  | _ + 1, s, .ascii value => some (s, ['"' :: (value ++ ['"'])])
  | _ + 1, s, .number value => some (s, [dec value])
  | _ + 1, s, .flag value => some (s, [lit (toString value)])
  | fuel + 1, s, .array values =>
    writeContainer plan .array (writeValue plan fuel) (values.map fun value => (none, value)) s
  | fuel + 1, s, .object fields =>
    writeContainer plan .object (writeValue plan fuel) (fields.map fun (key, value) => (some key, value)) s

def writeChunks {Error State : Type} (write : State → Text → Except Error State) :
    State → List Text → Except Error State
  | state, [] => .ok state
  | state, chunk :: later => (write state chunk).bind fun next => writeChunks write next later

theorem indentation_error_short_circuits {Error Writer : Type}
    (write : Writer → Text → Except Error Writer) (state : Writer) (chunk : Text)
    (later : List Text) (err : Error)
    (failed : write state chunk = .error err) :
    writeChunks write state (chunk :: later) = .error err := by
  rw [writeChunks, failed]
  rfl

/-- Each successful write passes along the writer produced by that call.
    Once a prefix fails, every later formatter write is skipped. -/
theorem chunk_stream_append {Error Writer : Type}
    (write : Writer → Text → Except Error Writer) (state : Writer)
    (initial later : List Text) :
    writeChunks write state (initial ++ later) =
      (writeChunks write state initial).bind (fun next => writeChunks write next later) := by
  induction initial generalizing state with
  | nil => rfl
  | cons chunk initial ih =>
    simp only [List.cons_append, writeChunks]
    cases write state chunk with
    | error err => rfl
    | ok next => exact ih next

end RegexRel.MatchRelA4PrettyFormatter
