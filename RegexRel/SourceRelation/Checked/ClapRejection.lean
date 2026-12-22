module

public import RegexRel.SourceRelation.Checked.ClapNumber
public import RegexRel.SourceRelation.Checked.StartupVectors
public import RegexRel.SourceRelation.Checked.InterruptedProcess

/-! Format selected Clap usage errors for the pinned CLI and an uncolored,
writable stderr. The argument scan supplies the option level, spelling and
positionals. The supported errors are missing relation operands, a trailing
value-taking option, and one malformed numeric value in the admitted scan. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.ClapRejection

open RegexRel.SourceMatch
open DiagnosticRoute (BinaryReads)
open InterruptedProcess (Native)

structure Field where
  valueName : String
  choices : List String := []
  number : Option ClapNumber.Reader := none
  deriving DecidableEq

def field : String → Option Field
  | "--config" => some ⟨"CONFIG", [], none⟩
  | "--alphabet" => some ⟨"ALPHABET", ["ascii", "unicode"], none⟩
  | "--max-states" => some ⟨"MAX_PRODUCT_STATES", [], some .unsigned64⟩
  | "--timeout-ms" => some ⟨"TIMEOUT_MS", [], some .unsigned64⟩
  | "--max-repeat" => some ⟨"MAX_REPEAT", [], some .unsigned64⟩
  | "--dot-matches-newline" => some ⟨"DOT_MATCHES_NEWLINE", ["true", "false"], none⟩
  | "--ci-exit-code" => some ⟨"CI_EXIT_CODE", [], some .signed32⟩
  | "--fail-on" => some ⟨"FAIL_ON", ["never", "no", "unknown", "non-yes"], none⟩
  | "--backend" => some ⟨"BACKEND", ["automata", "reversal", "minimized", "derivatives",
      "antimirov", "abstraction", "antichain", "hkc", "portfolio"], none⟩
  | "--abstraction-inner" => some ⟨"ABSTRACTION_INNER", ["automata", "minimized",
      "derivatives", "antimirov", "antichain", "hkc"], none⟩
  | "--orientation" => some ⟨"ORIENTATION", ["forward", "reversed", "auto"], none⟩
  | _ => none

theorem numeric_fields :
    Flags.keys.filter (fun key => (field key).any (·.number.isSome)) =
      StartupVectors.numberKeys := by
  decide

def Field.label (spec : Field) (key : String) : String :=
  key ++ " <" ++ spec.valueName ++ ">"

def Field.possible (spec : Field) : String :=
  if spec.choices.isEmpty then "" else
    "\n  [possible values: " ++ String.intercalate ", " spec.choices ++ "]"

def suffix : String := "\n\nFor more information, try '--help'.\n"

def shape : StartupVectors.Name → String × List String
  | .empty => ("empty", ["<REGEX>"])
  | .includes => ("includes", ["<LEFT>", "<RIGHT>"])
  | .overlap => ("overlap", ["<LEFT>", "<RIGHT>"])
  | .equivalent => ("equivalent", ["<LEFT>", "<RIGHT>"])
  | .syntax => ("syntax", [])

structure Scan where
  vector : StartupVectors.Scan := {}
  numeric : List (String × String) := []
  deriving DecidableEq

def rawValue (s : StartupVectors.Scan) (token : String) : Option (String × String) :=
  if let some key := s.pending then some (key, token)
  else if s.terminated || StartupVectors.plain token then none
  else StartupVectors.inline token

def argument (s : Scan) (token : String) : Option Scan := do
  let vector ← StartupVectors.argument s.vector token
  let value := (rawValue s.vector token).filter fun (key, _) =>
    (field key).any fun spec => spec.number.isSome
  return ⟨vector, value.toList ++ s.numeric⟩

def scan (tail : List String) : Option Scan :=
  tail.foldlM argument {}

theorem scan_accumulator (tail : List String) (s : Scan) :
    (tail.foldlM argument s).map Scan.vector = tail.foldlM StartupVectors.argument s.vector := by
  induction tail generalizing s with
  | nil => rfl
  | cons token tail ih =>
    cases reached : StartupVectors.argument s.vector token with
    | none => simp [List.foldlM_cons, argument, reached]
    | some vector => simp [List.foldlM_cons, argument, reached, ih]

theorem scan_projection (tail : List String) :
    (scan tail).map Scan.vector = StartupVectors.scan tail :=
  scan_accumulator tail {}

def placeholder (block : Flags.Block) : Flags.Block :=
  if (field block.1).any fun spec => spec.number.isSome then (block.1, some "1")
  else block

def numericError (entry : String × String) : Option String := do
  let (key, value) := entry
  let spec ← field key
  let reader ← spec.number
  let .error e := ClapNumber.read reader value | none
  return "error: invalid value '" ++ value ++ "' for '" ++ spec.label key ++ "': " ++ e.message

def trailingError (key : String) : Option String := do
  let spec ← field key
  return "error: a value is required for '" ++ spec.label key ++
    "' but none was supplied" ++ spec.possible

def optionUsage (block : Flags.Block) : String :=
  ((field block.1).map (·.label block.1)).getD block.1

def plainFormatting (text : String) : Bool :=
  text.toList.all fun c => c == '\t' || c == '\n' || c == '\r' ||
    (' ' ≤ c && c != '\x7f')

def executable (path : String) : Option String := do
  let name ← ((path.splitOn "/").filter (fun s => !s.isEmpty)).getLast?
  guard (name != "." && name != ".." && plainFormatting name)
  return name

def missingError (exe : String) (s : StartupVectors.Scan) : Option String := do
  let target ← s.target
  let (command, slots) := shape target
  let absent := slots.drop s.positional.length
  guard (!absent.isEmpty)
  let usage := String.intercalate " " ([exe, command] ++ s.child.reverse.map optionUsage ++ slots)
  return "error: the following required arguments were not provided:\n  " ++
    String.intercalate "\n  " absent ++ "\n\nUsage: " ++ usage

def body (argv : List String) : Option String := do
  let exe :: tail := argv | none
  let name ← executable exe
  let scanned ← scan tail
  let s := scanned.vector
  guard (scanned.numeric.all fun entry => plainFormatting entry.2)
  let _ ← StartupVectors.canonical exe (s.parent.map placeholder)
  let _ ← StartupVectors.canonical exe (s.child.map placeholder)
  let arity := (s.target.map fun t => (shape t).2.length).getD 0
  guard (s.positional.length ≤ arity)
  match scanned.numeric.filterMap numericError, s.pending with
  | [error], none => some error
  | [], some key => do
    let blocks := if s.target.isNone then s.parent else s.child
    guard (!blocks.any fun b => b.1 == key)
    trailingError key
  | [], none => missingError name s
  | _, _ => none

def diagnostic (argv : List String) : Option String := do
  let text ← body argv
  guard (StartupVectors.recognize argv).isNone
  return text ++ suffix

theorem diagnostic_iff (argv : List String) (text : String) :
    diagnostic argv = some text ↔
      ∃ message, body argv = some message ∧ StartupVectors.recognize argv = none ∧
        message ++ suffix = text := by
  cases read : body argv with
  | none => simp [diagnostic, read]
  | some message =>
    cases parsed : StartupVectors.recognize argv <;> simp [diagnostic, read, parsed, guard]

theorem diagnostic_disjoint {argv : List String} {text : String}
    (h : diagnostic argv = some text) : StartupVectors.recognize argv = none := by
  obtain ⟨_, _, disjoint, _⟩ := (diagnostic_iff argv text).mp h
  exact disjoint

structure Claim where
  argv : List String
  stderr : String
  deriving DecidableEq, Repr

def selected (p : FailureRoute.Program cli) (probe : String → Bool)
    (files : BinaryReads J) (args : List String) : Option Claim := do
  guard (Entry.native args)
  let .ok argv := DiagnosticRoute.selection p probe files args | none
  guard (Entry.native argv)
  let message ← diagnostic argv
  return ⟨argv, message⟩

theorem selected_iff (p : FailureRoute.Program cli) (probe : String → Bool)
    (files : BinaryReads J) (args : List String) (c : Claim) :
    selected p probe files args = some c ↔
      Argv.Native args ∧ Argv.Native c.argv ∧
      DiagnosticRoute.selection p probe files args = .ok c.argv ∧ diagnostic c.argv = some c.stderr := by
  rcases c with ⟨argv, message⟩
  unfold selected
  cases a : Entry.native args
  · simp [a, guard, ← Entry.native_iff]
  · cases DiagnosticRoute.selection p probe files args with
    | error error => simp [a, guard, ← Entry.native_iff]
    | ok got =>
      by_cases same : got = argv
      · subst got
        cases b : Entry.native argv <;> cases m : diagnostic argv <;>
          simp [a, b, m, guard, ← Entry.native_iff]
      · cases b : Entry.native got <;> cases m : diagnostic got <;>
          simp [a, b, m, guard, same, ← Entry.native_iff]

theorem selected_disjoint (p : FailureRoute.Program cli) (probe : String → Bool)
    (files : BinaryReads J) (args : List String) {c : Claim}
    (h : selected p probe files args = some c) :
    StartupVectors.recognize c.argv = none :=
  diagnostic_disjoint ((selected_iff p probe files args c).mp h).2.2.2

theorem paired_selection (p : FailureRoute.Program cli) (q : FailureRoute.Program other)
    (probe : String → Bool) (files : BinaryReads J) (args : List String) :
    selected p probe files args = selected q probe files args := by
  unfold selected DiagnosticRoute.selection DiagnosticRoute.expand
  rw [FailureRoute.paired_expansion p q]

def expected (claim : Claim) : Native := ⟨2, ByteArray.empty, claim.stderr.toUTF8⟩

def check (p : FailureRoute.Program cli) (probe : String → Bool) (files : BinaryReads J)
    (args : List String) (clock : ByteArray) (wire : Option ByteArray) (native : Native) : Option Claim := do
  let claim ← selected p probe files args
  guard (clock = ByteArray.empty ∧ wire = none ∧ native = expected claim)
  return claim

theorem paired_check (p : FailureRoute.Program cli) (q : FailureRoute.Program other)
    (probe : String → Bool) (files : BinaryReads J) (args : List String)
    (clock : ByteArray) (wire : Option ByteArray) (native : Native) :
    check p probe files args clock wire native = check q probe files args clock wire native := by
  simp only [check, paired_selection p q probe files args]

theorem check_iff (p : FailureRoute.Program cli) (probe : String → Bool) (files : BinaryReads J)
    (args : List String) (clock : ByteArray) (wire : Option ByteArray) (native : Native) (c : Claim) :
    check p probe files args clock wire native = some c ↔
      selected p probe files args = some c ∧
      clock = ByteArray.empty ∧ wire = none ∧ native = expected c := by
  unfold check
  cases selected p probe files args with
  | none => simp
  | some claim =>
    by_cases same : claim = c
    · subst claim
      by_cases valid : clock = ByteArray.empty ∧ wire = none ∧ native = expected c <;>
        simp [guard, valid]
    · by_cases valid : clock = ByteArray.empty ∧ wire = none ∧ native = expected claim <;>
        simp [guard, valid, same]

end RegexRel.SourceRelation.Checked.ClapRejection
