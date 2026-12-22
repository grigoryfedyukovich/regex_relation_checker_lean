module

public import RegexRel.SourceRelation.Checked.ClapArgumentRejection

/-! Precedence for the selected root and relation/Syntax argument grammar.
A split option holds its raw value until Clap resolves the pending argument.
The child parser can fail before the parent resumes, and an excess operand
discards the result of resolving a pending option. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.ClapArgumentOrder

open RegexRel.SourceMatch
open StartupVectors (Name plain name)
open ClapRejection (Claim)

inductive Cause where
  | missingValue (key : String)
  | repeated (target : Option Name) (key : String)
  | numeric (key value : String)
  | choice (key value : String)
  | excess (target : Name) (operand : String)
  | missingOperands (target : Name) (blocks : List Flags.Block) (supplied : List String)
  deriving DecidableEq

structure Pending where
  key : String
  value : Option String := none
  deriving DecidableEq

structure Level where
  blocks : List Flags.Block := []
  positional : List String := []
  pending : Option Pending := none
  terminated : Bool := false
  deriving DecidableEq

/-- The value parser runs only after the occurrence count and conflicting ID
have been checked. An empty raw path uses the same wording as an empty
choice; an empty numeric token still reaches the Rust integer reader. -/
def valueError (key value : String) : Option Cause := do
  let spec ← ClapRejection.field key
  if let some reader := spec.number then
    match ClapNumber.read reader value with
    | .ok _ => none
    | .error _ => some (.numeric key value)
  else if key == "--config" && value.isEmpty then
    some (.missingValue key)
  else if !spec.choices.isEmpty && !spec.choices.contains value then
    some (.choice key value)
  else none

def commit (target : Option Name) (s : Level) (key : String)
    (value : Option String) : Except Cause Level :=
  if value.isNone && !Flags.switches.contains key then
    .error (.missingValue key)
  else if s.blocks.any (fun b => b.1 == key) then
    .error (.repeated target key)
  else if let some error := value.bind (valueError key) then
    .error error
  else
    .ok {s with blocks := (key,value) :: s.blocks}

def flush (target : Option Name) (s : Level) : Except Cause Level :=
  match s.pending with
  | none => .ok s
  | some p => commit target {s with pending := none} p.key p.value

def arity (target : Name) : Nat :=
  (ClapRejection.shape target).2.length

inductive Step where
  | next (state : Level)
  | enter (child : Name) (root : Level)
  deriving DecidableEq

/-- The parent leaves its unresolved split value in its own matcher when
it descends into a child. A recognized option or an available positional
slot resolves it, but the first excess child operand wins immediately. -/
def step (target : Option Name) (s : Level) (token : String) :
    Option (Except Cause Step) := do
  if !s.terminated && token == "--" then
    return .ok (.next {s with terminated := true})
  else if !s.terminated && !plain token then
    if let some (key,value) := StartupVectors.inline token then
      guard (Flags.keys.contains key && !Flags.switches.contains key)
      return do
        let ready ← flush target s
        return .next (← commit target ready key (some value))
    else
      guard (Flags.keys.contains token)
      return do
        let ready ← flush target s
        if Flags.switches.contains token then
          return .next (← commit target ready token none)
        else
          return .next {ready with pending := some ⟨token, none⟩}
  else if let some p := s.pending.filter (fun p => !s.terminated && p.value.isNone) then
    return .ok (.next {s with pending := some {p with value := some token}})
  else if let some child := target then
    if s.positional.length < arity child then
      return do
        let ready ← flush target s
        return .next {ready with positional := token :: ready.positional}
    else
      return .error (.excess child token)
  else
    guard (!s.terminated)
    let child ← name token
    return .ok (.enter child s)

def finish (target : Option Name) (s : Level) : Except Cause Unit := do
  let ready ← flush target s
  if let some child := target then
    if ready.positional.length < arity child then
      throw (.missingOperands child ready.blocks ready.positional)

def run (target : Option Name) (s : Level) : List String → Option (Except Cause Unit)
  | [] => some (finish target s)
  | token :: rest => do
    match ← step target s token with
    | .error e => return .error e
    | .ok (.next next) => run target next rest
    | .ok (.enter child root) => do
      let inner ← run (some child) {} rest
      return inner >>= fun _ => finish none root

theorem absent_value_first (target : Option Name) (s : Level) (key : String)
    (valueTaking : Flags.switches.contains key = false) :
    commit target s key none = .error (.missingValue key) := by
  have absent : key ∉ Flags.switches := by simpa using valueTaking
  simp [commit, absent]

theorem repeated_before_value (target : Option Name) (s : Level) (key value : String)
    (seen : s.blocks.any (fun b => b.1 == key) = true) :
    commit target s key (some value) = .error (.repeated target key) := by
  simp [commit, seen]

theorem buffer_split (target : Option Name) (s : Level) (key token : String)
    (waiting : s.pending = some ⟨key, none⟩) (openOptions : s.terminated = false)
    (value : plain token = true) (noEscape : token ≠ "--") :
    step target s token = some (.ok (.next {s with pending := some ⟨key, some token⟩})) := by
  simp [step, waiting, openOptions, value, noEscape, Option.filter]

/-- Excess literal operands follow the path that discards the pending
lookup's result. The error is independent of the pending slot. -/
theorem trailing_excess (s : Level) (target : Name) (operand : String)
    (literal : s.terminated = true) (full : arity target ≤ s.positional.length) :
    step (some target) s operand = some (.error (.excess target operand)) := by
  simp [step, literal, Nat.not_lt.mpr full]

theorem flush_before_arity {target : Option Name} {s : Level} {e : Cause}
    (h : flush target s = .error e) : finish target s = .error e := by
  simp [finish, h, Bind.bind, Except.bind]

theorem step_error {target : Option Name} {s : Level} {token : String} {e : Cause}
    (h : step target s token = some (.error e)) (rest : List String) :
    run target s (token :: rest) = some (.error e) := by
  simp [run, h]

/-- A token-triggered rejection is reached before end-of-input validation.
The consumed tokens can include the descent into the child matcher. -/
inductive Stops : Option Name → Level → List String → Cause → Prop
  | here (h : step target s token = some (.error e)) :
      Stops target s [token] e
  | next (h : step target s token = some (.ok (.next later)))
      (stop : Stops target later consumed e) : Stops target s (token :: consumed) e
  | child (h : step target s token = some (.ok (.enter chosen root)))
      (stop : Stops (some chosen) {} consumed e) : Stops target s (token :: consumed) e

theorem rejected_prefix {target : Option Name} {s : Level}
    {consumed : List String} {e : Cause} (h : Stops target s consumed e) (rest : List String) :
    run target s (consumed ++ rest) = some (.error e) := by
  induction h with
  | here atToken => exact step_error atToken rest
  | next reads _ ih => simp [run, reads, ih]
  | child enters _ ih => simp [run, enters, ih, Bind.bind, Except.bind]

theorem child_before_root {s root : Level} {token : String} {child : Name}
    {rest : List String} {e : Cause}
    (enters : step none s token = some (.ok (.enter child root)))
    (childError : run (some child) {} rest = some (.error e)) :
    run none s (token :: rest) = some (.error e) := by
  simp [run, enters, childError, Bind.bind, Except.bind]

theorem root_after_child {s root : Level} {token : String} {child : Name}
    {rest : List String}
    (enters : step none s token = some (.ok (.enter child root)))
    (childReady : run (some child) {} rest = some (.ok ())) :
    run none s (token :: rest) = some (finish none root) := by
  simp [run, enters, childReady, Bind.bind, Except.bind]

def render (exe : String) : Cause → Option String
  | .missingValue key => ClapRejection.trailingError key
  | .repeated target key => ClapArgumentRejection.render exe (.repeated target key)
  | .numeric key value => do
    guard (ClapRejection.plainFormatting value)
    ClapRejection.numericError (key,value)
  | .choice key value => ClapArgumentRejection.render exe (.invalidChoice key value)
  | .excess target operand => ClapArgumentRejection.render exe (.excess target operand)
  | .missingOperands target blocks supplied =>
    ClapRejection.missingError exe {target := some target, child := blocks, positional := supplied}

def diagnostic (argv : List String) : Option String := do
  let exe :: tail := argv | none
  let exeName ← ClapRejection.executable exe
  let .error cause ← run none {} tail | none
  let body ← render exeName cause
  guard ((StartupVectors.recognize argv).isNone)
  return body ++ ClapRejection.suffix

theorem diagnostic_iff (exe : String) (tail : List String) (stderr : String) :
    diagnostic (exe :: tail) = some stderr ↔
    ∃ name cause body, ClapRejection.executable exe = some name ∧
      run none {} tail = some (.error cause) ∧ render name cause = some body ∧
      StartupVectors.recognize (exe :: tail) = none ∧ body ++ ClapRejection.suffix = stderr := by
  cases executable : ClapRejection.executable exe with
  | none => simp [diagnostic, executable]
  | some name =>
    cases ran : run none {} tail with
    | none => simp [diagnostic, executable, ran]
    | some result =>
      cases result with
      | ok _ => simp [diagnostic, executable, ran]
      | error cause =>
        cases formatted : render name cause <;>
          cases parsed : StartupVectors.recognize (exe :: tail) <;>
          simp [diagnostic, executable, ran, formatted, parsed, guard]

theorem no_dispatch {argv : List String} {stderr : String}
    (h : diagnostic argv = some stderr) : StartupVectors.recognize argv = none := by
  cases argv with
  | nil => contradiction
  | cons exe tail =>
    obtain ⟨_, _, _, _, _, _, no, _⟩ := (diagnostic_iff exe tail stderr).mp h
    exact no

def selected (p : FailureRoute.Program cli) (probe : String → Bool)
    (files : DiagnosticRoute.BinaryReads J) (args : List String) : Option Claim := do
  guard (Entry.native args)
  let .ok argv := DiagnosticRoute.selection p probe files args | none
  guard (Entry.native argv)
  let message ← diagnostic argv
  return ⟨argv, message⟩

theorem selected_iff (p : FailureRoute.Program cli) (probe : String → Bool)
    (files : DiagnosticRoute.BinaryReads J) (args : List String) (c : Claim) :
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

theorem selected_replacement (p : FailureRoute.Program cli) (probe : String → Bool)
    (files : DiagnosticRoute.BinaryReads J) {args argv : List String} {stderr : String}
    (input : Argv.Native args) (replacement : Argv.Native argv)
    (expanded : DiagnosticRoute.expand p probe files args = .ok (some argv))
    (rendered : diagnostic argv = some stderr) :
    selected p probe files args = some ⟨argv, stderr⟩ :=
  (selected_iff p probe files args _).mpr
    ⟨input, replacement, DiagnosticRoute.selected_replacement p probe files args argv expanded, rendered⟩

theorem paired_selection (p : FailureRoute.Program cli) (q : FailureRoute.Program other)
    (probe : String → Bool) (files : DiagnosticRoute.BinaryReads J) (args : List String) :
    selected p probe files args = selected q probe files args := by
  unfold selected DiagnosticRoute.selection DiagnosticRoute.expand
  rw [FailureRoute.paired_expansion p q]

end RegexRel.SourceRelation.Checked.ClapArgumentOrder
