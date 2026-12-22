module

public import RegexRel.SourceRelation.Checked.ClapRejection

/-! Selected argument conflicts, invalid choices and excess positionals on
the pinned uncolored CLI. The scan is the same one used for the earlier
startup diagnostics. The classifier isolates one failure and the formatter
builds its complete stderr before any capture is consulted. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.ClapArgumentRejection

open RegexRel.SourceMatch
open ClapRejection (Claim)
open DiagnosticRoute (BinaryReads)
open InterruptedProcess (Native)

/-- strsim 0.11.1 visits left characters in order and takes the first
available matching right character within the window. The right index is
retained so the transposition count can compare both original orders. -/
def matchCharacters (left right : List Char) : List (Char × Nat) :=
  let radius := max left.length right.length / 2 - 1
  let (_, found) := left.zipIdx.foldl (fun (available, found) (c, i) =>
    match available.find? (fun (d, j) => i - radius ≤ j && j ≤ i + radius && c == d) with
    | none => (available, found)
    | some picked => (available.erase picked, picked :: found))
    (right.zipIdx, [])
  found.reverse

/-- The same binary64 operations and order used by the pinned similarity
function, including integer division of the transposition count. Selected
displayed strings have the native argument bound, so the counts fit u64. -/
def jaro (a b : String) : Float :=
  let left := a.toList
  let right := b.toList
  if left.isEmpty && right.isEmpty then 1 else
  let picked := matchCharacters left right
  let count := picked.length
  if count == 0 then 0 else
  let ordered := picked.mergeSort (fun a b => a.2 ≤ b.2)
  let transpositions := (picked.zip ordered).countP (fun (a, b) => a.1 != b.1) / 2
  let f := fun n => (UInt64.ofNat n).toFloat
  ((f count / f left.length) + (f count / f right.length) +
    (f (count - transpositions) / f count)) / 3

/-- Clap keeps the last equally good choice above its strict .7 threshold. -/
def suggestion (input : String) (choices : List String) : Option String :=
  let (_, choice) := choices.foldl (fun (best, choice) value =>
    let score := jaro input value
    if 0.7 < score && best ≤ score then (score, some value) else (best, choice)) (0, none)
  choice

private theorem suggestionFold_mem (input : String) (choices : List String) (best : Float)
    (previous : Option String) (chosen : String)
    (h : (choices.foldl (fun (best, choice) value =>
      let score := jaro input value
      if 0.7 < score && best ≤ score then (score, some value) else (best, choice))
      (best, previous)).2 = some chosen) :
    previous = some chosen ∨ chosen ∈ choices := by
  induction choices generalizing best previous with
  | nil => exact Or.inl h
  | cons value rest ih =>
    simp only [List.foldl_cons] at h
    split at h
    · rcases ih _ _ h with eq | mem
      · exact Or.inr (List.mem_cons.mpr (Or.inl (Option.some.inj eq).symm))
      · exact Or.inr (List.mem_cons_of_mem _ mem)
    · rcases ih _ _ h with eq | mem
      · exact Or.inl eq
      · exact Or.inr (List.mem_cons_of_mem _ mem)

theorem suggestion_mem {input choice : String} {choices : List String}
    (h : suggestion input choices = some choice) : choice ∈ choices :=
  (suggestionFold_mem input choices 0 none choice h).resolve_left (by simp)

inductive Cause where
  | repeated (target : Option StartupVectors.Name) (key : String)
  | invalidChoice (key value : String)
  | excess (target : StartupVectors.Name) (operand : String)
  deriving DecidableEq

/-- Preserve every repeated occurrence, so a third use of a flag and
repetitions of two different flags both fall outside the single-error rule. -/
def repeats (blocks : List Flags.Block) : List String :=
  match blocks with
  | [] => []
  | (key, _) :: rest =>
    if rest.any (fun block => block.1 == key) then key :: repeats rest else repeats rest

def invalidChoice (block : Flags.Block) : Option (String × String) := do
  let spec ← ClapRejection.field block.1
  let value ← block.2
  guard (!spec.choices.isEmpty && !spec.choices.contains value)
  return (block.1, value)

def classify (s : StartupVectors.Scan) : Option Cause := do
  let arity := (s.target.map fun t => (ClapRejection.shape t).2.length).getD 0
  let extras := s.positional.reverse.drop arity
  match repeats s.parent, repeats s.child, (s.parent ++ s.child).filterMap invalidChoice, extras with
  | [key], [], [], [] => some (.repeated none key)
  | [], [key], [], [] => s.target.map fun target => .repeated (some target) key
  | [], [], [(key, value)], [] => some (.invalidChoice key value)
  | [], [], [], [operand] => s.target.map fun target => .excess target operand
  | _, _, _, _ => none

def usage (exe : String) : Option StartupVectors.Name → String
  | none => "Usage: " ++ exe ++ " [OPTIONS] [COMMAND]"
  | some target =>
    let (name, slots) := ClapRejection.shape target
    "Usage: " ++ String.intercalate " " ([exe, name, "[OPTIONS]"] ++ slots)

def render (exe : String) : Cause → Option String
  | .repeated target key =>
    let label := ClapRejection.optionUsage (key, none)
    some ("error: the argument '" ++ label ++ "' cannot be used multiple times\n\n" ++
      usage exe target)
  | .invalidChoice key value => do
    guard (ClapRejection.plainFormatting value)
    if value.isEmpty then ClapRejection.trailingError key else
      let spec ← ClapRejection.field key
      let tip := (suggestion value spec.choices).map fun choice =>
        "\n\n  tip: a similar value exists: '" ++ choice ++ "'"
      return "error: invalid value '" ++ value ++ "' for '" ++ spec.label key ++ "'" ++
        spec.possible ++ tip.getD ""
  | .excess target value => do
    guard (ClapRejection.plainFormatting value)
    return "error: unexpected argument '" ++ value ++ "' found\n\n" ++ usage exe (some target)

def body (argv : List String) : Option String := do
  let exe :: tail := argv | none
  let name ← ClapRejection.executable exe
  let scanned ← ClapRejection.scan tail
  let s := scanned.vector
  guard (s.pending.isNone && (scanned.numeric.filterMap ClapRejection.numericError).isEmpty)
  guard ((s.parent ++ s.child).all fun b => b.1 != "--config" || b.2.any (!·.isEmpty))
  let cause ← classify s
  render name cause

def diagnostic (argv : List String) : Option String := do
  let message ← body argv
  guard ((StartupVectors.recognize argv).isNone && (ClapRejection.diagnostic argv).isNone)
  return message ++ ClapRejection.suffix

theorem diagnostic_iff (argv : List String) (stderr : String) :
    diagnostic argv = some stderr ↔
      ∃ message, body argv = some message ∧ StartupVectors.recognize argv = none ∧
        ClapRejection.diagnostic argv = none ∧ message ++ ClapRejection.suffix = stderr := by
  cases formatted : body argv with
  | none => simp [diagnostic, formatted]
  | some message =>
    cases valid : StartupVectors.recognize argv <;>
      cases legacy : ClapRejection.diagnostic argv <;>
      simp [diagnostic, formatted, valid, legacy, guard]

theorem diagnostic_disjoint {argv : List String} {stderr : String}
    (h : diagnostic argv = some stderr) :
    StartupVectors.recognize argv = none ∧ ClapRejection.diagnostic argv = none := by
  obtain ⟨_, _, successful, legacy, _⟩ := (diagnostic_iff _ _).mp h
  exact ⟨successful, legacy⟩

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
    StartupVectors.recognize c.argv = none ∧ ClapRejection.diagnostic c.argv = none :=
  diagnostic_disjoint ((selected_iff p probe files args c).mp h).2.2.2

theorem legacy_selected_none (p : FailureRoute.Program cli) (probe : String → Bool)
    (files : BinaryReads J) (args : List String) {c : Claim}
    (h : selected p probe files args = some c) :
    ClapRejection.selected p probe files args = none := by
  obtain ⟨native, valid, argv, _⟩ := (selected_iff p probe files args c).mp h
  have legacy := (selected_disjoint p probe files args h).2
  simp [ClapRejection.selected, guard, (Entry.native_iff _).mpr native,
    (Entry.native_iff _).mpr valid, argv, legacy]

theorem paired_selection (p : FailureRoute.Program cli) (q : FailureRoute.Program other)
    (probe : String → Bool) (files : BinaryReads J) (args : List String) :
    selected p probe files args = selected q probe files args := by
  unfold selected DiagnosticRoute.selection DiagnosticRoute.expand
  rw [FailureRoute.paired_expansion p q]

def check (p : FailureRoute.Program cli) (probe : String → Bool) (files : BinaryReads J)
    (args : List String) (clock : ByteArray) (wire : Option ByteArray) (native : Native) : Option Claim := do
  let claim ← selected p probe files args
  guard (clock = .empty ∧ wire = none ∧ native = ClapRejection.expected claim)
  return claim

theorem check_iff (p : FailureRoute.Program cli) (probe : String → Bool) (files : BinaryReads J)
    (args : List String) (clock : ByteArray) (wire : Option ByteArray) (native : Native) (c : Claim) :
    check p probe files args clock wire native = some c ↔
      selected p probe files args = some c ∧
      clock = .empty ∧ wire = none ∧ native = ClapRejection.expected c := by
  unfold check
  cases selected p probe files args with
  | none => simp
  | some claim =>
    by_cases same : claim = c
    · subst claim
      by_cases valid : clock = .empty ∧ wire = none ∧ native = ClapRejection.expected c <;>
        simp [guard, valid]
    · by_cases valid : clock = .empty ∧ wire = none ∧ native = ClapRejection.expected claim <;>
        simp [guard, valid, same]

end RegexRel.SourceRelation.Checked.ClapArgumentRejection
