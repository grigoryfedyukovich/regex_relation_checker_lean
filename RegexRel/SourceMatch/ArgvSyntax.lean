module

public import RegexRel.SourceMatch.Argv

/-!
# A concrete ordinary Match grammar for the external Clap contract

This recognizer exercises the typed fields from src/main.rs::Cli. It
accepts a subset of spellings, in fixed order without abbreviations or
duplicates. Unknown or malformed input here says nothing about Clap's
own acceptance or diagnostics. Other spellings can use Argv.Ordinary
with a direct observation of the actual parser call.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Argv.Syntax

open MatchRelG3CliEndpoint (Input Options)
open RegexConfig (Selection Backend InnerBackend Orientation)
open MatchCLI (Rule)

def alphabet : String → Option Alphabet
  | "ascii" => some .ascii
  | "unicode" => some .unicode
  | _ => none

def backend : String → Option Backend
  | "automata" => some .automata
  | "reversal" => some .reversal
  | "minimized" => some .minimized
  | "derivatives" => some .derivatives
  | "antimirov" => some .antimirov
  | "abstraction" => some .abstraction
  | "antichain" => some .antichain
  | "hkc" => some .hkc
  | "portfolio" => some .portfolio
  | _ => none

def inner : String → Option InnerBackend
  | "automata" => some .automata
  | "minimized" => some .minimized
  | "derivatives" => some .derivatives
  | "antimirov" => some .antimirov
  | "antichain" => some .antichain
  | "hkc" => some .hkc
  | _ => none

def orientation : String → Option Orientation
  | "forward" => some .forward
  | "reversed" => some .reversed
  | "auto" => some .auto
  | _ => none

def rule : String → Option Rule
  | "never" => some .never
  | "no" => some .no
  | "unknown" => some .unknown
  | "non-yes" => some .nonYes
  | _ => none

def boolArg : String → Option Bool
  | "false" => some false
  | "true" => some true
  | _ => none

def path (s : String) : Option String :=
  if s.isEmpty || ['-'].isPrefixOf s.toList then none else some s

def decimal (s : String) : Option Nat := do
  guard (!s.toList.isEmpty)
  s.toList.foldlM (fun n c => do
    guard ('0'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat)
    return 10 * n + (c.toNat - '0'.toNat)) 0

def unsigned (s : String) : Option UInt64 := do
  let n ← decimal s
  guard (n < 2^64)
  return UInt64.ofNat n

/-- Nonnegative decimal spellings only. Negative i32 values are still
possible through the more general typed projection. -/
def ci (s : String) : Option Int32 := do
  let n ← decimal s
  guard (n < 2^31)
  return Int32.ofInt n

def field (name : String) (read : String → Option α) (rest : List String) :
    Option (Option α × List String) :=
  match rest with
  | key :: s :: tail =>
    if key == name then (read s).map fun v => (some v, tail) else some (none, rest)
  | _ => some (none, rest)

def switch (name : String) : List String → Bool × List String
  | [] => (false, [])
  | key :: rest => if key == name then (true, rest) else (false, key :: rest)

structure Fields where
  options : Options
  pattern : String
  subject : String

def readFlags (args : List String) : Option Options := do
  let _ :: rest := args | none
  let (file, rest) ← field "--config" path rest
  let (a, rest) ← field "--alphabet" alphabet rest
  let (cap, rest) ← field "--max-states" unsigned rest
  let (timeout, rest) ← field "--timeout-ms" unsigned rest
  let (repetition, rest) ← field "--max-repeat" unsigned rest
  let (dot, rest) ← field "--dot-matches-newline" boolArg rest
  let (exit, rest) ← field "--ci-exit-code" ci rest
  let (fail, rest) ← field "--fail-on" rule rest
  let (outer, rest) ← field "--backend" backend rest
  let (method, rest) ← field "--abstraction-inner" inner rest
  let (direction, rest) ← field "--orientation" orientation rest
  let (stats, rest) := switch "--stats" rest
  let (print, rest) := switch "--print-config" rest
  let (json, rest) := switch "--json" rest
  guard rest.isEmpty
  return {explicit := file, flags := ⟨a, cap, timeout, repetition, dot, exit⟩,
           backend := outer, inner := method, orientation := direction,
           rule := fail, stats, printConfig := print, json}

def recognize (args : List String) : Option Fields :=
  match args.reverse with
  | subject :: pattern :: "--" :: "match" :: rev =>
    (readFlags rev.reverse).map fun opts => ⟨opts, pattern, subject⟩
  | _ => none

theorem positionals {args : List String} {r : Fields} (parsed : recognize args = some r) :
    r.pattern ∈ args ∧ r.subject ∈ args := by
  unfold recognize at parsed
  split at parsed
  · rename_i subject pattern rev h
    obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp parsed
    subst r
    rw [← List.reverse_reverse args, h]
    simp
  · contradiction

/-- One external parse_from call on this exact vector, with defaulted
selection fields projected as absent. No assertion is made about the
project's own argument rewriting, benchmark path check or configuration. -/
def Clap (svc : Services) (args : List String) : Prop :=
  ∀ r, recognize args = some r →
    svc.parseFrom args = .matched r.options r.pattern r.subject


theorem ordinary {svc : Services} {args : List String}
    (native : Native args) (plain : Plain args) (keep : Unexpanded svc args)
    (contract : Clap svc args) {r : Fields} (parsed : recognize args = some r) :
    ∃ input, Ordinary svc args input ∧ input.options = r.options ∧
      input.pattern = r.pattern ∧ input.subject = r.subject := by
  obtain ⟨p,s⟩ := positionals parsed
  have hp := (native.strings _ p).1
  have hs := (native.strings _ s).1
  refine ⟨⟨r.options, r.pattern, r.subject, by omega, by omega⟩, ?_, rfl, rfl, rfl⟩
  exact ⟨native, plain, keep, contract r parsed⟩

end RegexRel.SourceMatch.Argv.Syntax
