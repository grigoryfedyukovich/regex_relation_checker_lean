module

public import RegexRel.SourceMatch.ArgvSyntax
public import RegexRel.SourceMatch.BuiltinExamples

/-! Concrete raw vectors with exact spellings for all typed selections. -/

@[expose] public section
namespace RegexRel.SourceMatch.Argv.Syntax

open MatchRelG3CliEndpoint (Input Options)
open RegexConfig (Selection Backend InnerBackend Orientation)
open MatchRelM3Coverage (pattern)

def alphabetName : Alphabet → String
  | .ascii => "ascii"
  | .unicode => "unicode"

def backendName : Backend → String
  | .automata => "automata"
  | .reversal => "reversal"
  | .minimized => "minimized"
  | .derivatives => "derivatives"
  | .antimirov => "antimirov"
  | .abstraction => "abstraction"
  | .antichain => "antichain"
  | .hkc => "hkc"
  | .portfolio => "portfolio"

def innerName : InnerBackend → String
  | .automata => "automata"
  | .minimized => "minimized"
  | .derivatives => "derivatives"
  | .antimirov => "antimirov"
  | .antichain => "antichain"
  | .hkc => "hkc"

def orientationName : Orientation → String
  | .forward => "forward"
  | .reversed => "reversed"
  | .auto => "auto"

theorem alphabet_name (a : Alphabet) : alphabet (alphabetName a) = some a := by cases a <;> rfl
theorem backend_name (b : Backend) : backend (backendName b) = some b := by cases b <;> rfl
theorem inner_name (i : InnerBackend) : inner (innerName i) = some i := by cases i <;> rfl
theorem orientation_name (o : Orientation) :
    orientation (orientationName o) = some o := by cases o <;> rfl

def flags (s : Selection) (a : Alphabet) (json : Bool) : List String :=
  ["regexrel", "--alphabet", alphabetName a, "--max-states", "2", "--timeout-ms", "1",
    "--max-repeat", "1000", "--dot-matches-newline", "false", "--ci-exit-code", "10",
    "--backend", backendName s.backend, "--abstraction-inner", innerName s.inner,
    "--orientation", orientationName s.orientation] ++ (if json then ["--json"] else [])

def sample (s : Selection) (a : Alphabet) (json : Bool) : List String :=
  flags s a json ++ ["match", "--", pattern a, pattern a]

def exampleInput (s : Selection) (a : Alphabet) (json : Bool) : Input :=
  let old := Builtin.Examples.input s a
  {old with options := {old.options with json}}

theorem sample_read (s : Selection) (a : Alphabet) (json : Bool) :
    recognize (sample s a json) =
      some ⟨(exampleInput s a json).options, pattern a, pattern a⟩ := by
  have read : readFlags (flags s a json) = some (exampleInput s a json).options := by
    cases json <;>
      simp [readFlags, flags, field, alphabet_name, backend_name, inner_name, orientation_name,
        switch, Option.bind, Bind.bind, Option.map, boolArg,
        show unsigned "2" = some 2 from by decide +kernel,
        show unsigned "1" = some 1 from by decide +kernel,
        show unsigned "1000" = some 1000 from by decide +kernel,
        show ci "10" = some 10 from by decide +kernel] <;> rfl
  simp [sample, recognize, read]

def clean (s : String) : Bool :=
  decide (s.utf8ByteSize < 2^63) && !s.toList.contains '\x00' && !"--draw=".toList.isPrefixOf s.toList && s != "--draw"

theorem clean_args {args : List String} (ok : args.all clean = true)
    (program : args ≠ []) (count : (args.length + 1) * 24 < 2^63) : Native args ∧ Plain args := by
  simp only [List.all_eq_true, clean, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    bne_iff_ne] at ok
  exact ⟨⟨program, count, fun s mem => (ok s mem).1.1⟩,
    fun s mem => ⟨(ok s mem).1.2, (ok s mem).2⟩⟩

theorem sample_native (s : Selection) (a : Alphabet) (json : Bool) :
    Native (sample s a json) ∧ Plain (sample s a json) := by
  apply clean_args _ (by cases json <;> simp [sample, flags]) (by cases json <;> simp [sample, flags])
  have ha : clean (alphabetName a) = true := by cases a <;> decide +kernel
  have hb : clean (backendName s.backend) = true := by cases s.backend <;> decide +kernel
  have hi : clean (innerName s.inner) = true := by cases s.inner <;> decide +kernel
  have ho : clean (orientationName s.orientation) = true := by cases s.orientation <;> decide +kernel
  have hp : clean (pattern a) = true := by cases a <;> decide +kernel
  cases json <;> simp only [sample, flags, List.all_append, List.all_cons, ha, hb, hi, ho, hp] <;>
    decide +kernel

theorem sample_ordinary (s : Selection) (a : Alphabet) (json : Bool) (svc : Services)
    (absent : svc.isFile (pattern a) = false) (contract : Clap svc (sample s a json)) :
    Ordinary svc (sample s a json) (exampleInput s a json) := by
  obtain ⟨native,plain⟩ := sample_native s a json
  refine ⟨native, plain, ?_, contract _ (sample_read s a json)⟩
  intro p hp
  have probe : pathToProbe (sample s a json) = some (pattern a) := by
    cases a <;> cases json <;> rfl
  rw [probe] at hp
  exact Option.some.inj hp ▸ absent

/-- A concrete service fixture makes the one-call contract satisfiable.
Only the recognized arm is used. This does not certify Clap's internals. -/
def fixture (file : String → Bool := fun _ => false) : Services where
  isFile := file
  parseFrom args := match recognize args with
    | some r => .matched r.options r.pattern r.subject
    | none => .other

theorem fixture_agrees (args : List String) (file : String → Bool) : Clap (fixture file) args := by
  intro r ok
  simp [fixture, ok]

theorem all_selections (s : Selection) (a : Alphabet) (json : Bool) :
    ∃ args svc, Ordinary svc args (exampleInput s a json) :=
  ⟨sample s a json, fixture (fun _ => false),
    sample_ordinary s a json _ rfl (fixture_agrees _ _)⟩

end RegexRel.SourceMatch.Argv.Syntax
