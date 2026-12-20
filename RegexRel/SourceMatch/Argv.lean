module

public import RegexRel.SourceMatch.ConfigDiagnostics

/-!
# Match entry before configuration

The argument list is the collected, Unicode-decoded result of std::env::args,
including the program name. We model the draw rewrite on the entire list.
The file expansion guard either keeps that list or escapes the scope before
reading any benchmark. Clap sees only the arguments selected by main.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Argv

open MatchRelG3CliEndpoint (Input Options Format ofDecoded)
open MatchRelG3RawNfa (NativeConfig)
open MatchCLI (Process)

/-- External arguments on the pinned Unix target. The first allocation in
rewrite_draw_option reserves one extra String. Allocation and clone success
within the size limits still require the separate memory contract. -/
structure Native (args : List String) : Prop where
  program : args ≠ []
  vector : (args.length + 1) * 24 < 2^63
  strings : ∀ a ∈ args, a.utf8ByteSize < 2^63 ∧ a.toList.contains '\x00' = false

/-- The suffix beyond a successful rewrite is copied verbatim since
`rewritten` stays true for the rest of the loop. -/
def rewrite : List String → List String
  | [] => []
  | a :: rest =>
    if "--draw=".toList.isPrefixOf a.toList then
      let kind := String.ofList (a.toList.drop 7)
      if kind.isEmpty then "draw" :: rest else "draw" :: kind :: rest
    else if a == "--draw" && rest.head?.any (fun v => !['-'].isPrefixOf v.toList) then
      "draw" :: rest
    else a :: rewrite rest

/-- The restriction includes positional values even following a literal
`--`. The rewrite happens before the option parser has seen the separator. -/
def Plain (args : List String) : Prop :=
  ∀ a ∈ args, "--draw=".toList.isPrefixOf a.toList = false ∧ a ≠ "--draw"

theorem rewrite_plain {args : List String} (plain : Plain args) :
    rewrite args = args := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨noEq, noFlag⟩ := plain a (by simp)
    have tail := ih (fun x h => plain x (List.mem_cons_of_mem _ h))
    rw [rewrite, noEq]
    simp [noFlag, tail]

def reserved : List String :=
  ["empty", "match", "overlap", "includes", "equivalent", "syntax", "draw"]

/-- A path probe is skipped on a short vector or a reserved final token. -/
def pathToProbe (args : List String) : Option String :=
  if args.length < 2 then none else args.getLast?.filter fun p => !reserved.contains p

theorem path_final (exe : String) (before : List String) (last : String) :
    pathToProbe (exe :: (before ++ [last])) =
      if last ∈ reserved then none else some last := by
  have n : ¬ (exe :: (before ++ [last])).length < 2 := by simp
  unfold pathToProbe
  rw [ite_eq_right n, ← List.cons_append, List.getLast?_append]
  by_cases h : last ∈ reserved <;> simp [Option.filter, h]

/-- The external Clap result is projected to fields read by the Match
branch. A missing selection or CI value denotes use of its declared default.
Help, usage and error exits remain the parser's own process events. -/
inductive Reply where
  | matched (options : Options) (pattern subject : String)
  | quit (process : Process)
  | other

structure Services where
  isFile : String → Bool
  parseFrom : List String → Reply

def Unexpanded (svc : Services) (args : List String) : Prop :=
  ∀ path, pathToProbe args = some path → svc.isFile path = false

theorem unexpanded_final (svc : Services) (exe : String) (before : List String) (last : String) :
    Unexpanded svc (exe :: (before ++ [last])) ↔
      last ∈ reserved ∨ svc.isFile last = false := by
  unfold Unexpanded
  rw [path_final]
  by_cases h : last ∈ reserved <;> simp [h]

/-- None means that expand_benchmark_file proceeds to a benchmark read,
outside the ordinary Match entry domain. It does not mean a Clap failure. -/
def observe (svc : Services) (args : List String) : Option Reply :=
  let rewritten := rewrite args
  if (pathToProbe rewritten).any svc.isFile then none else some (svc.parseFrom rewritten)

theorem observe_plain {svc : Services} {args : List String}
    (plain : Plain args) (keep : Unexpanded svc args) :
    observe svc args = some (svc.parseFrom args) := by
  simp only [observe, rewrite_plain plain]
  cases hp : pathToProbe args with
  | none => rfl
  | some p => simp [Option.any, keep p hp]

theorem expansion_before_clap {svc : Services} {args : List String} {path : String}
    (probe : pathToProbe (rewrite args) = some path) (file : svc.isFile path = true) :
    observe svc args = none := by
  simp [observe, probe, Option.any, file]

/-- Service observations are required only for calls reached in main. In
particular no claim about parsing or analyzing the regular expression, or
about startup success, appears among the hypotheses. -/
structure Ordinary (svc : Services) (args : List String) (input : Input) : Prop where
  native : Native args
  plain : Plain args
  keep : Unexpanded svc args
  clap : svc.parseFrom args = .matched input.options input.pattern input.subject

def decode (svc : Services) (args : List String) : Option Input :=
  match observe svc args with
  | some (.matched opts pattern subject) => ofDecoded opts pattern subject
  | _ => none

theorem decode_exact {svc : Services} {args : List String} {input : Input}
    (h : Ordinary svc args input) : decode svc args = some input := by
  simp only [decode, observe_plain h.plain h.keep, h.clap, ofDecoded,
    dite_eq_left input.patternFits, dite_eq_left input.subjectFits]

def startup (svc : Services) (args : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (fmt : Format I S) : Option (Except Process (NativeConfig × ByteArray)) :=
  (decode svc args).map fun input => Config.startup input fs fmt

theorem startup_exact {svc : Services} {args : List String} {input : Input}
    (h : Ordinary svc args input) (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) :
    startup svc args fs fmt = some (Config.startup input fs fmt) := by
  rw [startup, decode_exact h]
  rfl

theorem clap_stops {svc : Services} {args : List String}
    (plain : Plain args) (keep : Unexpanded svc args) {exit : Process}
    (stopped : svc.parseFrom args = .quit exit)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) :
    observe svc args = some (.quit exit) ∧ startup svc args fs fmt = none := by
  simp [observe_plain plain keep, stopped, startup, decode]

end RegexRel.SourceMatch.Argv
