module

public import RegexRel.MatchRelM3Coverage
public import RegexRel.MatchRelB4Coherence

@[expose] public section
namespace RegexRel.MatchRelB4TypedLiteral

open MatchConfig (Checked Job Typed startup request)
open RegexConfig (Error ValidConfig)
open MatchRelM3Coverage (graph pattern resources subject)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)

def job (alphabet : Alphabet) (cap deadline repeatLimit : Nat) (dot : Bool) (exitCode : Int)
    (rule : MatchCLI.Rule) (accepts : Bool) : Job :=
  ⟨resources, ⟨none, false, fun _ => .error .read⟩,
    ⟨some alphabet, some cap, some deadline, some repeatLimit, some dot, some exitCode⟩,
    pattern alphabet, subject alphabet accepts, rule, false, false⟩

def config (alphabet : Alphabet) (cap deadline repeatLimit : Nat) (dot : Bool) (exitCode : Int)
    (valid : ValidConfig ⟨alphabet, cap, deadline, repeatLimit, dot, exitCode⟩) : Checked :=
  ⟨⟨alphabet, cap, deadline, repeatLimit, dot, exitCode⟩, valid⟩

def tree (alphabet : Alphabet) : Parsed := ⟨MatchRelM3Coverage.literal alphabet, 1⟩

theorem typed (alphabet : Alphabet) (cap deadline repeatLimit : Nat) (dot : Bool) (exitCode : Int)
    (rule : MatchCLI.Rule) (accepts : Bool)
    (capWidth : cap ≤ resources.wordMax) (deadlineWidth : deadline < 2^64)
    (repeatWidth : repeatLimit ≤ resources.wordMax)
    (valid : ValidConfig ⟨alphabet, cap, deadline, repeatLimit, dot, exitCode⟩) :
    Typed resources.wordMax (job alphabet cap deadline repeatLimit dot exitCode rule accepts).flags := by
  have exit : 1 ≤ exitCode ∧ exitCode ≤ 255 := valid.1
  simp only [Typed, job, Option.some.injEq, forall_eq']
  exact ⟨capWidth, repeatWidth, deadlineWidth, by omega⟩

theorem startup_exact (alphabet : Alphabet) (cap deadline repeatLimit : Nat) (dot : Bool) (exitCode : Int)
    (rule : MatchCLI.Rule) (accepts : Bool)
    (valid : ValidConfig ⟨alphabet, cap, deadline, repeatLimit, dot, exitCode⟩)
    (render : Error → String) :
    startup render (job alphabet cap deadline repeatLimit dot exitCode rule accepts) =
      .ok (config alphabet cap deadline repeatLimit dot exitCode valid, ByteArray.empty) := by
  apply (MatchConfig.startup_ok ..).mpr
  refine ⟨(MatchConfig.check_ok ..).mpr ?_, rfl⟩
  change RegexConfig.validate ⟨alphabet, cap, deadline, repeatLimit, dot, exitCode⟩ = .ok _
  exact (RegexConfig.validate_exact ..).mpr ⟨valid, rfl⟩

theorem parse_exact (alphabet : Alphabet) (cap deadline repeatLimit : Nat) (dot : Bool) (exitCode : Int)
    (rule : MatchCLI.Rule) (accepts : Bool)
    (valid : ValidConfig ⟨alphabet, cap, deadline, repeatLimit, dot, exitCode⟩) :
    let j := job alphabet cap deadline repeatLimit dot exitCode rule accepts
    let c := config alphabet cap deadline repeatLimit dot exitCode valid
    ParserSites.parse (request j c).policy j.pattern = .ok (tree alphabet) := by
  apply (ParserSites.parse_ok ..).mpr
  let policy : RegexSourceLanguage.Policy := ⟨alphabet, dot, repeatLimit, resources.wordMax⟩
  change RustParserAnchors.checkedWhole policy (pattern alphabet) = .ok (tree alphabet)
  have whole : RustParserRecursive.wholeRun policy (pattern alphabet) = .ok (tree alphabet) := by
    cases alphabet <;> with_unfolding_all rfl
  simp [RustParserAnchors.checkedWhole, whole, bind, Except.bind, pure, Except.pure,
    tree, MatchRelM3Coverage.literal, RustParserAnchors.validateAnchors, RustParserAnchors.nested,
    RustSourceCandidates.subexprs, RustParserAnchors.isAnchor]

theorem graph_exact (alphabet : Alphabet) :
    MatchArena.Ready resources (tree alphabet).expr (graph alphabet) := by
  have built : RustNfaCompile.fromExpr resources (eraseAnchors (tree alphabet).expr) =
      some (graph alphabet) := by
    simpa [tree, MatchRelM3Coverage.literal, eraseAnchors] using
      MatchRelM3Coverage.exact_literal_arena alphabet
  have wf := (MatchArena.built built).1
  exact ⟨built, wf, MatchArena.mirror_wf wf, (MatchArena.reversed_ok wf).1, MatchArena.exact_pair built⟩

/-- A typed job with valid positive overrides directly supplies the parse,
    the unique stored graph and both source-language interpretations. -/
theorem coherent_literal (alphabet : Alphabet) (cap deadline repeatLimit : Nat) (dot : Bool) (exitCode : Int)
    (rule : MatchCLI.Rule) (accepts : Bool)
    (capWidth : cap ≤ resources.wordMax) (deadlineWidth : deadline < 2^64)
    (repeatWidth : repeatLimit ≤ resources.wordMax)
    (valid : ValidConfig ⟨alphabet, cap, deadline, repeatLimit, dot, exitCode⟩)
    (render : Error → String) :
    let j := job alphabet cap deadline repeatLimit dot exitCode rule accepts
    let c := config alphabet cap deadline repeatLimit dot exitCode valid
    startup render j = .ok (c, ByteArray.empty) ∧
    ParserSites.parse (request j c).policy j.pattern = .ok (tree alphabet) ∧
    MatchRelB4.CompiledGraph j c (tree alphabet) (graph alphabet) ∧
    ∀ other, MatchRelB4.CompiledGraph j c (tree alphabet) other → other = graph alphabet := by
  let started := startup_exact alphabet cap deadline repeatLimit dot exitCode rule accepts valid render
  let parsed := parse_exact alphabet cap deadline repeatLimit dot exitCode rule accepts valid
  have platform : 100000 ≤ resources.wordMax := by decide +kernel
  have sized := MatchArena.startup_size platform
    (typed alphabet cap deadline repeatLimit dot exitCode rule accepts capWidth deadlineWidth repeatWidth valid) started
  have ready := graph_exact alphabet
  have source := MatchArena.source_graph sized parsed ready
  refine ⟨started, parsed,
    ⟨ready, MatchArena.prepare_build ready.1, (MatchArena.coherent ready.1).sameLanguage, source⟩, ?_⟩
  rintro other ⟨otherReady, _⟩
  exact Option.some.inj (otherReady.1.symm.trans ready.1)

end RegexRel.MatchRelB4TypedLiteral
