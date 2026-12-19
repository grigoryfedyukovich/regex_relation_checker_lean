module
public import RegexRel.MatchRelG3Branches
@[expose] public section
namespace RegexRel.MatchRelG3Total
open MatchRelG3Integrated (process analyze)
open MatchRelG3Measured (Hashes)
open MatchRelG3Domain (Certified Receipt Admissible)
open MatchRelG3Linked (Linked)
open MatchRelG3Process (published output)
open MatchConfig (Job Checked request startup)
open MatchOrient (Run)
open MatchCLI (Issue SyntaxError Process)
open MatchSource (Samples)
open RegexConfig (Selection)
open MatchArena (Room)
open RustParserRecursive (Parsed)

variable {ext : RegexConfig.Error → String} {j : Job} {sel : Selection} {c : Checked} {header : ByteArray}
  {u : Run} {samples : Samples} {r : Receipt} {f : ParserSites.Fault}

theorem out_of_room (h : Hashes) (sel : Selection) (u : Run) (samples : Samples)
    {x : Parsed} (parsed : ParserSites.parse (request j c).policy j.pattern = .ok x)
    (lack : ¬ Room j.rs x.expr) :
    analyze h j c sel u samples = none := by
  let a := MatchRelG3Execution.services MatchRelB2MirAtomRefine.atomGrammarAlt h j.rs u samples
  let i := MatchRelG3Analyzed.invocation j c sel
  have parse : a.parse i.pattern i.config = some (.ok x) := by
    simp only [a,i,MatchRelG3Analyzed.invocation,MatchRelG3Execution.services,MatchRelG3Execution.parse,
      MatchRelB2MirAtomRefine.atom_grammar_alt_exact,MatchRelB2MirParseRefine.captured_inner,parsed]
  have fail : a.compile x = none := by
    change MatchRelG3Execution.compile j.rs x = none
    rw [MatchRelG3Execution.compile, MatchRelC2Compile.linked_compile_exact]
    cases e : RustNfaCompile.fromExpr j.rs (RustParserAnchors.eraseAnchors x.expr) with
    | none => rfl
    | some g => exact False.elim (lack (((MatchArena.erased_compiles ..).mp ⟨g,e⟩).2))
  have absent : MatchRelG3Analyze.run MatchRelG3Analyze.captured a i = none := by
    rw [MatchRelG3Analyze.captured_analyzer_refines]
    simp only [MatchRelG3Analyze.contract,parse,fail,Option.bind_eq_bind,Option.bind_some,Option.bind_none]
  rw [MatchRelG3Integrated.regular _ _ _ _ _ _ parsed]
  unfold MatchRelG3Reply.projected
  rw [absent]
  rfl

theorem no_process (h : Hashes) (sel : Selection) (u : Run) (samples : Samples)
    (json : Bool) (old : Nat) (args : List String) (start : startup ext j = .ok (c,header))
    {x : Parsed} (parsed : ParserSites.parse (request j c).policy j.pattern = .ok x)
    (lack : ¬ Room j.rs x.expr) :
    process h ext j sel u samples json old args = none := by
  unfold process MatchRelG3CliControl.executableMatchReply
  rw [MatchRelG3CliControl.executable_match_process,start]
  simp only [out_of_room h sel u samples parsed lack,Option.bind_eq_bind,Option.bind_none]

/-- Analysis outcomes retain the stage of refusal. In particular an arena
shortage cannot be interpreted as an UNKNOWN report or a syntax error. -/
inductive Outcome where
  | rejected (p : Process)
  | invalid (header : ByteArray) (issue : SyntaxError)
  | unsupported (config : Checked) (header : ByteArray) (issue : Issue)
  | noRoom (x : Parsed)
  | evaluated (r : Receipt)

def emit (j : Job) (sel : Selection) (u : Run) (json : Bool) : Outcome → Option Process
  | .rejected p => some p
  | .invalid b e => some ⟨2,b,MatchCLI.syntaxBytes e⟩
  | .unsupported cfg b issue =>
    if u.t.parsingMs + u.t.renderingMs < 2^128 then
      some (output j cfg b sel json (.declined (MatchCLI.earlyDoc (request j cfg) u.t issue))) else none
  | .noRoom _ => none
  | .evaluated record => published j sel u record json

def Explains (ext : RegexConfig.Error → String) (j : Job) (sel : Selection) (u : Run)
    (samples : Samples) (result : Outcome) : Prop := by
  classical
  exact match startup ext j with
  | .error p => result = .rejected p
  | .ok (cfg,b) =>
    match ParserSites.parse (request j cfg).policy j.pattern with
    | .error fault =>
      match fault.report with
      | .invalid issue => result = .invalid b issue
      | .declined issue => result = .unsupported cfg b issue
    | .ok x =>
      if Room j.rs x.expr then ∃ record, Certified ext j sel u samples record ∧
          Linked j record ∧ result = .evaluated record
      else result = .noRoom x

theorem unique_outcome (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (ext : RegexConfig.Error → String) (sel : Selection) (u : Run) (samples : Samples) :
    ∃! result, Explains ext j sel u samples result := by
  unfold Explains
  cases start : startup ext j with
  | error p => exact ⟨_,rfl,fun _ eq => eq⟩
  | ok cfg =>
    obtain ⟨cfg,b⟩ := cfg
    dsimp only
    cases parsed : ParserSites.parse (request j cfg).policy j.pattern with
    | error f =>
      dsimp only
      cases f.report <;> exact ⟨_,rfl,fun _ eq => eq⟩
    | ok tree =>
      dsimp only
      by_cases fits : Room j.rs tree.expr
      · simp only [ite_eq_left fits]
        have admitted : Admissible ext j :=
          ⟨cfg,b,start,(MatchRelB4.text_admitted_iff j cfg).mpr ⟨tree,parsed,fits⟩⟩
        obtain ⟨record,ok,one⟩ :=
          (MatchRelG3Linked.match_release_linked platform typed ext sel u samples).mp admitted
        refine ⟨_,⟨record,ok.1,ok.2,rfl⟩,?_⟩
        rintro _ ⟨y,hy,link,rfl⟩
        exact congrArg Outcome.evaluated (one y ⟨hy,link⟩)
      · simp only [ite_eq_right fits]
        exact ⟨_,rfl,fun _ eq => eq⟩

theorem all_processes (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (target : j.rs.wordMax < 2^64) (addressable : j.subject.utf8ByteSize < 2^64)
    {result : Outcome} (ok : Explains ext j sel u samples result)
    (h : Hashes) (json : Bool) (old : Nat) (args : List String) :
    process h ext j sel u samples json old args = emit j sel u json result := by
  unfold Explains at ok
  cases start : startup ext j with
  | error p =>
    simp only [start] at ok
    subst result
    exact MatchRelG3Integrated.startup_failure h sel u samples json old args start
  | ok cfg =>
    obtain ⟨cfg,b⟩ := cfg
    simp only [start] at ok
    cases parsed : ParserSites.parse (request j cfg).policy j.pattern with
    | error f =>
      simp only [parsed] at ok
      cases kind : f.report with
      | invalid issue =>
        simp only [kind] at ok
        subst result
        exact MatchRelG3Integrated.syntax_failure h sel u samples json old args start parsed kind
      | declined issue =>
        simp only [kind] at ok
        subst result
        exact MatchRelG3Integrated.unsupported_output h sel u samples json old args start parsed kind
    | ok tree =>
      simp only [parsed] at ok
      split at ok
      · obtain ⟨record,cert,_,rfl⟩ := ok
        exact MatchRelG3Integrated.valid_output platform typed target addressable cert h json old args
      · exact ok.symm ▸ no_process h sel u samples json old args start parsed (by assumption)

/-- All typed jobs, with no caller-provided successful startup, parse, graph,
verdict or receipt. Both renderers observe one outcome for every hash layout.
The abstract clocks, decoded file inputs and render cost remain parameters. -/
theorem match_release_verified_model (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (target : j.rs.wordMax < 2^64) (addressable : j.subject.utf8ByteSize < 2^64)
    (ext : RegexConfig.Error → String) (sel : Selection) (u : Run) (samples : Samples) :
    ∃! result, Explains ext j sel u samples result ∧
      ∀ h json old args, process h ext j sel u samples json old args = emit j sel u json result := by
  obtain ⟨result,ok,one⟩ := unique_outcome platform typed ext sel u samples
  exact ⟨result,⟨ok,all_processes platform typed target addressable ok⟩,fun x hx => one x hx.1⟩

end RegexRel.MatchRelG3Total
