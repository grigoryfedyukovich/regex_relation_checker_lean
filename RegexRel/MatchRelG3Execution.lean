module

public import RegexRel.MatchRelG3Recursive
public import RegexRel.MatchRelD3MirDagPlan
public import RegexRel.MatchRelB2MirGrammarRefine
public import RegexRel.MatchRelC2BuilderRefine
public import RegexRel.MatchRelG3ConfigStartup

@[expose] public section
namespace RegexRel.MatchRelG3Execution

open RustAstAdapter (Expr)
open RustNfaArena (Nfa Resources)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)
open RustAntimirovSearch (NormalForm sourceForm)
open RustPublicParsedMatch (sourceWord)
open RustResidualMatch (antimirov seed)
open MatchReport (Record RawResult)
open MatchCLI (Request)
open MatchSource (Samples)
open MatchOrient (Run)
open MatchRelD2MemoWalk (PrivateMemo)
open MatchRelD3MemoWalk (FormMemo TermKey)
open MatchRelD3MirDag (rawFormWithTraversal raw_form_traversal_exact)
open MatchRelD3MirPartial (recursiveRawMemo recursiveCalls)
open MatchRelD3MirAntimirov (walkImage packRaw)
open MatchRelG3Dispatch (WorkerCalls)
open MatchRelG3Measured (Analyzer Hashes assembled metadata)
open MatchRelG3Domain (Certified Receipt Admissible)
open MatchRelG3Linked (Linked)
open MatchRelG3Config (executableStartup executable_startup_eq)
open MatchRelB2MirGrammarRefine (grammarAlt grammar_alt_exact)
open MatchConfig (Job)
open MatchRelC2Compile (pinnedRoot pinnedBuilder)
open MatchRelG3Analyze (run captured Cleanup)

def traversal (hash : TermKey → UInt64) :=
  rawFormWithTraversal MatchRelD3MirFormCaptured.captured (recursiveCalls hash)

theorem traversal_eq (hash : TermKey → UInt64) :
    traversal hash = (recursiveRawMemo hash).resolve := by
  funext memo form c
  exact raw_form_traversal_exact _ _ _ _ _

def frontier (hash : TermKey → UInt64) : PrivateMemo antimirov FormMemo where
  Valid := (recursiveRawMemo hash).Valid
  resolve := traversal hash
  exact := by rw [traversal_eq]; exact (recursiveRawMemo hash).exact

theorem frontier_eq (hash : TermKey → UInt64) : frontier hash = recursiveRawMemo hash := by
  have same := traversal_eq hash
  generalize h : frontier hash = x
  have v : x.Valid = (recursiveRawMemo hash).Valid := by rw [← h]; rfl
  have r : x.resolve = (recursiveRawMemo hash).resolve := by rw [← h]; exact same
  clear h same
  generalize recursiveRawMemo hash = y at *
  cases x
  cases y
  cases v
  cases r
  rfl

def partials (hash : TermKey → UInt64) (samples : Samples) (expr : Expr) (input : String)
    (q : Request) : Option RawResult :=
  let cfg : MatchRelD3MirAntimirov.Config := ⟨q.cap,q.deadline,2^64-1⟩
  (walkImage antimirov (frontier hash) MatchRelD3MirAntimirov.captured cfg samples (sourceWord input)
    (seed (sourceForm expr)) [] 0).toOption.map fun out =>
      packRaw MatchRelD3MirAntimirov.captured input (MatchSource.clock samples out.polls) out.report

def methods (h : Hashes) (rs : Resources) (samples : Samples) : WorkerCalls Request :=
  {MatchRelG3Recursive.methods h rs samples with antimirov := partials h.partials samples}

theorem methods_eq (h : Hashes) (rs : Resources) (samples : Samples) :
    methods h rs samples = MatchRelG3Recursive.methods h rs samples := by
  have same : partials h.partials samples = MatchRelG3Recursive.partials h.partials samples := by
    funext e input q
    unfold partials
    rw [frontier_eq]
    rfl
  unfold methods
  rw [same]
  rfl

def parse (alt : MatchRelB2MirParse.Alt) (input : String) (q : Request) :
    Option (Except Empty Parsed) :=
  match MatchRelB2MirCaptured.captured.inner alt q.policy input with
  | .ok tree => some (.ok tree)
  | .error _ => none

def compile (rs : Resources) (tree : Parsed) :=
  pinnedRoot.execute pinnedBuilder.buildFrom rs (eraseAnchors tree.expr)

/-- The typed configuration has already been decoded from any files.
The atom and braced repeat programs are modeled callees in this layer. -/
def services (alt : MatchRelB2MirParse.Alt) (h : Hashes) (rs : Resources)
    (u : Run) (samples : Samples) : Analyzer :=
  {assembled (methods h rs samples) rs u with parse := parse alt, compile := compile rs}

theorem service_eq (alt : MatchRelB2MirParse.Alt) (same : alt = MatchRelB2MirParse.parserSitesAlt)
    (h : Hashes) (rs : Resources) (u : Run) (samples : Samples) :
    services alt h rs u samples =
      MatchRelG3Assemble.services (MatchRelG3Recursive.methods h rs samples).invoke metadata rs u := by
  subst alt
  have eq : compile rs = MatchRelG3Measured.build rs := by
    funext tree
    exact (MatchRelC2Compile.linked_compile_exact rs _).trans
      (MatchRelC2Compile.pinned_root_refines rs _).symm
  unfold services
  rw [methods_eq, eq, ← MatchRelG3Measured.assembly]
  rfl

def analyze (alt : MatchRelB2MirParse.Alt) (h : Hashes) (ext : RegexConfig.Error → String)
    (j : Job) (sel : RegexConfig.Selection) (u : Run) (samples : Samples) :
    Option (Except MatchRelA4ValidateDecode.Error Record × List Cleanup) := do
  let (config,_) ← (executableStartup ext j).toOption
  run captured (services alt h j.rs u samples) (MatchRelG3Analyzed.invocation j config sel)

theorem execution_eq (alt : MatchRelB2MirParse.Alt) (same : alt = MatchRelB2MirParse.parserSitesAlt)
    (h : Hashes) (ext : RegexConfig.Error → String) (j : Job)
    (sel : RegexConfig.Selection) (u : Run) (samples : Samples) :
    analyze alt h ext j sel u samples =
      MatchRelG3Assemble.analyze (MatchRelG3Recursive.methods h j.rs samples).invoke
        metadata ext j sel u := by
  unfold analyze
  simp only [executable_startup_eq, service_eq alt same]
  rfl

variable {ext : RegexConfig.Error → String} {j : Job} {sel : RegexConfig.Selection}
  {u : Run} {samples : Samples} {r : Receipt}

theorem checked_execution (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (target : j.rs.wordMax < 2^64) (addressable : j.subject.utf8ByteSize < 2^64)
    (cert : Certified ext j sel u samples r) (h : Hashes) :
    analyze grammarAlt h ext j sel u samples =
      if r.analysis.observation.data.total < 2^128 then
        some (.ok r.analysis.observation.data, [.graph,.expression]) else none := by
  have count := (MatchRelA3Counters.scalar_count_le_utf8_bytes j.subject).trans_lt addressable
  rw [show (RustSearchWitness.decode j.subject).length = j.subject.length from
    MatchOrient.send_length .forward j.subject] at count
  have width := MatchRelG3Assemble.request_width platform typed target count cert
  exact (execution_eq grammarAlt grammar_alt_exact h ext j sel u samples).trans
    (MatchRelG3Assemble.analyzed platform typed cert width
      (MatchRelG3Recursive.methods_exact h j.rs samples) metadata)

end RegexRel.MatchRelG3Execution
