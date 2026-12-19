module
public import RegexRel.MatchRelG3Lift
public import RegexRel.MatchRelB2MirClassRefine
public import RegexRel.MatchRelD3MirDagConstruct
public import RegexRel.MatchRelD2MirDerivativeConstruct
@[expose] public section
namespace RegexRel.MatchRelG3Integrated
open MatchRelG3Lift (lift embed parser observe convert)
open MatchRelG3Analyze (run captured captured_frontend_refusal)
open MatchRelG3Measured (Hashes Analyzer assembled)
open MatchRelG3Domain (Certified Receipt)
open MatchRelG3CliControl (AnalysisError)
open MatchRelG3Execution (compile)
open MatchRelB2MirClassRefine (classAlt)
open MatchRelB2MirAtomRefine (atomGrammarAlt)
open MatchRelA4Unsupported (ofSyntax ofIssue)
open MatchRelG3Analyzed (invocation)
open MatchConfig (Job Checked request)
open MatchOrient (Run)
open MatchCLI (Reply Request)
open MatchSource (Samples)
open RegexConfig (Selection)
open RustNfaArena (Resources)
open MatchRelD3MirAntimirov (walkImage packRaw)
open RustResidualMatch (antimirov seed)
open RustPublicParsedMatch (sourceWord)
open RustAntimirovSearch (sourceForm)
open MatchRelG3Dispatch (WorkerCalls)

theorem grammar : classAlt = MatchRelB2MirParse.parserSitesAlt := by
  rw [MatchRelB2MirClassRefine.class_alt_exact, MatchRelB2MirEscapeRefine.escape_alt_exact,
    MatchRelB2MirCountRefine.combined_alt_exact]

theorem parsed (s : String) (q : Request) :
    parser classAlt s q =
      match ParserSites.parse q.policy s with
      | .ok x => some (.ok x)
      | .error f => some (.error (MatchRelA4Unsupported.rejectionError f.report)) := by
  unfold parser
  rw [grammar,MatchRelB2MirParseRefine.captured_inner]
  cases ParserSites.parse q.policy s with
  | ok _ => rfl
  | error f =>
    have hint := MatchRelB2MirWire.native_hint f
    dsimp only
    unfold MatchRelG3Lift.publicError
    rw [hint]
    simp only [MatchRelB2MirParse.Plan.withDefaultHint, MatchRelB2MirWire.nativeError,
      MatchRelB2MirParse.Error.ofFault]
    by_cases missing : (MatchRelB2MirParse.initialHint f).isNone = true <;>
      simp only [missing,↓reduceIte] <;> cases f.report <;> rfl

def methods (h : Hashes) (rs : Resources) (samples : Samples) : WorkerCalls Request :=
  {MatchRelG3Workers.workers rs samples (MatchRelD2MirDerivative.recursiveMemoWithConstructs h.derivative) []
      h.partials with
    antimirov := fun expr input q =>
      let cfg : MatchRelD3MirAntimirov.Config := ⟨q.cap,q.deadline,2^64-1⟩
      (walkImage antimirov (MatchRelD3MirDag.composedMemo h.partials) MatchRelD3MirAntimirov.captured
        cfg samples (sourceWord input) (seed (sourceForm expr)) [] 0).toOption.map fun out =>
          packRaw MatchRelD3MirAntimirov.captured input (MatchSource.clock samples out.polls) out.report}

theorem constructor_calls (h : Hashes) (rs : Resources) (samples : Samples) :
    methods h rs samples = MatchRelG3Recursive.methods h rs samples := by
  unfold methods
  rw [MatchRelD2MirDerivative.recursive_memo_with_constructs_eq,MatchRelD3MirDag.composed_memo_eq]
  rfl

def base (h : Hashes) (rs : Resources) (u : Run) (samples : Samples) : Analyzer :=
  {assembled (methods h rs samples) rs u with
    parse := MatchRelG3Execution.parse classAlt, compile := compile rs}

def analyze (h : Hashes) (j : Job) (c : Checked) (sel : Selection) (u : Run) (samples : Samples) :=
  observe u.t.renderingMs (run captured (lift (base h j.rs u samples) classAlt u.t) (invocation j c sel))

variable {ext : RegexConfig.Error → String} {j : Job} {sel : Selection}
  {u : Run} {samples : Samples} {r : Receipt}

theorem regular (h : Hashes) (j : Job) (c : Checked) (sel : Selection) (u : Run) (samples : Samples)
    {x : RustParserRecursive.Parsed} (ok : ParserSites.parse (request j c).policy j.pattern = .ok x) :
    analyze h j c sel u samples = observe u.t.renderingMs (embed (MatchRelG3Reply.projected h j c sel u samples)) := by
  have old : (base h j.rs u samples).parse j.pattern (request j c) = some (.ok x) := by
    simp only [base,MatchRelG3Execution.parse,grammar,MatchRelB2MirParseRefine.captured_inner,ok]
  have same : base h j.rs u samples = MatchRelG3Execution.services atomGrammarAlt h j.rs u samples := by
    unfold base MatchRelG3Execution.services
    rw [constructor_calls,MatchRelG3Execution.methods_eq,grammar,MatchRelB2MirAtomRefine.atom_grammar_alt_exact]
  have new : parser classAlt j.pattern (request j c) = some (.ok x) := by rw [parsed,ok]
  unfold analyze MatchRelG3Reply.projected
  rw [MatchRelG3Lift.regular _ _ _ _ x old new, same]

theorem admitted (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (target : j.rs.wordMax < 2^64) (addressable : j.subject.utf8ByteSize < 2^64)
    (cert : Certified ext j sel u samples r) (h : Hashes) :
    analyze h j r.config sel u samples =
      if r.analysis.observation.data.total < 2^128 then
        some (.ok (.normal (r.analysis.document j r.config u))) else none := by
  rw [regular _ _ _ _ _ _ cert.2.1.parsed,
    MatchRelG3Reply.execute_selected platform typed target addressable cert]
  split
  · rw [MatchRelG3Lift.validated]
    simp only [MatchRelG3Reply.fromProjection,MatchRelG3Reply.projected_document platform typed cert,
      Option.map_some]
  · rfl

end RegexRel.MatchRelG3Integrated
