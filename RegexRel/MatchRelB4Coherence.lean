module

public import RegexRel.MatchRelB4Admission
public import RegexRel.MatchRelB3Plan
public import RegexRel.MatchArena

@[expose] public section
namespace RegexRel.MatchRelB4

open MatchConfig (Job Checked Typed Sized request request_limits startup)
open MatchArena (Ready Room source)
open RustNfaArena (Nfa interpret)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)

def CompiledGraph (job : Job) (config : Checked) (tree : Parsed) (graph : Nfa) : Prop :=
  ∃ ready : Ready job.rs tree.expr graph,
    RustPublicDirectAstDispatch.prepare job.rs (eraseAnchors tree.expr) =
      some ⟨graph, MatchArena.coherent ready.1⟩ ∧
    (interpret graph ready.2.1).toMathlib.accepts = (eraseAnchors tree.expr).denote ∧
    (interpret graph ready.2.1).toMathlib.accepts = source job config ∧
    ∀ word : List Scalar,
      word ∈ (interpret (MatchArena.mirror graph) ready.2.2.1).toMathlib.accepts ↔
        word.reverse ∈ source job config

theorem compiled_graph_coherent {job : Job} {config : Checked} {tree : Parsed}
    (size : Sized job.rs.wordMax config.val)
    (parsed : ParserSites.parse (request job config).policy job.pattern = .ok tree)
    (room : Room job.rs tree.expr) :
    ∃! graph, CompiledGraph job config tree graph := by
  obtain ⟨graph, ready, unique⟩ := (MatchArena.allocated_iff size parsed).mpr room
  have meaning := MatchArena.source_graph size parsed ready
  refine ⟨graph,
    ⟨ready, MatchArena.prepare_build ready.1, (MatchArena.coherent ready.1).sameLanguage,
      meaning.1, meaning.2⟩, ?_⟩
  rintro other ⟨otherReady, _⟩
  exact unique other otherReady

/-- The original request determines the parse, the compiler admission, and
    one graph whose accepted words agree with the source text. The exact
    reverse language and original-graph interpretation follow together. -/
theorem compiled_request_coherent {job : Job} {config : Checked} {bytes : ByteArray}
    {render : RegexConfig.Error → String}
    (platform : 100000 ≤ job.rs.wordMax) (typed : Typed job.rs.wordMax job.flags)
    (started : startup render job = .ok (config, bytes))
    (admitted : TextAdmitted job config) :
    ∃ tree, ParserSites.parse (request job config).policy job.pattern = .ok tree ∧
      tree.next = job.pattern.length ∧
      RustParserSound.AllSpans job.pattern tree.expr ∧
      (eraseAnchors tree.expr).denote = source job config ∧
      ∃! graph, CompiledGraph job config tree graph := by
  have size := MatchArena.startup_size platform typed started
  obtain ⟨tree, parsed, room⟩ := (text_admitted_iff job config).mp admitted
  have limits := request_limits job config size
  have language := MatchRelB2.parsed_language (request job config)
    (Nat.le_trans limits.1 limits.2.1) limits.2.2.2.2.2
  rw [show ParserSites.parse (request job config).policy (request job config).pattern = .ok tree
    from parsed] at language
  exact ⟨tree, parsed, language.1, language.2.1, language.2.2.2.2.2,
    compiled_graph_coherent size parsed room⟩

end RegexRel.MatchRelB4
