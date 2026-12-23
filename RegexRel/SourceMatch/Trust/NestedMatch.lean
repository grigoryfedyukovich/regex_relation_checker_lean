module

public import RegexRel.SourceMatch.Trust.NativeQuantFuel
public import RegexRel.SourceMatch.Trust.FrameMatch
public import RegexRel.SourceMatch.Trust.LeafAnalyzeValidation

/-! Consume the recursive parser receipt from the original text. Both
the builder and the error path read that receipt directly. No grammar
family, return PC, register contents or child contracts are parameters
of the public comparison. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NestedMatch

open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3Lift (Wire)
open MatchRelB2MirEndpoint (defaultAddress)
open RustNfaArena (Resources)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)
open PublicMatchExecution (Result Analysis)
open FrameMatch (Certificate image)
open NestedFrames (Receipt)
variable {files : PublicPin.Files}

def entry (c : Certificate files) (cfg : NativeConfig) (text : String) : Option Receipt :=
  NativeQuantFuel.parse (NativeQuantSpan.checked (image c) (ForwardMatch.library_image c.base))
    c.exits (image c) (PublicMatchExecution.parser c.base.base) c.base.hint cfg.policy text

theorem strict (c : Certificate files) (cfg : NativeConfig) (text : String) :
    entry c cfg text =
      NestedFuel.parse c.exits (image c) (PublicMatchExecution.parser c.base.base) c.base.hint cfg.policy text :=
  NativeQuantFuel.parse_exact _ c.decoded _ _ rfl _ _ _

theorem parser_exact (c : Certificate files) (cfg : NativeConfig) (text : String) :
    (entry c cfg text).map Receipt.visible =
    HintOwnership.parse c.base.hint c.base.base.recursive c.base.base.parserExit
      (PublicMatchExecution.parser c.base.base) cfg text := by
  let cl := PublicMatchExecution.parser c.base.base
  rw [strict,NestedFuel.parse_exact c.decoded _ _ rfl,
    (RecursiveCleanup.decode_exact c.base.base.recursiveChecked).2.1,
    (ParserCleanup.decode_exact c.base.base.parserChecked).2.2]
  exact NestedEntry.parseWith_exact c.decoded (image c) cl rfl c.base.hint cfg _
    (ClassFrames.erase_run c.exits c.decoded cl defaultAddress cfg.policy) text

theorem entered (c : Certificate files) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) :
    ∃ r, entry c cfg text = some r ∧ r.frame.outer.output = Parse.run cfg text := by
  have eq : ((entry c cfg text).map Receipt.visible).map
      (ParserCleanup.Result.output ∘ RecursiveCleanup.ParsedRun.result) =
      some (Parse.run cfg text) := by
    erw [parser_exact,HintOwnership.parse_exact,
      PublicMatchExecution.parse_exact c.base.base.recursiveChecked c.base.base.parserChecked,
      CharsetMatch.parse_exact _ cfg text width]
  cases h : entry c cfg text with
  | none => rw [h] at eq; contradiction
  | some r => rw [h] at eq; exact ⟨r,rfl,Option.some.inj eq⟩

def prepareUsing (c : Certificate files) (rs : Resources) (reading : Option Receipt) :
    Option (MatchPipeline.Prepared × List (Nat × Nat) × List RecursiveCleanup.Event) := do
  let parsed ← reading.map Receipt.visible
  match parsed.result.output with
  | .error e => return (.error e,parsed.result.drops,parsed.events)
  | .ok tree =>
    let base := c.base.base
    let core := base.charset.base.decoded.base
    let graph ← ArenaOwnership.fromExpr base.arena core.nodes core.prior.base.shared.compiler
      core.prior.base.shared.outer.core.exec.base.compiler Build.witness rs (eraseAnchors tree.expr)
    return (.ok (tree,graph),parsed.result.drops,parsed.events)

def prepare (c : Certificate files) (rs : Resources) (cfg : NativeConfig) (pattern : String) :
    Option (MatchPipeline.Prepared × List (Nat × Nat) × List RecursiveCleanup.Event) :=
  prepareUsing c rs (entry c cfg pattern)

theorem prepare_exact (c : Certificate files) (rs : Resources) (cfg : NativeConfig)
    (pattern : String) :
    prepare c rs cfg pattern = HintOwnership.prepare c.base.base c.base.hint rs cfg pattern := by
  rw [prepare,prepareUsing,parser_exact c cfg pattern]
  rfl

def finish (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String)
    (entryResult : Option (MatchPipeline.Prepared × List (Nat × Nat) × List RecursiveCleanup.Event)) :
    Option Result := do
  let (prepared,drops,events) ← entryResult
  match prepared with
  | .error e =>
    let output ← LeafAnalyzeReturns.finish time cfg pattern input e
    return ⟨output,drops,events,none⟩
  | .ok (tree,graph) =>
    let a ← ForwardMatch.analyze c.base rs time cfg graph input
    let output ← LeafAnalyzeValidation.finishValidation c.base.base.analyzerExit tree graph a.report a.validation
    return ⟨output,drops,events,some a⟩

def run (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) : Option Result :=
  finish c rs time cfg pattern input (prepare c rs cfg pattern)

theorem run_exact (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) :
    run c rs time cfg pattern input = ForwardMatch.run c.base rs time cfg pattern input := by
  simp only [run,finish,prepare_exact c rs cfg pattern,ForwardMatch.run,
    LeafAnalyzeReturns.finish_exact,LeafAnalyzeValidation.finishValidation_exact]
  rfl

def execute (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) : Wire :=
  (run c rs time cfg pattern input).map Result.output

theorem full_return (c : Certificate files) {rs : Resources} {time : Public.Time}
    {cfg : NativeConfig} {pattern input : String} (domain : Public.Domain rs time cfg pattern input) :
    execute c rs time cfg pattern input = Public.analyze files rs time cfg pattern input ∧
      Public.Result files.nfa rs time cfg pattern input (execute c rs time cfg pattern input) := by
  rw [execute,run_exact c rs time cfg pattern input]
  exact ForwardMatch.full_return c.base domain


theorem returned_analysis (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) (width : pattern.utf8ByteSize < 2^64)
    {result : Result} {a : Analysis} (returned : run c rs time cfg pattern input = some result)
    (observed : result.analysis = some a) :
    ∃ r tree graph, entry c cfg pattern = some r ∧ r.frame.outer.output = .ok tree ∧
      Parse.run cfg pattern = .ok tree ∧ Build.run rs tree = some graph ∧
      RustNfaArena.NfaWF rs graph ∧ ForwardMatch.analyze c.base rs time cfg graph input = some a ∧
      MatchCleanup.finish c.base.base.analyzerExit tree graph a.report a.validation = some result.output ∧
      result.parserDrops = r.frame.outer.drops ∧ result.recursiveEvents = r.events := by
  obtain ⟨r,read,output⟩ := entered c cfg pattern width
  rw [run,finish] at returned
  obtain ⟨⟨prepared,drops,events⟩,ready,done⟩ := Option.bind_eq_some_iff.mp returned
  have built := ready
  rw [prepare,read] at ready
  simp only [prepareUsing,Option.map_some,Bind.bind,Option.bind_some,Receipt.visible] at ready
  cases h : r.frame.outer.output with
  | error e =>
    rw [h] at ready
    cases ready
    obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp done
    cases same
    cases observed
  | ok tree =>
    rw [h] at ready
    obtain ⟨graph,_,same⟩ := Option.bind_eq_some_iff.mp ready
    cases same
    obtain ⟨actual,ran,done⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨output,cleaned,eq⟩ := Option.bind_eq_some_iff.mp done
    cases eq
    cases observed
    rw [prepare_exact,HintOwnership.prepare_exact] at built
    obtain ⟨parsed,graphBuilt,wf⟩ := PublicMatchExecution.prepared_graph c.base.base rs cfg pattern width built
    rw [LeafAnalyzeValidation.finishValidation_exact] at cleaned
    exact ⟨r,tree,graph,read,h,parsed,graphBuilt,wf,ran,cleaned,rfl,rfl⟩

end RegexRel.SourceMatch.Trust.NestedMatch
