module

public import RegexRel.SourceMatch.Trust.RecursiveFrames
public import RegexRel.SourceMatch.Trust.FrameHistory
public import RegexRel.SourceMatch.Trust.ForwardMatch

/-! The narrowed frontend feeds the graph constructor and the full forward
worker. The old parser is used as a specification in the proofs only.
Equality of complete modeled results includes every worker observation,
both classes of cleanup events and the validation and report fields. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.FrameMatch

open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3Lift (Wire)
open MatchRelB2MirEndpoint (defaultAddress)
open RustNfaArena (Resources)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)
open PublicMatchExecution (ImageText Result Analysis)
open RecursiveFrames (Family)
open ParserFrames (raw)

structure Certificate (files : PublicPin.Files) where
  base : ForwardMatch.Certificate files
  exits : ParserReleases.Program
  decoded : ParserReleases.decode (ImageText base.base.charset) = some exits
  number : NumberClosure.Image (ImageText base.base.charset)
  faults : FaultReturn.Image (ImageText base.base.charset)

def certify (files : PublicPin.Files) : Option (Certificate files) := do
  let base ← ForwardMatch.certify files
  let mir := ImageText base.base.charset
  match checked : ParserReleases.decode mir with
  | none => none
  | some exits => return ⟨base,exits,checked,← NumberClosure.certify mir,← FaultReturn.load mir⟩

variable {files : PublicPin.Files} {mir : String}

def image (c : Certificate files) : ParserFrames.Image (ImageText c.base.base.charset) :=
  ⟨⟨(PublicMatchExecution.parser c.base.base).base,c.number⟩,c.faults⟩

def project (r : RecursiveFrames.Receipt) : RecursiveCleanup.ParsedRun :=
  ⟨r.outer,FrameHistory.project r.nested⟩

private theorem attach_project (hint : HintOwnership.Certificate mir)
    (events : List ParserFrames.Event) (out : Option (ParserCleanup.Result Parsed)) :
    (out.bind (RecursiveFrames.attach hint events)).map project =
      (do
        let root ← out
        match root.output with
        | .ok _ => return ⟨root,FrameHistory.project events⟩
        | .error e =>
          let hinted ← (HintOwnership.apply hint.program e).map Prod.fst
          return ⟨{root with output := .error hinted},FrameHistory.project events⟩) := by
  cases out with
  | none => rfl
  | some r =>
    cases r with
    | mk answer drops =>
      cases answer with
      | ok => rfl
      | error e =>
        cases h : HintOwnership.apply hint.program e with
        | none => simp [RecursiveFrames.attach,h,Bind.bind]
        | some pair =>
          obtain ⟨v,released⟩ := pair
          simp [RecursiveFrames.attach,h,Bind.bind,project]

/-- The unhinted answer and the event trace correspond to the same
invocation at the exact input-dependent depth. -/
theorem child_projection {p : ParserReleases.Program} (check : ParserReleases.decode mir = some p)
    (im : ParserFrames.Image mir) (cl : ClassCleanup.Image mir) (same : im.base.charset = cl.base)
    (cfg : NativeConfig) (s : ClassRoute.Ready) (start : s.state.pos = 0)
    (fam : Family s.state.input) :
    ∃ answer nested, VectorFrames.run p im cfg.policy s (RecursiveFrames.fuel s.state.input)
        s.state.pos = some (answer,nested) ∧
      answer.map (fun tree => (tree,tree.next)) =
        RecursiveCleanup.recursiveOutput
          (ClassCleanup.grammar RecursiveCleanup.canonical cl defaultAddress cfg.policy s).output ∧
      FrameHistory.project nested =
        (ClassCleanup.grammar RecursiveCleanup.canonical cl defaultAddress cfg.policy s).events := by
  obtain ⟨cs,bad,text,live,low⟩ := fam
  have src : s.state.input.toList.drop s.state.pos = cs ++ VectorFrames.suffix bad := by
    rw [start,List.drop_zero,text]
  have ok := RecursiveFrames.lower_admitted cfg.policy low
  have fits := RecursiveFrames.fits cfg
  have depth := RecursiveFrames.room _ _ _ text
  refine ⟨_,_,VectorFrames.run_exact check im defaultAddress cfg.policy s _ _ cs bad
    src live ok fits depth,?_,FrameHistory.events im cl same defaultAddress cfg.policy s
      cs bad src live ok fits⟩
  rw [ClassCleanup.grammar_output _ rfl,← same,← RepeatParser.recurse_exact im.base]
  unfold RepeatParser.recurse RecursiveFrames.fuel
  cases (RepeatParser.layer im.base defaultAddress cfg.policy s
    (6 * (s.state.input.toList.length + 1))).alt s.state.pos <;> rfl

theorem parser_exact (c : Certificate files) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) (fam : Family text) :
    (RecursiveFrames.entry c.exits (image c) c.base.hint cfg text).map project =
    HintOwnership.parse c.base.hint c.base.base.recursive c.base.base.parserExit
      (PublicMatchExecution.parser c.base.base) cfg text := by
  let cl := PublicMatchExecution.parser c.base.base
  let s := ClassRoute.boot cl.base.norm.classes.sh.esc.cls text width
  have start : s.state.pos = 0 := by unfold s; rw [ClassRoute.boot_exact]; rfl
  have input : s.state.input = text := by unfold s; rw [ClassRoute.boot_exact]; rfl
  obtain ⟨answer,nested,ran,returned,history⟩ :=
    child_projection c.decoded (image c) cl rfl cfg s start (by rw [input]; exact fam)
  have outer := RecursiveFrames.outer_steps cl.base.norm.classes.sh s answer
  rw [returned] at outer
  erw [RecursiveFrames.entry,dite_eq_left width, RecursiveFrames.fromCursor,ran]
  simp only [Bind.bind,Option.bind_some]
  erw [(ParserReleases.decode_exact c.decoded).1,outer,attach_project,history]
  rw [HintOwnership.parse,dite_eq_left width,(RecursiveCleanup.decode_exact c.base.base.recursiveChecked).2.1,
    (ParserCleanup.decode_exact c.base.base.parserChecked).2.2]
  rfl

def prepare (c : Certificate files) (rs : Resources) (cfg : NativeConfig) (pattern : String) :
    Option (MatchPipeline.Prepared × List (Nat × Nat) × List RecursiveCleanup.Event) := do
  let parsed ← (RecursiveFrames.entry c.exits (image c) c.base.hint cfg pattern).map project
  match parsed.result.output with
  | .error e => return (.error e,parsed.result.drops,parsed.events)
  | .ok tree =>
    let base := c.base.base
    let core := base.charset.base.decoded.base
    let graph ← ArenaOwnership.fromExpr base.arena core.nodes core.prior.base.shared.compiler
      core.prior.base.shared.outer.core.exec.base.compiler Build.witness rs (eraseAnchors tree.expr)
    return (.ok (tree,graph),parsed.result.drops,parsed.events)

theorem prepare_exact (c : Certificate files) (rs : Resources) (cfg : NativeConfig)
    (pattern : String) (width : pattern.utf8ByteSize < 2^64) (fam : Family pattern) :
    prepare c rs cfg pattern = HintOwnership.prepare c.base.base c.base.hint rs cfg pattern := by
  rw [prepare,parser_exact c cfg pattern width fam]
  rfl

def run (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) : Option Result := do
  let (prepared,drops,events) ← prepare c rs cfg pattern
  match prepared with
  | .error e =>
    let output ← MatchRoute.finish time cfg pattern input (.error e)
    return ⟨output,drops,events,none⟩
  | .ok (tree,graph) =>
    let a ← ForwardMatch.analyze c.base rs time cfg graph input
    let output ← MatchCleanup.finish c.base.base.analyzerExit tree graph a.report a.validation
    return ⟨output,drops,events,some a⟩

theorem run_exact (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) (width : pattern.utf8ByteSize < 2^64)
    (fam : Family pattern) :
    run c rs time cfg pattern input = ForwardMatch.run c.base rs time cfg pattern input := by
  rw [run,prepare_exact c rs cfg pattern width fam]
  rfl

def execute (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) : Wire :=
  (run c rs time cfg pattern input).map Result.output

theorem full_return (c : Certificate files) {rs : Resources} {time : Public.Time}
    {cfg : NativeConfig} {pattern input : String} (domain : Public.Domain rs time cfg pattern input)
    (fam : Family pattern) :
    execute c rs time cfg pattern input = Public.analyze files rs time cfg pattern input ∧
      Public.Result files.nfa rs time cfg pattern input (execute c rs time cfg pattern input) := by
  have bound := domain.parser.bytes
  unfold MatchRelB2MirSafety.sliceLimit at bound
  rw [execute,run_exact c rs time cfg pattern input (by omega) fam]
  exact ForwardMatch.full_return c.base domain

/-- No graph or timed worker exists on the unfinished-bound return. The
syntax error carries the original byte offsets and the default hint. -/
theorem malformed (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) (width : pattern.utf8ByteSize < 2^64)
    (cs : List Char) (text : pattern.toList = cs ++ ['{','2'])
    (live : cs ≠ []) (low : RecursiveFrames.Lower cs) :
    run c rs time cfg pattern input =
      some ⟨(.error (MatchRelG3Lift.convert (RecursiveFrames.diagnostic pattern)),[]),
        [(23,3)],FrameHistory.project (VectorFrames.history pattern 0 cs true),none⟩ := by
  rw [run, prepare,RecursiveFrames.failure c.decoded (image c) c.base.hint cfg pattern width
    cs text live low]
  rfl

/-- A returned analysis exposes the precise tree fed to construction.
No successful parse or graph is a premise of this theorem. -/
theorem returned_analysis (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) (width : pattern.utf8ByteSize < 2^64)
    (cs : List Char) (text : pattern.toList = cs) (live : cs ≠ []) (low : RecursiveFrames.Lower cs)
    {result : Result} {a : Analysis} (returned : run c rs time cfg pattern input = some result)
    (observed : result.analysis = some a) :
    let tree := RecursiveFrames.tree pattern cs
    ∃ graph, Build.run rs tree = some graph ∧ RustNfaArena.NfaWF rs graph ∧
      ForwardMatch.analyze c.base rs time cfg graph input = some a ∧
      MatchCleanup.finish c.base.base.analyzerExit tree graph a.report a.validation = some result.output ∧
      result.parserDrops = [(20,3)] ∧
      result.recursiveEvents = FrameHistory.project (VectorFrames.history pattern 0 cs false) := by
  have fam : Family pattern := ⟨cs,false,by simpa [VectorFrames.suffix] using text,live,low⟩
  rw [run] at returned
  obtain ⟨⟨prepared,drops,events⟩,ready,done⟩ := Option.bind_eq_some_iff.mp returned
  have built := ready
  rw [prepare,RecursiveFrames.success c.decoded (image c) c.base.hint cfg pattern width cs
    text live low] at ready
  simp only [Option.map_some, Bind.bind, Option.bind_some,project] at ready
  obtain ⟨graph,_,same⟩ := Option.bind_eq_some_iff.mp ready
  cases same
  obtain ⟨actual,ran,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨output,cleaned,eq⟩ := Option.bind_eq_some_iff.mp done
  cases eq
  cases observed
  rw [prepare_exact c rs cfg pattern width fam,HintOwnership.prepare_exact] at built
  obtain ⟨_,graphBuilt,wf⟩ := PublicMatchExecution.prepared_graph c.base.base rs cfg pattern width built
  exact ⟨graph,graphBuilt,wf,ran,cleaned,rfl,rfl⟩

end RegexRel.SourceMatch.Trust.FrameMatch
