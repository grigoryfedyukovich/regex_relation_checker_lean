module

public import RegexRel.SourceMatch.Trust.PackedArena
public import RegexRel.SourceMatch.Trust.PublicMatchExecution

/-! The parser and recursive compiler publish an owned array graph. Both
the timed analysis and the independent byte replay borrow that receiver.
Their projections preserve the public result and cleanup trace. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.PackedPublicMatch

open MatchRelA4Matches (Methods Result)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3Lift (Wire)
open RustNfaArena (Nfa Resources)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors)
open PackedArena (Graph)
open PublicMatchExecution (ImageText Analysis)

structure Certificate (files : PublicPin.Files) where
  base : PublicMatchExecution.Certificate files
  epsilon : PackedArena.EpsilonProgram
  checked : PackedArena.decodeEpsilon (ImageText base.charset) = some epsilon

def certify (files : PublicPin.Files) : Option (Certificate files) := do
  let base ← PublicMatchExecution.certify files
  match checked : PackedArena.decodeEpsilon (ImageText base.charset) with
  | none => none
  | some p => return ⟨base,p,checked⟩

def ofPublic (c : PublicMatchExecution.Certificate files) (epsilon : PackedArena.EpsilonProgram) : PackedArena.Program :=
  ⟨c.arena, epsilon, c.charset.base.decoded.base.prior.base.shared.compiler⟩

theorem public_program (c : PublicMatchExecution.Certificate files) {p : PackedArena.EpsilonProgram}
    (decoded : PackedArena.decodeEpsilon (PublicMatchExecution.ImageText c.charset) = some p) :
    ofPublic c p = PackedArena.canonical := by
  rw [ofPublic, ArenaOwnership.admitted c.arenaChecked, PackedArena.epsilon_admitted decoded,
    CompileRoute.admitted c.charset.base.decoded.base.prior.base.shared.compiled]
  rfl

def build (c : Certificate files) (rs : Resources) (tree : Parsed) : Option Graph :=
  PackedArena.fromExpr (ofPublic c.base c.epsilon) rs (eraseAnchors tree.expr)

theorem build_exact (c : Certificate files) (rs : Resources) (tree : Parsed) :
    build c rs tree = (Build.run rs tree).map Graph.pack := by
  rw [build, public_program c.base c.checked, PackedArena.from_expr_canonical,
    Build.run_eq]

abbrev Prepared := Except MatchRelA4Unsupported.FrontendError (Parsed × Graph)

def prepare (c : Certificate files) (rs : Resources) (cfg : NativeConfig) (pattern : String) :
    Option (Prepared × List (Nat × Nat) × List RecursiveCleanup.Event) := do
  let parsed ← PublicMatchExecution.parse c.base.recursive c.base.parserExit
    (PublicMatchExecution.parser c.base) cfg pattern
  match parsed.result.output with
  | .error e => return (.error e, parsed.result.drops, parsed.events)
  | .ok tree =>
    let graph ← build c rs tree
    return (.ok (tree,graph),parsed.result.drops,parsed.events)

def packPrepared (p : MatchPipeline.Prepared × List (Nat × Nat) × List RecursiveCleanup.Event) :
    Prepared × List (Nat × Nat) × List RecursiveCleanup.Event :=
  (p.1.map fun (tree,g) => (tree,Graph.pack g),p.2)

theorem prepare_exact (c : Certificate files) (rs : Resources) (cfg : NativeConfig) (pattern : String) :
    prepare c rs cfg pattern = (PublicMatchExecution.prepare c.base rs cfg pattern).map packPrepared := by
  unfold prepare PublicMatchExecution.prepare
  simp only [Bind.bind, Option.map_bind, Function.comp_apply]
  apply congrArg (Option.bind _)
  funext parsed
  cases parsed.result.output with
  | error => rfl
  | ok tree =>
    let base := c.base.charset.base.decoded.base
    have body := base.prior.base.shared.outer.core.exec.base.compilerDecoded
    have original : ArenaOwnership.fromExpr c.base.arena base.nodes base.prior.base.shared.compiler
        base.prior.base.shared.outer.core.exec.base.compiler Build.witness rs (eraseAnchors tree.expr) =
        Build.run rs tree := by
      rw [ArenaOwnership.from_expr_exact c.base.arenaChecked body,
        ConstructorRoute.from_expr_exact base.bound body, CompileRoute.from_expr_exact
          base.prior.base.shared.compiled body, Compiler.from_expr_exact body, Build.run_eq]
    change (build c rs tree).bind _ = ((ArenaOwnership.fromExpr c.base.arena base.nodes
      base.prior.base.shared.compiler base.prior.base.shared.outer.core.exec.base.compiler
      Build.witness rs (eraseAnchors tree.expr)).bind _).map packPrepared
    rw [original, build_exact]
    cases Build.run rs tree <;> rfl

/-- A published receiver is the same Thompson graph as the decoded parser's
tree, including row order and both endpoints. -/
theorem prepared_graph (c : Certificate files) (rs : Resources) (cfg : NativeConfig)
    (pattern : String) (width : pattern.utf8ByteSize < 2^64)
    {tree : Parsed} {graph : Graph} {drops : List (Nat × Nat)}
    {events : List RecursiveCleanup.Event}
    (returned : prepare c rs cfg pattern = some (.ok (tree,graph),drops,events)) :
    Parse.run cfg pattern = .ok tree ∧ Build.run rs tree = some graph.unpack ∧
      RustNfaArena.NfaWF rs graph.unpack := by
  rw [prepare_exact] at returned
  obtain ⟨⟨old, actualDrops, actualEvents⟩, ran, equal⟩ := Option.map_eq_some_iff.mp returned
  cases old with
  | error diagnostic => cases equal
  | ok pair =>
    obtain ⟨oldTree, oldGraph⟩ := pair
    change (Except.ok (oldTree,Graph.pack oldGraph),actualDrops,actualEvents) =
      (Except.ok (tree,graph),drops,events) at equal
    cases equal
    rw [Graph.unpack_pack]
    exact PublicMatchExecution.prepared_graph c.base rs cfg pattern width ran

/-- The supplied receiver selects the live packed graph. Other receivers
use the existing checked methods. Worker and validation pass the same
published receiver at each call. -/
def boundMethods {mir : String} (c : EdgeRoute.Certificate mir) (packed : Graph) : Methods :=
  let receiver := packed.unpack
  let indexed := PackedTraversal.methods c packed
  let original := EdgeRoute.methods c
  ⟨fun g slots => if g = receiver then indexed.start g slots else original.start g slots,
    fun g slots ids ch => if g = receiver then indexed.advance g slots ids ch
      else original.advance g slots ids ch,
    original.accept⟩

theorem bound_methods_exact {mir : String} (c : EdgeRoute.Certificate mir) (packed : Graph) :
    boundMethods c packed = EdgeRoute.methods c := by
  have agree := PackedTraversal.methods_agree c packed
  have start : (fun g slots => if g = packed.unpack then
      (PackedTraversal.methods c packed).start g slots else (EdgeRoute.methods c).start g slots) =
      (EdgeRoute.methods c).start := by
    funext g slots
    by_cases same : g = packed.unpack
    · subst g
      simpa using agree.start slots
    · simp [same]
  have advance : (fun g slots ids ch => if g = packed.unpack then
      (PackedTraversal.methods c packed).advance g slots ids ch else (EdgeRoute.methods c).advance g slots ids ch) =
      (EdgeRoute.methods c).advance := by
    funext g slots ids ch
    by_cases same : g = packed.unpack
    · subst g
      simpa using agree.advance slots ids ch
    · simp [same]
  unfold boundMethods
  dsimp only
  rw [start,advance]

def analyze (c : Certificate files) (rs : Resources) (time : Public.Time) (cfg : NativeConfig)
    (packed : Graph) (input : String) : Option Analysis := do
  let route := c.base.charset.base.decoded.base.prior
  let methods := boundMethods (CombinedMatch.stepper route.base) packed
  let cert := route.base.shared.outer.core.exec
  let graph := packed.unpack
  let x := Public.invocation rs time.worker cfg graph input
  let actual ← (DecodedMatch.worker cert.program (Seen.calls Public.collisions) methods x).toOption
  let (draft, replacedInput) ← PublicMatchOwnership.draft c.base.diagnostic cfg time.measured graph input
    actual.live.report
  let report := cert.base.report
  let replay : MatchRelA4ValidateDecode.Matches := fun g subject =>
    ((ScalarRoute.executeBytes route.iter.program methods g x.slots subject.toUTF8).result.bind
      Result.observe).map (·.exit.bit)
  let updated ← MatchCleanup.validateWitness c.base.witness report.report replay
    (reportServicesFromTimings report.timings MatchRelG3Diagnostic.debugString time.measured.validationMs)
    (MatchRelA4ValidateRefine.ofRecord draft) graph input
  return ⟨actual, MatchRelA4ValidateRefine.toRecord updated.report, updated.status,
    replacedInput, updated.released⟩

theorem analyze_exact (c : Certificate files) (rs : Resources) (time : Public.Time) (cfg : NativeConfig)
    (packed : Graph) (input : String) :
    analyze c rs time cfg packed input = PublicMatchExecution.analyze c.base rs time cfg packed.unpack input := by
  unfold analyze PublicMatchExecution.analyze
  dsimp only
  rw [bound_methods_exact]
  rfl

def run (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) : Option PublicMatchExecution.Result := do
  let (prepared,drops,events) ← prepare c rs cfg pattern
  match prepared with
  | .error e =>
    let output ← MatchRoute.finish time cfg pattern input (.error e)
    return ⟨output,drops,events,none⟩
  | .ok (tree,packed) =>
    let a ← analyze c rs time cfg packed input
    let output ← MatchCleanup.finish c.base.analyzerExit tree packed.unpack a.report a.validation
    return ⟨output,drops,events,some a⟩

theorem run_exact (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) :
    run c rs time cfg pattern input = PublicMatchExecution.run c.base rs time cfg pattern input := by
  rw [run, prepare_exact]
  unfold PublicMatchExecution.run
  rcases PublicMatchExecution.prepare c.base rs cfg pattern with _ | ⟨prepared,drops,events⟩
  · rfl
  · cases prepared with
    | error => rfl
    | ok pair =>
      rcases pair with ⟨tree,g⟩
      simp [packPrepared, Except.map, Bind.bind, analyze_exact, Graph.unpack_pack]

def execute (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) : Wire :=
  (run c rs time cfg pattern input).map PublicMatchExecution.Result.output

theorem public_eq (c : Certificate files) (domain : Public.Domain rs time cfg pattern input) :
    execute c rs time cfg pattern input = Public.analyze files rs time cfg pattern input := by
  rw [execute, run_exact]
  exact PublicMatchExecution.public_eq c.base domain

end RegexRel.SourceMatch.Trust.PackedPublicMatch
