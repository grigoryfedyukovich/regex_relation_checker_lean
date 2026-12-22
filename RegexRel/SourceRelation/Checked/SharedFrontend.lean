module

public import RegexRel.SourceMatch.Trust.ForwardMatch
public import RegexRel.SourceMatch.Trust.RepeatParser
public import RegexRel.SourceMatch.Trust.CompilerPrefix
public import RegexRel.SourceRelation.Checked.TextPreparation

/-! Match and relation commands share a library image and the same graph. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.SharedFrontend

open SourceMatch SourceMatch.Trust
open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Resources Nfa)
open RustNfaBackend (Compiled)
open RustParserRecursive (Parsed)

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

structure Image {pin : Canonical.Capture} (pg : CommandTrace.Program pin) where
  forward : ForwardMatch.Certificate pin.files.builtin.publicFiles
  frontend : TextPreparation.Image pg
  grammar : RepeatParser.Image pin.mir

variable {pin : Canonical.Capture} {pg : CommandTrace.Program pin}

def load (pg : CommandTrace.Program pin) : Option (Image pg) := do
  return ⟨← ForwardMatch.certify pin.files.builtin.publicFiles,
    ← TextPreparation.load pg,← RepeatParser.certify pin.mir⟩

theorem common_image (p : Image pg) :
    PublicMatchExecution.ImageText p.forward.base.charset = pin.mir := by
  have same := (ForwardMatch.route p.forward).base.shared.outer.core.exec.base.report.captured
  rw [pin.same,String.fromUTF8?,dite_eq_left (show pin.mir.toUTF8.IsValidUTF8 from pin.mir.isValidUTF8)] at same
  exact (Option.some.inj same).symm

abbrev owned (p : Image pg) (cfg : NativeConfig) (text : String) :=
  let c := p.forward.base
  HintOwnership.parse p.forward.hint c.recursive c.parserExit (PublicMatchExecution.parser c) cfg text

theorem grammar (p : Image pg) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) (side : Side) :
    (owned p cfg text).map (ParserCleanup.Result.output ∘ RecursiveCleanup.ParsedRun.result) =
      RepeatParser.parse p.grammar cfg text ∧
    TextPreparation.parseAt p.frontend cfg side text = RepeatParser.parse p.grammar cfg text ∧
    RepeatParser.parse p.grammar cfg text = some (Parse.run cfg text) := by
  rw [RepeatParser.parse_exact p.grammar cfg text width,TextPreparation.parse_at_exact p.frontend cfg side text width]
  refine ⟨?_,rfl,rfl⟩
  unfold owned
  erw [HintOwnership.parse_exact,PublicMatchExecution.parse_exact p.forward.base.recursiveChecked
    p.forward.base.parserChecked,CharsetMatch.parse_exact _ cfg text width]

theorem compiled (p : Image pg) (rs : Resources) (tree : Parsed) {graph : Compiled}
    (returned : TextPreparation.operand p.frontend rs tree.expr = some graph) :
    Build.run rs tree = some graph.nfa := by
  rw [TextPreparation.operand_exact,RegexAbsenceCertificate.compileOperand] at returned
  split at returned
  · obtain ⟨nfa,made,finish⟩ := Option.bind_eq_some_iff.mp returned
    split at finish
    · cases finish
      rw [Build.run,Build.fromExpr_eq]
      exact made
    · contradiction
  · contradiction

/-- Match reaches publication with the exact relation graph, including
the same state IDs and transition arrays. -/
theorem match_graph (p : Image pg) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) (side : Side) {tree : Parsed} {rs : Resources} {graph : Compiled}
    (parsed : TextPreparation.parseAt p.frontend cfg side text = some (.ok tree))
    (built : TextPreparation.operand p.frontend rs tree.expr = some graph) :
    ∃ drops events, HintOwnership.prepare p.forward.base p.forward.hint rs cfg text =
      some (.ok (tree,graph.nfa),drops,events) ∧ RustNfaArena.NfaWF rs graph.nfa := by
  obtain ⟨parseOwned,same,_⟩ := grammar p cfg text width side
  obtain ⟨result,read,output⟩ := Option.map_eq_some_iff.mp (parseOwned.trans (same.symm.trans parsed))
  change result.result.output = .ok tree at output
  have call := compiled p rs tree built
  rw [Build.run_eq] at call
  let c := p.forward.base
  let base := c.charset.base.decoded.base
  have body := base.prior.base.shared.outer.core.exec.base.compilerDecoded
  have transfer := base.prior.base.shared.compiled
  have prepared : HintOwnership.prepare p.forward.base p.forward.hint rs cfg text =
      some (.ok (tree,graph.nfa),result.result.drops,result.events) := by
    unfold owned at read
    unfold HintOwnership.prepare
    erw [read]
    simp only [Bind.bind,Option.bind_some,output]
    erw [ArenaOwnership.from_expr_exact c.arenaChecked body,
      ConstructorRoute.from_expr_exact base.bound body,CompileRoute.from_expr_exact transfer body,
      Compiler.from_expr_exact body,call]
    rfl
  have proof := prepared
  rw [HintOwnership.prepare_exact] at proof
  exact ⟨_,_,prepared,(PublicMatchExecution.prepared_graph c rs cfg text width proof).2.2⟩

theorem subject (p : Image pg) (cfg : NativeConfig) (text subject : String) (time : Public.Time)
    (width : text.utf8ByteSize < 2^64) (side : Side) {tree : Parsed} {rs : Resources} {graph : Compiled}
    (parsed : TextPreparation.parseAt p.frontend cfg side text = some (.ok tree))
    (built : TextPreparation.operand p.frontend rs tree.expr = some graph) :
    ∃ drops events, ForwardMatch.run p.forward rs time cfg text subject = (do
      let a ← ForwardMatch.analyze p.forward rs time cfg graph.nfa subject
      let output ← MatchCleanup.finish p.forward.base.analyzerExit tree graph.nfa a.report a.validation
      return ⟨output,drops,events,some a⟩) := by
  obtain ⟨drops,events,ready,_⟩ := match_graph p cfg text width side parsed built
  refine ⟨drops,events,?_⟩
  rw [ForwardMatch.run,ready]
  rfl

theorem prefix_graph (p : Image pg) {tree : Parsed} {policy : CompilerRefusal.Policy}
    {fragment : MatchRelC2Compile.Trace.Fragment (ArenaPlan.reserve tree)} {graph : Compiled}
    (built : TextPreparation.operand p.frontend (ArenaPlan.reserve tree) tree.expr = some graph)
    (success : CompilerPrefix.run tree policy = .ok fragment) : fragment.graph = graph.nfa := by
  have program := (ForwardMatch.route p.forward).base.shared.outer.core.exec.base.compilerDecoded
  have exactGraph := CompilerPrefix.graph_exact program success
  rw [Compiler.from_expr_exact program] at exactGraph
  have same := compiled p _ tree built
  rw [Build.run,Build.fromExpr_eq] at same
  exact Option.some.inj (exactGraph.symm.trans same)

end RegexRel.SourceRelation.Checked.SharedFrontend
