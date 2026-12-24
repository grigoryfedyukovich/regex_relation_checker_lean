module

public import RegexRel.SourceMatch.Trust.GuardProgram
public import RegexRel.SourceMatch.Trust.RepeatCursor10

/-! Guard evidence returned by the public theorems. These are properties
of the decodings of this capture, for all inputs. They do not assume that
a separate guard interpreter was correct. The statement about repetitions
starts at the post-brace block with the parsed lower and upper bounds. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.GuardRefinement10

open RustAstAdapter (Expr Span)
open RustParserStream (Entry peek currentOffset)
open MatchRelG3CliEndpoint (wordMax)
open RegexSourceLanguage (Policy)
open MatchRelG3RawNfa (NativeConfig)

variable {rows : List String}

structure Verified (g : GuardProgram rows) : Prop where
  admitted : GuardAdmission10.admit Fix04.PublicPin.pinBodies = true
  sizeImage : SizeMir10.admitImage rows Fix04.PublicPin.pinBodies = true
  sizeCode : ∃ b, SizeMir10.select Fix04.PublicPin.pinBodies = some b ∧
      SizeMir10.decodeBodies b = some g.size.mir ∧
      PublicPin.Bound b.constructorEntry rows ∧ PublicPin.Bound b.constructor rows ∧
      PublicPin.Bound b.entry rows ∧ PublicPin.Bound b.count rows ∧
      PublicPin.Bound b.joints rows ∧ PublicPin.Bound b.terminal rows ∧ PublicPin.Bound b.sum rows
  depth : SizeCheck.astConstant rows = some Size.maxAstDepth
  size : ∀ (e : Expr) (cap : Nat), g.size.run e cap = Size.required e cap
  arithmetic : ∀ (cap body copies joints : Nat),
    SizeRun10.executeRepeat g.size.mir.flow cap body copies joints =
      Size.finish (min cap wordMax) (body * copies + joints + 2)
  constructor : ∀ {α : Type} (e : Expr) (cap : Nat) (build : Expr → α) (stateLength : α → Nat),
    g.size.construct e cap build stateLength =
      match Size.required e cap with
      | .error reason => some (.error reason)
      | .ok expected => if stateLength (build e) = expected then some (.ok (build e)) else none
  scanCode : ∃ b, NestMir10.pinned 79298 = some b ∧ PublicPin.Bound b rows ∧
    b.signature = NestingScan.scanSignature ∧ b.blocks.mapM NestCode10.decode = some g.scan.code.scan
  entryCode : ∃ b, NestMir10.pinned 79011 = some b ∧ PublicPin.Bound b rows ∧
    b.signature = NestingScan.entrySignature ∧ b.blocks.mapM NestEntry10.decode = some g.scan.code.entry
  promotion : ∃ b, NestMir10.pinned 79556 = some b ∧ PublicPin.Bound b rows ∧
    b.signature = NestingScan.promotionSignature ∧
    b.blocks.mapM NestCode10.decodePromotion = some [g.scan.code.promoted]
  scan : ∀ text, g.scan.runData text = some (Nesting.scan text)
  parser : ∀ cfg text, g.scan.parseData cfg text = some (Guarded.parse cfg text)
  budget : ∀ (cfg : NativeConfig) (ms : Nat),
    g.build.budget.body.codeAt rows = g.build.budget.body.program ∧
    BudgetMir10.readGraph g.build.budget.body = some g.build.budget.graph ∧
    BudgetMir10.exec g.build.budget.graph cfg ms = some (Guarded.remaining cfg ms)
  repetition : ∃ b, PublicPin.Bound b rows ∧ RepeatGuard10.readGraph b = some g.build.bounds.graph ∧
    ∀ (p : Policy) (span : Span) (j lo : Nat) (hi : Option Nat),
      g.build.bounds.graph.enforce p span j lo hi = some (MatchRelB2MirCount.enforced p span j lo hi)

  nativeBounds : ∀ (p : Policy) (input : String) (i j lo : Nat) (hi : Option Nat) (e : Entry),
    input.utf8ByteSize ≤ wordMax → peek input j = some e → e.character = '}' →
    RepeatCursor10.execute g.build.bounds.graph p (currentOffset input i) e.offset lo hi =
      some ((ParserSites.close p input i j lo hi).map (RepeatCursor10.toByte input))

/-- The post-brace return agrees with the parser site used by the
journal, including the span and diagnostic on the refusing branches. -/
theorem Verified.parser_bounds {g : GuardProgram rows} (v : Verified g)
    (p : Policy) (span : Span) (j lo : Nat) (hi : Option Nat) :
    g.build.bounds.graph.enforce p span j lo hi = some (ParserSites.bounds p span j lo hi) := by
  obtain ⟨_, _, _, run⟩ := v.repetition
  rw [run, MatchRelB2MirCount.enforced_exact]

theorem verified (g : GuardProgram rows) : Verified g :=
  ⟨g.build.semantic, g.size.admitted, g.size.mir_bound, g.size.bound, g.size.run_eq, g.size.repeat_run_eq,
    g.size.construct_eq, g.scan.scan_selected, g.scan.entry_selected, g.scan.promotion_selected,
    g.scan.runData_eq, g.scan.parseData_eq, g.build.budget.instruction_execution,
    g.build.bounds.correspondence, RepeatCursor10.execute_eq_close g.build.bounds⟩

theorem impossible (g : GuardProgram rows)
    (bad : GuardAdmission10.admit Fix04.PublicPin.pinBodies = false) : False :=
  Bool.noConfusion (g.build.semantic.symm.trans bad)

end RegexRel.SourceMatch.Trust.GuardRefinement10
