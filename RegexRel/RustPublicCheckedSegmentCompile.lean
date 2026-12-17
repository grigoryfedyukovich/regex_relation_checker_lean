module

public import RegexRel.RustPublicAstSeparatorOrientation

@[expose] public section

namespace RegexRel.RustPublicCheckedSegmentCompile

open RustAstAdapter (Expr Span)
open RustNfaArena (Nfa Resources interpret)
open RustSearchMachine (eNfa)
open RustPublicAutomata (Sides checkSides)
open RustPortfolioSegments (Segment)
open RustNfaCompile (fromExpr)

theorem compiled_segment_has_language (resources : Resources) (span : Span) (parts : List Expr)
    (graph : Nfa) (built : fromExpr resources (.concat parts span) = some graph) (sides : Sides graph) :
    (eNfa graph sides.forward).accepts = PublicAst.concatLanguages (parts.map Expr.denote) := by
  have requirements := RustNfaCompile.build_requirements
    (resources := resources) (arena := []) (expr := .concat parts span)
    (fuel := (RustNfaCompile.plan resources.wordMax (.concat parts span)).depth) built
  obtain ⟨output,computed,valid,_,_,described⟩ := RustNfaCompile.from_expr_contract resources
    (.concat parts span) requirements.1 requirements.2.2.2
  have same : output = graph := Option.some.inj (computed.symm.trans built)
  subst output
  ext word
  have identity := described word
  rw [Expr.denote] at identity
  exact ((interpret graph valid).accepts_iff_mathlib word).symm.trans identity

/-- The separator scheduler can compile each segment with the actual bounded
NFA builder. A missing or unadmitted graph leaves the fallback available. -/
def compile (resources : Resources) (span : Span) (parts : List Expr) : Option (Segment parts) :=
  (fromExpr resources (.concat parts span)).attach.bind fun graph =>
    (checkSides resources graph.val).map fun sides =>
      ⟨graph.val,sides.forward,sides.reversed,
        compiled_segment_has_language resources span parts graph.val graph.property sides⟩

theorem compile_admits_exactly_checked_graph (resources : Resources) (span : Span) (parts : List Expr) :
    (∃ segment, compile resources span parts = some segment) ↔
      ∃ graph, fromExpr resources (.concat parts span) = some graph ∧
        ∃ sides, checkSides resources graph = some sides := by
  unfold compile
  constructor
  · rintro ⟨segment,compiled⟩
    obtain ⟨graph,_,selected⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨sides,admitted,_⟩ := Option.map_eq_some_iff.mp selected
    exact ⟨graph.val,graph.property,sides,admitted⟩
  · rintro ⟨graph,built,sides,admitted⟩
    let chosen : {value // fromExpr resources (.concat parts span) = some value} := ⟨graph,built⟩
    exact ⟨_,Option.bind_eq_some_iff.mpr
      ⟨chosen,Option.attach_eq_some _ chosen,Option.map_eq_some_iff.mpr ⟨sides,admitted,rfl⟩⟩⟩

open RustOrientation (Budget Direction Orientation)
open RustSearchMachine (ProductQuery)
open RustPublicCoherentBinary (CoherentInput)

def run (resources : Resources) (span : Span) (kind : ProductQuery)
    {left right : Expr} {leftNfa rightNfa : Nfa} (a : CoherentInput left leftNfa) (b : CoherentInput right rightNfa)
    (observations : Direction → Budget → RustPublicAstSeparatorOrientation.Observations)
    (orientation : Orientation) (budget : Budget) (elapsed : Nat) :=
  RustPublicAstSeparatorOrientation.run kind a b (compile resources span) observations orientation budget elapsed

theorem compiled_ast_portfolio_verdict_sound (resources : Resources) (span : Span) (kind : ProductQuery)
    {left right : Expr} {leftNfa rightNfa : Nfa} (a : CoherentInput left leftNfa) (b : CoherentInput right rightNfa)
    (observations : Direction → Budget → RustPublicAstSeparatorOrientation.Observations)
    (orientation : Orientation) (budget : Budget) (elapsed : Nat) :
    let positive := decide (kind = .overlap)
    Policies.Sound (RustPublicRoutes.WitnessProperty
      (RustMinimizedBackend.OriginalTarget kind left.denote right.denote) positive)
      (RustPublicRoutes.witnessVerdict positive (run resources span kind a b observations orientation budget elapsed).outcome) :=
  RustPublicCoherentBinary.receipt_verdict_sound (run resources span kind a b observations orientation budget elapsed) _

end RegexRel.RustPublicCheckedSegmentCompile
