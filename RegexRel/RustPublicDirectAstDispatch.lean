module

public import RegexRel.RustPublicCheckedSegmentCompile
public import RegexRel.RustPublicAdmission

@[expose] public section

namespace RegexRel.RustPublicDirectAstDispatch

open RustAstAdapter (Expr Span)
open RustNfaArena (Nfa Resources interpret)
open RustNfaCompile (fromExpr)
open RustPublicCoherentBinary (CoherentInput Backend Receipt)
open RustPublicAutomata (Sides checkSides language)
open RustOrientation (Budget Orientation)
open RustSearchMachine (ProductQuery)
open RustMinimizedBackend (OriginalTarget)

theorem built_graph_coherent (resources : Resources) (source : Expr)
    (graph : Nfa) (built : fromExpr resources source = some graph) (sides : Sides graph) :
    language sides = source.denote := by
  have requirements := RustNfaCompile.build_requirements
    (resources := resources) (arena := []) (expr := source)
    (fuel := (RustNfaCompile.plan resources.wordMax source).depth) built
  obtain ⟨output,computed,valid,_,_,described⟩ :=
    RustNfaCompile.from_expr_contract resources source requirements.1 requirements.2.2.2
  have same : output = graph := Option.some.inj (computed.symm.trans built)
  subst output
  ext word
  exact ((interpret graph valid).accepts_iff_mathlib word).symm.trans (described word)

def prepare (resources : Resources) (source : Expr) : Option ((graph : Nfa) × CoherentInput source graph) :=
  (fromExpr resources source).attach.bind fun graph =>
    (checkSides resources graph.val).map fun sides =>
      ⟨graph.val,⟨sides,built_graph_coherent resources source graph.val graph.property sides⟩⟩

theorem prepare_exact (resources : Resources) (source : Expr) :
    (∃ input, prepare resources source = some input) ↔
      ∃ graph, fromExpr resources source = some graph ∧ ∃ sides, checkSides resources graph = some sides := by
  unfold prepare
  constructor
  · rintro ⟨input,prepared⟩
    obtain ⟨graph,_,checked⟩ := Option.bind_eq_some_iff.mp prepared
    obtain ⟨sides,admitted,_⟩ := Option.map_eq_some_iff.mp checked
    exact ⟨graph.val,graph.property,sides,admitted⟩
  · rintro ⟨graph,built,sides,admitted⟩
    let chosen : {value // fromExpr resources source = some value} := ⟨graph,built⟩
    exact ⟨_,Option.bind_eq_some_iff.mpr
      ⟨chosen,Option.attach_eq_some _ chosen,Option.map_eq_some_iff.mpr ⟨sides,admitted,rfl⟩⟩⟩

def run (resources : Resources) (backend : Backend) (kind : ProductQuery) (left right : Expr)
    (orientation : Orientation) (budget : Budget) (elapsed : Nat) :
    Option (Receipt (OriginalTarget kind left.denote right.denote)) := do
  let ⟨_,a⟩ ← prepare resources left
  let ⟨_,b⟩ ← prepare resources right
  return RustPublicCoherentBinary.run backend kind a b orientation budget elapsed

theorem run_exact (resources : Resources) (backend : Backend) (kind : ProductQuery) (left right : Expr)
    (orientation : Orientation) (budget : Budget) (elapsed : Nat) :
    (∃ receipt, run resources backend kind left right orientation budget elapsed = some receipt) ↔
      (∃ graph, fromExpr resources left = some graph ∧ ∃ sides, checkSides resources graph = some sides) ∧
      (∃ graph, fromExpr resources right = some graph ∧ ∃ sides, checkSides resources graph = some sides) := by
  rw [← prepare_exact resources left, ← prepare_exact resources right]
  cases a : prepare resources left <;> cases b : prepare resources right <;> simp [run,a,b]

theorem matching_definitive_direct_asts (resources₁ resources₂ : Resources) (backend₁ backend₂ : Backend)
    (kind : ProductQuery) (left right : Expr) (orientation₁ orientation₂ : Orientation)
    (budget₁ budget₂ : Budget) (elapsed₁ elapsed₂ : Nat)
    {first second : Receipt (OriginalTarget kind left.denote right.denote)}
    (_firstCall : run resources₁ backend₁ kind left right orientation₁ budget₁ elapsed₁ = some first)
    (_secondCall : run resources₂ backend₂ kind left right orientation₂ budget₂ elapsed₂ = some second) :
    let positive := decide (kind = .overlap)
    let a := RustPublicRoutes.witnessVerdict positive first.outcome
    let b := RustPublicRoutes.witnessVerdict positive second.outcome
    a ≠ .unknown → b ≠ .unknown → a = b :=
  Policies.definitive_agreement
    (RustPublicCoherentBinary.receipt_verdict_sound first _)
    (RustPublicCoherentBinary.receipt_verdict_sound second _)

end RegexRel.RustPublicDirectAstDispatch
