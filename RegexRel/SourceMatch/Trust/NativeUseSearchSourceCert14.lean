module

public import RegexRel.SourceMatch.Trust.NativeUseSearchEntryCert14
public import RegexRel.RustNfaBackend

/-! Relate the checked native decisions to the denotations of the
    source ASTs whose compiled automata occupy the arena. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchSourceCert14

open NativeParserStore14 (Arena)
open NativeUseSearchDrive14 (Context)
open RustAstAdapter (Expr)
open RustNfaArena (Resources)
open RustNfaBackend (Compiled compile)
open RustNfaCompile (BuildEnvelope SourceAdmissible)
open RustSearchMachine (ProductQuery eNfa)
open SourceRelation.Checked.CapturedKeys14 (Image)

def ProductHolds (kind : ProductQuery) (left right : Set (List Scalar)) : Prop :=
  match kind with
  | .overlap => (left ∩ right).Nonempty
  | .inclusion => left ⊆ right
  | .equivalence => left = right

theorem compiled_language {resources : Resources} {source : Expr} {result : Compiled}
    (admitted : SourceAdmissible resources.wordMax source) (space : BuildEnvelope resources [] source)
    (ran : compile resources source = some result) :
    (eNfa result.nfa result.side).accepts = source.denote := by
  obtain ⟨other,compiled,equivalent⟩ := RustNfaBackend.compile_admitted resources source admitted space
  cases Option.some.inj (compiled.symm.trans ran)
  exact Set.ext equivalent

theorem single {raw manifest keyRows rows} (im : NativeUseSearchNext14.Image raw manifest) (keys : Image keyRows)
    {resources : Resources} {source : Expr} {g : Compiled} {ctx : Context (.single g.nfa) rows}
    {arena : Arena} {layout : NativeUseSearchInit14.Layout} {view : NativeUseEpsilon14.View}
    {cap timeout wordMax : Nat}
    (compiled : compile resources source = some g)
    (admitted : SourceAdmissible resources.wordMax source) (space : BuildEnvelope resources [] source)
    (profile : ctx.scan.profile = g.side)
    (advance : ctx.scan.advance = im.step.advance.plan) (program : ctx.scan.program = keys.program)
    (valid : arena.Valid) (graph : NativeUseStep14.GraphAt arena.u arena.kept ctx.scan.views g.nfa)
    (start : NativeUseSearchStart14.SideAt arena.u view g.nfa)
    (ok : NativeUseSearchEntryCert14.check ctx arena layout view cap timeout wordMax = true) :
    ∃ bit, NativeUseSearchDecision14.decideRelation ctx arena layout view cap = some bit ∧
      (bit = true ↔ @Eq (Set (List Scalar)) source.denote ∅) := by
  obtain ⟨bit,ran,correct⟩ := NativeUseSearchEntryCert14.decide_correct im keys advance program valid graph start ok
  have semantic := compiled_language admitted space compiled
  change bit = true ↔ @Eq (Set (List Scalar)) (eNfa g.nfa ctx.scan.profile).accepts ∅ at correct
  rw [profile,semantic] at correct
  exact ⟨bit,ran,correct⟩

theorem product {raw manifest keyRows rows} (im : NativeUseSearchNext14.Image raw manifest) (keys : Image keyRows)
    {kind : ProductQuery} {leftResources rightResources : Resources} {leftSource rightSource : Expr}
    {left right : Compiled} {ctx : Context (.product kind left.nfa right.nfa) rows}
    {arena : Arena} {layout : NativeUseSearchInit14.Layout} {v w : NativeUseEpsilon14.View}
    {cap timeout wordMax : Nat}
    (compiledLeft : compile leftResources leftSource = some left)
    (compiledRight : compile rightResources rightSource = some right)
    (admittedLeft : SourceAdmissible leftResources.wordMax leftSource)
    (admittedRight : SourceAdmissible rightResources.wordMax rightSource)
    (spaceLeft : BuildEnvelope leftResources [] leftSource)
    (spaceRight : BuildEnvelope rightResources [] rightSource)
    (profile : ctx.scan.profile = (left.side,right.side))
    (advance : ctx.scan.advance = im.step.advance.plan) (program : ctx.scan.program = keys.program)
    (valid : arena.Valid)
    (graphs : NativeUseStep14.GraphAt arena.u arena.kept ctx.scan.views.1 left.nfa ∧
      NativeUseStep14.GraphAt arena.u arena.kept ctx.scan.views.2 right.nfa)
    (start : NativeUseSearchStart14.SideAt arena.u v left.nfa ∧ NativeUseSearchStart14.SideAt arena.u w right.nfa)
    (ok : NativeUseSearchEntryCert14.check ctx arena layout (v,w) cap timeout wordMax = true) :
    ∃ bit, NativeUseSearchDecision14.decideRelation ctx arena layout (v,w) cap = some bit ∧
      (bit = true ↔ ProductHolds kind leftSource.denote rightSource.denote) := by
  obtain ⟨bit,ran,correct⟩ := NativeUseSearchEntryCert14.decide_correct im keys (ctx := ctx) (views := (v,w)) advance program valid graphs start ok
  have leftLang := compiled_language admittedLeft spaceLeft compiledLeft
  have rightLang := compiled_language admittedRight spaceRight compiledRight
  rw [profile] at correct
  refine ⟨bit,ran,?_⟩
  cases kind with
  | overlap =>
    change bit = true ↔ ∃ word, word ∈ (eNfa left.nfa left.side).accepts ∧
      word ∈ (eNfa right.nfa right.side).accepts at correct
    rwa [leftLang,rightLang] at correct
  | inclusion =>
    change bit = true ↔ ∀ word : List Scalar, word ∈ (eNfa left.nfa left.side).accepts →
      word ∈ (eNfa right.nfa right.side).accepts at correct
    rwa [leftLang,rightLang] at correct
  | equivalence =>
    change bit = true ↔ (eNfa left.nfa left.side).accepts = (eNfa right.nfa right.side).accepts at correct
    rwa [leftLang,rightLang] at correct

end RegexRel.SourceMatch.Trust.NativeUseSearchSourceCert14
