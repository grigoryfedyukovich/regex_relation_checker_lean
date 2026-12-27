module

public import RegexRel.SourceMatch.Trust.MirNormalizeLookup14
public import RegexRel.SourceMatch.Trust.CharsetInputs13
public import RegexRel.SourceMatch.Trust.EnumCallers13
public import RegexRel.SourceMatch.Trust.WitnessDispatch13

/-! Typed execution commutes with the existing checked semantic images
used by the command certificate. The same capture row index is required;
this is a refinement of the local operations, not the global native
runtime simulation. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirSemanticBridge14

open MirNormalization14 (WordInterval Vector project)
open MirBorrow14 (Cell Ref)
open MirEnum14 (Oriented)
open MatchRelA4Unsupported (FrontendError)
open MatchReportValidation (Fields)

theorem lookup_transfer (im : CharsetInputs13.Image rows) (v : Vector) (r : Ref)
    (xs : List WordInterval) (label : RustAstAdapter.CheckedSet) (ch : Scalar)
    (live : MirBorrow14.read v r = some xs) (width : xs.length < 2^64)
    (related : label.val = xs.map project) :
    MirLookup14.body v r ch = PackedLabel.contains im.code.val.lookup label ch := by
  rw [im.lookup_exact,related,MirLookup14.body_exact v r ch xs live width]

theorem normalize_transfer (im : CharsetInputs13.Image rows) (input : Vector) (xs : List WordInterval)
    (free : input.loans = []) (contents : input.contents = some xs) (width : xs.length < 2^64) :
    (MirNormalizationEntry14.body input).map (fun rec => rec.loop.value.map project) =
      ClassMatch.Normalization.run im.code.val.norm (xs.map project) := by
  obtain ⟨rec,ran,_,_,output⟩ := MirNormalizationEntry14.body_exact input xs free contents width
  rw [ran,im.normalize_exact]
  exact congrArg some output

theorem range_transfer (im : CharsetInputs13.Image rows) (layout : MirBox14.Layout)
    (owner : Nat) (address : MirBox14.Usize) (lo hi : Scalar)
    (admitted : MirBox14.admissible layout (MirBox14.pointer (MirBox14.fresh owner address)) = true) :
    (MirCharsetConstruct14.fromInterval layout owner address lo hi).map
      (fun r => r.normalizer.loop.value.map project) = CharsetInputs13.fromInterval im.code.val lo hi := by
  rw [MirCharsetConstruct14.range_projection layout owner address lo hi admitted,im.from_interval_exact]

variable {rows : List String} {parser : ParserBranch12.Image rows}

theorem orientation_transfer (im : EnumCallers13.Image rows) (enums : EnumBridge12.Image parser)
    (root : Cell Oriented) (r : Ref) (a : Oriented)
    (live : MirBorrow14.read root r = some a) :
    MirEnum14.orient root r = EnumCallers13.orientationRun im enums a.orientation := by
  rw [MirEnum14.orient_exact root r a live,EnumCallers13.orientation_exact]

theorem error_transfer (im : EnumCallers13.Image rows) (enums : EnumBridge12.Image parser)
    (root : Cell FrontendError) (r : Ref) (a : FrontendError)
    (live : MirBorrow14.read root r = some a) :
    MirEnum14.error root r = EnumCallers13.errorRun im enums a.kind := by
  rw [MirEnum14.error_exact root r a live,EnumCallers13.error_exact]

theorem report_transfer (im : EnumCallers13.Image rows) (enums : EnumBridge12.Image parser)
    (root : Cell Fields) (r : Ref) (a : Fields)
    (live : MirBorrow14.read root r = some a) :
    MirEnum14.report root r = EnumCallers13.reportRun im enums a.verdict := by
  rw [MirEnum14.report_exact root r a live,EnumCallers13.report_exact]

theorem alphabet_transfer (im : EnumCallers13.Image rows) (enums : EnumBridge12.Image parser)
    (root : Cell RegexConfig.Config) (r : Ref) (a : RegexConfig.Config)
    (live : MirBorrow14.read root r = some a) :
    MirEnum14.alphabet root r = EnumCallers13.alphabetRun im enums a.alphabet := by
  rw [MirEnum14.alphabet_exact root r a live,EnumCallers13.alphabet_exact]

theorem witness_transfer (im : WitnessDispatch13.Image rows) (enums : EnumBridge12.Image parser)
    (root : Cell Fields) (r : Ref) (a : Fields) (observed : Option Bool)
    (live : MirBorrow14.read root r = some a) :
    (MirEnum14.witness root r observed).map Prod.fst =
      (enums.verdict.tags.lookup (EnumBridge12.verdictName a.verdict)).bind
        (fun tag => WitnessDispatch13.run im.edges.val tag observed) := by
  rw [im.exact enums a.verdict observed]
  exact MirEnum14.witness_exact root r a observed live

end RegexRel.SourceMatch.Trust.MirSemanticBridge14
