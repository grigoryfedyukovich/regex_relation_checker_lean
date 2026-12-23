module

public import RegexRel.SourceMatch.Trust.LeafAnalyzeValidation
public import RegexRel.SourceMatch.Trust.LeafResidualInline

/-! Check the same-source inline view of the two analyzer conversions.
The syntax return uses the derived From constructor inside blanket Into.
The validator Try and FromResidual copy the entire AnalyzeError, publish
it in the return register, then follow the three ordinary cleanup drops. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.LeafAnalyzeInline

open LeafAnalyzeReturns (NativeError)
open LeafResidualInline (readBody inlinedScopeCount)
open MatchRelA4Unsupported (FrontendError)
open PublicPin (Block pin14920 pin5910)

structure Site where
  pc : Nat
  statements : List String
  terminator : String

def Site.check (site : Site) (blocks : List Block) : Bool :=
  ((blocks[site.pc]?).map fun block =>
    block.statements == site.statements && block.terminator == site.terminator).getD false

def sites : List Site :=
  [⟨4, [r###"_11 = &((_7 as Err).0: parser::FrontendError);"###, r###"_13 = &((*_11).0: parser::FrontendErrorKind);"###, r###"_14 = const analysis::analyze_match_with_backend::promoted[0];"###, r###"_64 = discriminant((*_13));"###, r###"_65 = discriminant((*_14));"###, r###"_12 = Eq(move _64, move _65);"###],
      r###"switchInt(move _12) -> [0: bb7, otherwise: bb6];"###⟩,
   ⟨6, [r###"_10 = move ((_7 as Err).0: parser::FrontendError);"###, r###"_16 = Query::Match;"###, r###"_17 = const "regex";"###, r###"_19 = &_5;"###],
      r###"_18 = Instant::elapsed(move _19) -> [return: bb8, unwind unreachable];"###⟩,
   ⟨7, [r###"_20 = move ((_7 as Err).0: parser::FrontendError);"###],
      r###"_21 = <AnalyzeError as From<FrontendError>>::from(copy _20) -> [return: bb31, unwind unreachable];"###⟩,
   ⟨8, [],
      r###"_15 = unsupported_report(move _16, move _17, copy _10, copy _3, move _18, copy _4) -> [return: bb9, unwind unreachable];"###⟩,
   ⟨9, [r###"_0 = Result::<report::Report, AnalyzeError>::Ok(move _15);"###],
      r###"goto -> bb30;"###⟩,
   ⟨23, [r###"_59 = &mut _55;"###, r###"_60 = &_37;"###],
      r###"_58 = validate_match_witness(copy _59, copy _60, copy _2) -> [return: bb24, unwind unreachable];"###⟩,
   ⟨24, [r###"_66 = discriminant(_58);"###],
      r###"switchInt(move _66) -> [0: bb34, 1: bb33, otherwise: bb3];"###⟩,
   ⟨25, [r###"_63 = move _55;"###, r###"_0 = Result::<report::Report, AnalyzeError>::Ok(move _63);"###],
      r###"drop(_37) -> [return: bb27, unwind unreachable];"###⟩,
   ⟨26, [r###"_62 = move ((_57 as Break).0: std::result::Result<!, analysis::AnalyzeError>);"###, r###"_69 = discriminant(_62);"###, r###"_71 = Eq(copy _69, const 1_isize);"###, r###"assume(move _71);"###, r###"_70 = copy ((_62 as Err).0: analysis::AnalyzeError);"###, r###"_0 = Result::<report::Report, AnalyzeError>::Err(copy _70);"###],
      r###"drop(_55) -> [return: bb28, unwind unreachable];"###⟩,
   ⟨27, [],
      r###"drop(_6) -> [return: bb30, unwind unreachable];"###⟩,
   ⟨28, [],
      r###"drop(_37) -> [return: bb29, unwind unreachable];"###⟩,
   ⟨29, [],
      r###"drop(_6) -> [return: bb30, unwind unreachable];"###⟩,
   ⟨30, [],
      r###"return;"###⟩,
   ⟨31, [r###"_0 = Result::<report::Report, AnalyzeError>::Err(move _21);"###],
      r###"goto -> bb30;"###⟩,
   ⟨32, [r###"_61 = discriminant(_57);"###],
      r###"switchInt(move _61) -> [0: bb25, 1: bb26, otherwise: bb3];"###⟩,
   ⟨33, [r###"_67 = move ((_58 as Err).0: analysis::AnalyzeError);"###, r###"_68 = Result::<!, AnalyzeError>::Err(copy _67);"###, r###"_57 = ControlFlow::<Result<!, AnalyzeError>>::Break(move _68);"###],
      r###"goto -> bb32;"###⟩,
   ⟨34, [r###"_57 = ControlFlow::<Result<!, AnalyzeError>>::Continue(const ());"###],
      r###"goto -> bb32;"###⟩]

def scopes : List String :=
  [" <FrontendError as Into<AnalyzeError>>::into",
   " <Result<(), AnalyzeError> as Try>::branch",
   " as FromResidual<Result<!, AnalyzeError>>>::from_residual", " <AnalyzeError as From<AnalyzeError>>::from"]

def check (preamble : List String) (blocks : List Block) : Bool :=
  scopes.all (fun title => inlinedScopeCount preamble title == 1) &&
  sites.all (·.check blocks)

/-- The supplemental compiler inlines Into but keeps the first-party
From call. Check the one-block constructor reached by the exact call site. -/
def checkFrom (rows : List String) : Bool :=
  ((readBody rows pin5910).map fun (_, blocks) => LeafAnalyzeReturns.checkInput blocks).getD false

def accepts (mir : String) : Bool :=
  let rows := Artifact.rows mir
  ((readBody rows pin14920).map (fun (pre,blocks) => check pre blocks)).getD false &&
    checkFrom rows

structure Certificate (ordinary inlineMir : String) where
  earlyCode : LeafAnalyzeReturns.Code
  report : List MatchRelA4BaseReport.Block
  cleanupCode : LeafAnalyzeValidation.Code
  early : LeafAnalyzeReturns.decode ordinary = some (earlyCode,report)
  residual : LeafAnalyzeValidation.decode ordinary = some cleanupCode
  inlined : accepts inlineMir = true

def certify (ordinary inlineMir : String) : Option (Certificate ordinary inlineMir) :=
  match early : LeafAnalyzeReturns.decode ordinary with
  | none => none
  | some (code,report) =>
    match residual : LeafAnalyzeValidation.decode ordinary with
    | none => none
    | some cleanup =>
      if ok : accepts inlineMir then some ⟨code,report,cleanup,early,residual,ok⟩
      else none

theorem Certificate.block {ordinary inlineMir : String} (c : Certificate ordinary inlineMir)
    (site : Site) (mem : site ∈ sites) :
    ∃ preamble blocks block, readBody (Artifact.rows inlineMir) pin14920 = some (preamble,blocks) ∧
      blocks[site.pc]? = some block ∧
      block.statements = site.statements ∧ block.terminator = site.terminator := by
  have ok := c.inlined
  have ok : ((readBody (Artifact.rows inlineMir) pin14920).map
      (fun (pre, blocks) => check pre blocks)).getD false = true := by
    simp only [accepts, Bool.and_eq_true] at ok
    exact ok.1
  cases observed : readBody (Artifact.rows inlineMir) pin14920 with
  | none => simp [observed] at ok
  | some pair =>
    rcases pair with ⟨pre,blocks⟩
    simp only [observed, Option.map_some, Option.getD_some, check, Bool.and_eq_true] at ok
    have siteOk := List.all_eq_true.mp ok.2 site mem
    unfold Site.check at siteOk
    cases entered : blocks[site.pc]? with
    | none => simp [entered] at siteOk
    | some block =>
      simp only [entered, Option.map_some, Option.getD_some, Bool.and_eq_true, beq_iff_eq] at siteOk
      exact ⟨pre,blocks,block,rfl,entered,siteOk⟩

theorem input_exact (error : FrontendError) :
    (NativeError.input error).project = MatchRelG3Lift.convert error := rfl

theorem residual_exact (error : NativeError) :
    LeafAnalyzeValidation.fromResidual (.error error) = .error error := rfl

end RegexRel.SourceMatch.Trust.LeafAnalyzeInline
