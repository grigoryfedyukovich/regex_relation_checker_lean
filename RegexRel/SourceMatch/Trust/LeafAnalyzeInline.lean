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
open PublicPin (Block pin14920)

structure Site where
  pc : Nat
  statements : List String
  terminator : String

def Site.check (site : Site) (blocks : List Block) : Bool :=
  ((blocks[site.pc]?).map fun block =>
    block.statements == site.statements && block.terminator == site.terminator).getD false

def sites : List Site :=
  [⟨4, ["_11 = &((_7 as Err).0: parser::FrontendError);", "_13 = &((*_11).0: parser::FrontendErrorKind);",
      "_14 = const analysis::analyze_match_with_backend::promoted[0];",
      "_41 = discriminant((*_13));", "_42 = discriminant((*_14));", "_12 = Eq(move _41, move _42);"],
      "switchInt(move _12) -> [0: bb7, otherwise: bb6];"⟩,
   ⟨6, ["_10 = move ((_7 as Err).0: parser::FrontendError);", "_16 = Query::Match;",
      "_17 = const \"regex\";", "_19 = &_5;"],
      "_18 = Instant::elapsed(move _19) -> [return: bb8, unwind unreachable];"⟩,
   ⟨7, ["_20 = move ((_7 as Err).0: parser::FrontendError);", "_21 = AnalyzeError::Input(copy _20);",
      "_0 = Result::<report::Report, AnalyzeError>::Err(move _21);"], "goto -> bb22;"⟩,
   ⟨8, [], "_15 = unsupported_report(move _16, move _17, copy _10, copy _3, move _18, copy _4) -> [return: bb9, unwind unreachable];"⟩,
   ⟨9, ["_0 = Result::<report::Report, AnalyzeError>::Ok(move _15);"], "goto -> bb22;"⟩,
   ⟨16, ["_43 = discriminant(_35);"], "switchInt(move _43) -> [0: bb25, 1: bb24, otherwise: bb3];"⟩,
   ⟨17, ["_40 = move _32;", "_0 = Result::<report::Report, AnalyzeError>::Ok(move _40);"],
      "drop(_25) -> [return: bb19, unwind unreachable];"⟩,
   ⟨18, ["_39 = move ((_34 as Break).0: std::result::Result<!, analysis::AnalyzeError>);",
      "_46 = discriminant(_39);", "_48 = Eq(copy _46, const 1_isize);", "assume(move _48);",
      "_47 = copy ((_39 as Err).0: analysis::AnalyzeError);",
      "_0 = Result::<report::Report, AnalyzeError>::Err(copy _47);"],
      "drop(_32) -> [return: bb20, unwind unreachable];"⟩,
   ⟨19, [], "drop(_6) -> [return: bb22, unwind unreachable];"⟩,
   ⟨20, [], "drop(_25) -> [return: bb21, unwind unreachable];"⟩,
   ⟨21, [], "drop(_6) -> [return: bb22, unwind unreachable];"⟩,
   ⟨22, [], "return;"⟩,
   ⟨23, ["_38 = discriminant(_34);"], "switchInt(move _38) -> [0: bb17, 1: bb18, otherwise: bb3];"⟩,
   ⟨24, ["_44 = move ((_35 as Err).0: analysis::AnalyzeError);",
      "_45 = Result::<!, AnalyzeError>::Err(copy _44);",
      "_34 = ControlFlow::<Result<!, AnalyzeError>>::Break(move _45);"], "goto -> bb23;"⟩,
   ⟨25, ["_34 = ControlFlow::<Result<!, AnalyzeError>>::Continue(const ());"], "goto -> bb23;"⟩]

def scopes : List String :=
  [" <FrontendError as Into<AnalyzeError>>::into", " <AnalyzeError as From<FrontendError>>::from",
   " <Result<(), AnalyzeError> as Try>::branch",
   " as FromResidual<Result<!, AnalyzeError>>>::from_residual", " <AnalyzeError as From<AnalyzeError>>::from"]

def check (preamble : List String) (blocks : List Block) : Bool :=
  scopes.all (fun title => inlinedScopeCount preamble title == 1) &&
  sites.all (·.check blocks)

def accepts (mir : String) : Bool :=
  ((readBody (Artifact.rows mir) pin14920).map (fun (pre,blocks) => check pre blocks)).getD false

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
  unfold accepts at ok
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
