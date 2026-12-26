module

public import RegexRel.SourceMatch.Trust.CharsetGraph12
public import RegexRel.SourceMatch.Trust.RouteBranches
public import RegexRel.SourceMatch.Trust.EnumBridge12

/-! The Stage 12 witness gate decoded bb8 but did not gate the preceding
verdict switch and Boolean constants against repinned bodies. Reuse the
existing complete decision-edge reader instead of introducing another
validator model. This projection is about the returned internal-error
decision, not the allocated message, mutated report, or timing effects. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.WitnessDispatch13

open PublicPin (Body pin14671 pin14879)
open MatchReportValidation (Verdict claim)
open MatchRelA4ValidateDecode (verdictTag)
open CharsetGraph12 (bodyFor certify)

def read (validator promotion : Body) : Option ReportEdges := do
  guard (validator.signature ==
    "fn validate_match_witness(_1: &mut report::Report, _2: &Nfa, _3: &str) -> Result<(), AnalyzeError> {" &&
    promotion.signature == "const validate_match_witness::promoted[0]: &Verdict = {" &&
    validator.occurrences == 1 && promotion.occurrences == 1)
  guard (promotedYes promotion)
  let skipped ← validator.blocks[4]?
  let bad ← validator.blocks[15]?
  let good ← validator.blocks[24]?
  let exit ← validator.blocks[25]?
  guard (skipped.statements == ["_0 = Result::<(), AnalyzeError>::Ok(const ());"] &&
    skipped.terminator == "goto -> bb25;" &&
    bad.statements == ["_12 = AnalyzeError::Internal(move _13);",
      "_0 = Result::<(), AnalyzeError>::Err(move _12);"] && bad.terminator == "goto -> bb25;" &&
    good.statements == ["_0 = Result::<(), AnalyzeError>::Ok(const ());"] &&
    good.terminator == "goto -> bb25;" && exit.statements.isEmpty && exit.terminator == "return;")
  decodeReportEdges validator.blocks

def decodeBodies (bodies : List Body) : Option {e : ReportEdges // e = pinnedReportEdges} := do
  let validator ← bodyFor pin14671 bodies
  let promotion ← bodyFor pin14879 bodies
  certify pinnedReportEdges (read validator promotion)

def admit (bodies : List Body) : Bool := (decodeBodies bodies).isSome

/-- A non-determining report must not run the replay call. On a determining
report, the independently replayed bit is compared with the claimed Yes
bit. The selected continuation must be exactly the success or error arm. -/
def run (edges : ReportEdges) (tag : Nat) (replay : Option Bool) : Option Bool := do
  let dst := (edges.determiningCases.lookup tag).getD edges.determiningFallback
  let validate := edges.validation.select (dst == 2)
  if validate == 4 then return true
  else if validate == 5 then
    let actual ← replay
    let next := edges.mismatch.select (actual != (tag == 0))
    if next == 16 then return true else if next == 9 then return false else none
  else none

def expected (verdict : Verdict) (replay : Option Bool) : Option Bool :=
  match claim verdict with
  | none => some true
  | some v => replay.map (· == v)

theorem canonical_exact (verdict : Verdict) (replay : Option Bool) :
    run pinnedReportEdges (verdictTag verdict) replay = expected verdict replay := by
  cases verdict <;> cases replay <;> try rfl
  all_goals rename_i b; cases b <;> rfl

theorem decoded_exact {bodies : List Body} {edges : {e : ReportEdges // e = pinnedReportEdges}}
    (accepted : decodeBodies bodies = some edges) (verdict : Verdict) (replay : Option Bool) :
    run edges.val (verdictTag verdict) replay = expected verdict replay := by
  rw [edges.property]
  exact canonical_exact verdict replay

structure Image (rows : List String) where
  edges : {e : ReportEdges // e = pinnedReportEdges}
  validator : Body
  promotion : Body
  validatorSelected : bodyFor pin14671 Fix04.PublicPin.pinBodies = some validator
  promotionSelected : bodyFor pin14879 Fix04.PublicPin.pinBodies = some promotion
  decoded : read validator promotion = some edges.val
  validatorBound : PublicPin.Bound validator rows
  promotionBound : PublicPin.Bound promotion rows

def load (rows : List String) : Option (Image rows) := do
  match hv : bodyFor pin14671 Fix04.PublicPin.pinBodies with
  | none => none
  | some v =>
    match hp : bodyFor pin14879 Fix04.PublicPin.pinBodies with
    | none => none
    | some p =>
      match h : certify pinnedReportEdges (read v p) with
      | none => none
      | some e =>
        if vb : v.check rows = true then
          if pb : p.check rows = true then
            some ⟨e,v,p,hv,hp,CharsetGraph12.certify_read h,
              Body.check_iff.mp vb,Body.check_iff.mp pb⟩
          else none
        else none

/-- The numeric input is not freely selected: the already-bound Debug
reader supplies the tag of the corresponding model-side verdict. -/
theorem Image.exact {rows : List String} {parser : ParserBranch12.Image rows}
    (im : Image rows) (enums : EnumBridge12.Image parser)
    (verdict : Verdict) (replay : Option Bool) :
    (enums.verdict.tags.lookup (EnumBridge12.verdictName verdict)).bind
      (fun tag => run im.edges.val tag replay) = expected verdict replay := by
  rw [EnumBridge12.verdict_tag_exact enums verdict, im.edges.property]
  exact canonical_exact verdict replay

theorem pins_read : read pin14671 pin14879 = some pinnedReportEdges := by decide +kernel

end RegexRel.SourceMatch.Trust.WitnessDispatch13
