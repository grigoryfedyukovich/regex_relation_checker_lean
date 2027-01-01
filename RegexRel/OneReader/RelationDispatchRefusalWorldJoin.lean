import RegexRel.OneReader.RelationDispatchBuildRefusalServices
import RegexRel.OneReader.RelationDispatchFullSuffix

/-! One service table for all relation public branches. Refusal methods,
actual worker, report, validator and frontend install disjoint first-party
call families. Early returns use the very same checked table, with unused
fuel slots zero; no permissive alternate first-party service is required. -/
namespace RegexRel.OneReader.RelationDispatch
open MatchRelA4BaseReport (Runtime Value)
open MatchRelG3RawNfa (NativeConfig)
open ParserOuter (ConfigForm)
open RelationSearch (Services)
open MatchJSON (Phases)
open RelationFrontend (FrontendPlan)
open RelationValidatorCaller (TailE3)
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

private theorem world_ext_refusal {a b : World} (tags : a.tagNumber = b.tagNumber)
    (consts : a.const = b.const) (calls : a.call = b.call) : a = b := by
  cases a; cases b; simp_all

private theorem parse_refusal_other {base img cfg form r enc name args s}
    (neq : name ≠ "<FrontendErrorKind as PartialEq>::eq")
    (ninto : name ≠ "<FrontendError as Into<AnalyzeError>>::into")
    (nreport : name ≠ "unsupported_report") :
    (parseRefusalBase base img cfg form r enc).call name args s = base.call name args s := by
  dsimp [parseRefusalBase]
  split <;> simp_all

private theorem build_refusal_other {base img cfg form r enc name args s}
    (neq : name ≠ "<FrontendErrorKind as PartialEq>::eq")
    (ninto : name ≠ "<FrontendError as Into<AnalyzeError>>::into")
    (nreport : name ≠ "unsupported_report") (nbuild : name ≠ "build_refusal_report") :
    (buildRefusalBase base img cfg form r enc).call name args s = base.call name args s := by
  dsimp [buildRefusalBase]
  split <;> simp_all [parse_refusal_other neq ninto nreport]

private theorem worker_other {base img svc fuel name args s}
    (nb : name ≠ "<dyn RelationBackend as RelationBackend>::analyze_binary_expr")
    (ne : name ≠ "<dyn RelationBackend as RelationBackend>::analyze_empty_expr") :
    (installWorker base img svc fuel).call name args s = base.call name args s := by
  dsimp [installWorker]
  split <;> simp_all

private theorem report_other {base img r enc name args s}
    (nb : name ≠ "report_from_binary_outcome") (ne : name ≠ "report_from_empty_outcome") :
    (RelationOutcomeCaller.install base img r enc).call name args s = base.call name args s := by
  dsimp [RelationOutcomeCaller.install]
  split <;> simp_all

private theorem validate_other {base img el bf ef name args s}
    (nb : name ≠ "validate_binary_witness") (ne : name ≠ "validate_empty_witness") :
    (RelationValidatorCaller.install base img el bf ef).call name args s = base.call name args s := by
  dsimp [RelationValidatorCaller.install]
  split <;> simp_all

def relationServiceBase (base : World) (img : Array String) (svc : Services) (fuel : Nat)
    (r : Runtime) (enc : Value → Val) (elapsed bf ef : Nat) : World :=
  installWorker (RelationOutcomeCaller.combined base img r enc elapsed bf ef) img svc fuel

theorem relationServiceBase_e3 {base : World} (e3 : TailE3 base) (img : Array String)
    (svc : Services) (fuel : Nat) (r : Runtime) (enc : Value → Val) (elapsed bf ef : Nat) :
    TailE3 (relationServiceBase base img svc fuel r enc elapsed bf ef) := by
  constructor
  · exact e3.continueTag
  · exact e3.breakTag
  · exact e3.tryOk
  · exact e3.tryErr
  · exact e3.fromResidual
  · exact e3.dropOwner

private theorem service_other {base img svc fuel r enc elapsed bf ef name args s}
    (nwb : name ≠ "<dyn RelationBackend as RelationBackend>::analyze_binary_expr")
    (nwe : name ≠ "<dyn RelationBackend as RelationBackend>::analyze_empty_expr")
    (nrb : name ≠ "report_from_binary_outcome") (nre : name ≠ "report_from_empty_outcome")
    (nvb : name ≠ "validate_binary_witness") (nve : name ≠ "validate_empty_witness") :
    (relationServiceBase base img svc fuel r enc elapsed bf ef).call name args s = base.call name args s := by
  simp only [relationServiceBase,RelationOutcomeCaller.combined,worker_other nwb nwe,validate_other nvb nve,report_other nrb nre]

/-- The refusal adapter commutes with every funded report/search service;
its external constant and actual call contracts are preserved. -/
theorem refusal_funded_commute (base : World) (img : Array String) (cfg : NativeConfig) (form : ConfigForm)
    (svc : Services) (fuel : Nat) (r : Runtime) (enc : Value → Val) (elapsed bf ef : Nat) :
    buildRefusalBase (relationServiceBase base img svc fuel r enc elapsed bf ef) img cfg form r enc =
    relationServiceBase (buildRefusalBase base img cfg form r enc) img svc fuel r enc elapsed bf ef := by
  refine world_ext_refusal rfl rfl ?_
  funext name args s
  by_cases he : name = "<FrontendErrorKind as PartialEq>::eq"
  · subst name; rfl
  by_cases hi : name = "<FrontendError as Into<AnalyzeError>>::into"
  · subst name; rfl
  by_cases hu : name = "unsupported_report"
  · subst name; rfl
  by_cases hb : name = "build_refusal_report"
  · subst name; rfl
  by_cases hwb : name = "<dyn RelationBackend as RelationBackend>::analyze_binary_expr"
  · subst name; rfl
  by_cases hwe : name = "<dyn RelationBackend as RelationBackend>::analyze_empty_expr"
  · subst name; rfl
  by_cases hrb : name = "report_from_binary_outcome"
  · subst name; rfl
  by_cases hre : name = "report_from_empty_outcome"
  · subst name; rfl
  by_cases hvb : name = "validate_binary_witness"
  · subst name; rfl
  by_cases hve : name = "validate_empty_witness"
  · subst name; rfl
  simp only [build_refusal_other he hi hu hb,service_other hwb hwe hrb hre hvb hve]

/-- Reinstalling the parser refusal adapter is idempotent over the complete
refusal adapter, preserving its build-refusal service. -/
theorem parser_refusal_reinstall (base : World) (img : Array String) (cfg : NativeConfig) (form : ConfigForm)
    (r : Runtime) (enc : Value → Val) :
    parseRefusalBase (buildRefusalBase base img cfg form r enc) img cfg form r enc =
      buildRefusalBase base img cfg form r enc := by
  refine world_ext_refusal rfl ?_ ?_
  · funext name
    dsimp [buildRefusalBase,parseRefusalBase]
    split <;> simp_all
  · funext name args s
    by_cases he : name = "<FrontendErrorKind as PartialEq>::eq"
    · subst name; simp [parseRefusalBase,buildRefusalBase] <;> split <;> simp_all
    by_cases hi : name = "<FrontendError as Into<AnalyzeError>>::into"
    · subst name; simp [parseRefusalBase,buildRefusalBase] <;> split <;> simp_all
    by_cases hu : name = "unsupported_report"
    · subst name; simp [parseRefusalBase,buildRefusalBase] <;> split <;> simp_all
    exact parse_refusal_other he hi hu

/-- Single world constructor shared by every release-facing branch. -/
def canonicalRelationWorld (base : World) (img : Array String) (cfg : NativeConfig) (form : ConfigForm)
    (plan : FrontendPlan) (times : Phases) (svc : Services) (fuel : Nat)
    (r : Runtime) (enc : Value → Val) (elapsed bf ef : Nat) : World :=
  joinedWorld (buildRefusalBase base img cfg form r enc) img cfg form plan times svc fuel r enc elapsed bf ef

theorem canonical_world_build_refusal (base : World) (img : Array String) (cfg : NativeConfig) (form : ConfigForm)
    (plan : FrontendPlan) (times : Phases) (svc : Services) (fuel : Nat)
    (r : Runtime) (enc : Value → Val) (elapsed bf ef : Nat) :
    canonicalRelationWorld base img cfg form plan times svc fuel r enc elapsed bf ef =
    buildRefusalWorld (relationServiceBase base img svc fuel r enc elapsed bf ef) img cfg form plan r enc times.parse times.build := by
  unfold canonicalRelationWorld joinedWorld buildRefusalWorld
  rw [refusal_funded_commute]
  rfl

theorem canonical_world_parse_refusal (base : World) (img : Array String) (cfg : NativeConfig) (form : ConfigForm)
    (plan : FrontendPlan) (times : Phases) (svc : Services) (fuel : Nat)
    (r : Runtime) (enc : Value → Val) (elapsed bf ef : Nat) :
    canonicalRelationWorld base img cfg form plan times svc fuel r enc elapsed bf ef =
    parseRefusalWorld (buildRefusalBase (relationServiceBase base img svc fuel r enc elapsed bf ef) img cfg form r enc)
      img cfg form plan r enc times.parse times.build := by
  rw [canonical_world_build_refusal]
  unfold buildRefusalWorld parseRefusalWorld
  rw [parser_refusal_reinstall]

end RegexRel.OneReader.RelationDispatch
