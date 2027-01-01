import RegexRel.OneReader.RelationDispatchReportEdge
import RegexRel.OneReader.RelationOutcomeCallerValidation

/-! The real frontend, worker, report and validator worlds install
disjoint first-party call families. This explicit equality lets the
canonical funded prefix and the existing actual suffix run under one
world, not merely separately proved fragments. -/
namespace RegexRel.OneReader.RelationDispatch
open MatchRelA4BaseReport (Runtime Value)
open RelationFrontend (FrontendPlan)
open RelationSearch (Services)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

private theorem world_ext {a b : World} (tags : a.tagNumber = b.tagNumber)
    (consts : a.const = b.const) (calls : a.call = b.call) : a = b := by
  cases a; cases b
  simp_all

private theorem frontend_other {base img cfg form plan parse build name args s}
    (np : name ≠ "parse") (nr : name ≠ "required_states") (nb : name ≠ "Nfa::from_expr")
    (nrem : name ≠ "remaining_budget") (nn : name ≠ "Instant::now") (ne : name ≠ "Instant::elapsed") :
    (RelationFrontend.world base img cfg form plan parse build).call name args s = base.call name args s := by
  dsimp [RelationFrontend.world]
  split <;> simp_all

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

theorem frontend_worker_commutes_combined (base : World) (img : Array String)
    (cfg : MatchRelG3RawNfa.NativeConfig) (form : ParserOuter.ConfigForm) (plan : FrontendPlan)
    (parse build : Nat) (svc : Services) (fuel : Nat) (r : Runtime) (enc : Value → Val)
    (elapsed bf ef : Nat) :
    RelationFrontend.world (installWorker (RelationOutcomeCaller.combined base img r enc elapsed bf ef) img svc fuel)
        img cfg form plan parse build =
      RelationOutcomeCaller.combined (RelationFrontend.world (installWorker base img svc fuel)
        img cfg form plan parse build) img r enc elapsed bf ef := by
  refine world_ext ?_ ?_ ?_
  · rfl
  · rfl
  funext name args s
  by_cases hp : name = "parse"
  · subst name; rfl
  by_cases hr : name = "required_states"
  · subst name; rfl
  by_cases hb : name = "Nfa::from_expr"
  · subst name; rfl
  by_cases hm : name = "remaining_budget"
  · subst name; rfl
  by_cases hn : name = "Instant::now"
  · subst name; rfl
  by_cases he : name = "Instant::elapsed"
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
  simp only [RelationOutcomeCaller.combined,frontend_other hp hr hb hm hn he,worker_other hwb hwe,
    report_other hrb hre,validate_other hvb hve]

end RegexRel.OneReader.RelationDispatch
