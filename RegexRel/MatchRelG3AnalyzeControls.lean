module

public import RegexRel.MatchRelG3AnalyzeMutations
public import RegexRel.MatchRelG3AnalyzeRefine

@[expose] public section
namespace RegexRel.MatchRelG3Analyze

def probeInput : Input Unit Unit := ⟨"pattern", "subject", (), ()⟩

def probeCalls : Calls Unit Unit Unit Nat Bool Unit Unit Unit String String where
  now _ := ()
  elapsed phase _ := match phase with | .parse => 1 | .build => 2
  parse _ _ := some (.ok ())
  isUnsupported := id
  convertError _ := "parse error"
  unsupported _ tag _ _ _ _ := some tag
  compile _ := some ()
  dispatch _ _ _ _ _ := some ()
  report _ _ _ _ parse build _ :=
    if parse = 1 ∧ build = 2 then some "ordered phases" else some "swapped phases"
  validate report _ subject :=
    if subject = "subject" then
      if report = "ordered phases" then some ("validated ordered", .ok ())
      else some ("validated swapped", .ok ())
    else some (report, .error "wrong subject")

theorem analyzer_mutation_controls :
    run captured probeCalls probeInput = some (.ok "validated ordered", [.graph, .expression]) ∧
    run subjectMutation probeCalls probeInput = some (.error "wrong subject", [.report, .graph, .expression]) ∧
    run timeMutation probeCalls probeInput = some (.ok "validated swapped", [.graph, .expression]) ∧
    run branchMutation probeCalls probeInput = none := by
  exact ⟨by with_unfolding_all rfl, by with_unfolding_all rfl,
    by with_unfolding_all rfl, by with_unfolding_all rfl⟩

theorem analyzer_frontend_controls :
    run captured {probeCalls with parse := fun _ _ => some (.error true)} probeInput =
      some (.ok "regex", []) ∧
    run captured {probeCalls with parse := fun _ _ => some (.error false)} probeInput =
      some (.error "parse error", []) := by
  exact ⟨by with_unfolding_all rfl, by with_unfolding_all rfl⟩

end RegexRel.MatchRelG3Analyze
