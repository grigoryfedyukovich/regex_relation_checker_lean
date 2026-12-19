module

public import RegexRel.MatchRelG3RawApiCompletion
public import RegexRel.MatchRelG3CliEndpointRelease
public import RegexRel.MatchRelB4TypedLiteral

@[expose] public section
namespace RegexRel.MatchRelG3RawNfa.Controls

open MatchRelM3Coverage (resources)
open MatchRelG3CliEndpoint (Input Format)
open MatchRelG3ConfigFile (Services)
open RustNfaMatch (Report initial advance finish expired atLimit)
open MatchSource (Samples clock)
open MatchJSON (Measured)
open MatchReport (Evidence)
open MatchCLI (Status)
open RustPublicParsedMatch (sourceWord)

def samples : Samples := ⟨0, fun _ => 0, fun {_ _} _ => Nat.le_refl 0, fun _ => Nat.le_refl 0⟩
def timing : Measured := ⟨2, 3, 7, 0⟩

def noBudget : NativeConfig := { cap := 0, deadline := 0 }
def noCap : NativeConfig := { cap := 0, deadline := 1 }
def badCI : NativeConfig := { cap := 2, deadline := 1, ciExit := -1 }

def tree := MatchRelB4TypedLiteral.tree .ascii
def graph := MatchRelM3Coverage.graph .ascii

def emptyNo : Report := finish (initial [0]) false
def timeout : Report := expired (initial [0])
def stateLimit : Report := atLimit (initial [0]) [1]
def admittedYes : Report := finish (advance (initial [0]) [1]) true

def payload : Option (Except MatchRelG3CliControl.AnalysisError MatchRelG3Lift.Out ×
    List MatchRelG3Analyze.Cleanup) → Option (Status × String × Nat × Nat × Option Evidence)
  | some (.ok (.inl record), _) =>
    some (record.verdict, record.id, record.counters.visited, record.counters.generated, record.witness)
  | _ => none

theorem fixture_report (cfg : NativeConfig) (subject : String) (worker : Report)
    (samePolicy : cfg.policy = ({} : NativeConfig).policy)
    (width : (sourceWord subject).length < 2^64)
    (run : MatchPolledLoop.backend graph resources.stateSlots cfg.cap.toNat cfg.deadline.toNat
      (clock samples) subject = some worker)
    (room : (resultRecord cfg timing graph samples subject worker).total < 2^128) :
    api resources samples timing cfg "a" subject =
      some (.ok (.inl (resultRecord cfg timing graph samples subject worker)), [.graph, .expression]) := by
  have valid : RegexConfig.ValidConfig ⟨.ascii, 1, 1, 1000, false, 10⟩ := by
    simp [RegexConfig.ValidConfig]
  have parsed : ParserSites.parse cfg.policy "a" = .ok tree :=
    samePolicy ▸ MatchRelB4TypedLiteral.parse_exact .ascii 1 1 1000 false 10 .never true valid
  have ready := MatchRelB4TypedLiteral.graph_exact .ascii
  rw [api_on_compiled_route samples timing cfg "a" subject (g := graph) parsed ready.1 ready.2.1 width run,
    ite_eq_left room]

/-- Public direct reports expose the seed, early timeout, unaffordable
transition, and the fact that library Match has no CI exit-code validation. -/
theorem raw_counterexamples :
    payload (api resources samples timing noBudget "a" "") = some (.no, "match.no", 1, 0, none) ∧
    payload (api resources samples timing noBudget "a" "a") = some (.unknown, "match.timeout", 1, 0, none) ∧
    payload (api resources samples timing noCap "a" "a") = some (.unknown, "match.state_limit", 1, 1, none) ∧
    payload (api resources samples timing badCI "a" "a") =
      some (.yes, "match.yes", 2, 1, some ⟨"a", "in_language", 1⟩) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [fixture_report noBudget "" emptyNo rfl (by decide) (by with_unfolding_all rfl) (by decide)]
    rfl
  · rw [fixture_report noBudget "a" timeout rfl (by decide) (by with_unfolding_all rfl) (by decide)]
    rfl
  · rw [fixture_report noCap "a" stateLimit rfl (by decide) (by with_unfolding_all rfl) (by decide)]
    rfl
  · rw [fixture_report badCI "a" admittedYes rfl (by decide) (by with_unfolding_all rfl) (by decide)]
    rfl

def input (cfg : NativeConfig) : Input :=
  ⟨{flags := ⟨some cfg.alphabet, some cfg.cap, some cfg.deadline, some cfg.repeatLimit,
      some cfg.dot, some cfg.ciExit⟩}, "a", "a", by decide, by decide⟩

def files : Services Unit Unit := ⟨fun _ => false, fun _ => .error (), fun _ => .error (), id⟩
def formatter : Format Unit Unit := ⟨fun _ => "", fun _ => ""⟩

theorem cli_counterexamples (h : MatchRelG3Measured.Hashes) (u : MatchOrient.Run)
    (old : Nat) (argv : List String) :
    (input noBudget).process files formatter 2 1 h u samples old argv =
      some ⟨2, ByteArray.empty,
        MatchCLI.utf "configuration error: max_product_states must be greater than zero\n".toList⟩ ∧
    (input {noBudget with cap := 2}).process files formatter 2 1 h u samples old argv =
      some ⟨2, ByteArray.empty,
        MatchCLI.utf "configuration error: timeout_ms must be greater than zero\n".toList⟩ ∧
    (input badCI).process files formatter 2 1 h u samples old argv =
      some ⟨2, ByteArray.empty,
        MatchCLI.utf "configuration error: ci_exit_code must be between 1 and 255\n".toList⟩ := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply Input.rejected_before_analysis
    rfl

end RegexRel.MatchRelG3RawNfa.Controls
