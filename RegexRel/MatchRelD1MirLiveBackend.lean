module

public import RegexRel.MatchRelD1MirLiveWalk
public import RegexRel.MatchRelD2MirDerivativeConstruct
public import RegexRel.MatchRelD3MirRawInspect

@[expose] public section
namespace RegexRel.MatchRelD1MirInit

open RustResidualMatch (Model State seed run brzozowski antimirov)
open RustPublicParsedMatch (sourceWord)
open RustResidualAlgebra (Reg)
open RustAntimirovSearch (NormalForm initialForm)
open MatchRelD1MirIntern (Callees Laws Rep)
open MatchRelD2MemoWalk (PrivateMemo)
open MatchSource (Samples clock limits residualPolls)
open MatchRelD3MirAntimirov (Config Fault packRaw)
open MatchReport (RawResult)

/-- The Brzozowski image exposes the comparison as a strict selector;
normalize that polarity without changing the captured report operands. -/
def Worker.loopImage : Worker → MatchRelD3MirAntimirov.Image
  | .antimirov => MatchRelD3MirAntimirov.captured
  | .brzozowski =>
    let p := MatchRelD2MirCaptured.captured
    ⟨p.initialId,p.initialGenerated,p.increment,!p.strictTimeout,p.timeoutOnComparison,
      p.breakOnDead,p.foundOnNullable,p.timeoutSite.code,p.limitSite.code,p.foundSite.code,
      p.exhaustedSite.code,p.timeoutSite.extraction,p.limitSite.extraction,p.foundSite.extraction,
      p.exhaustedSite.extraction,p.relation⟩

theorem Worker.loop_image_exact (worker : Worker) :
    worker.loopImage = MatchRelD3MirAntimirov.captured := by cases worker <;> rfl

def liveSeed (worker : Worker) (ops : Callees K M) (fresh : M)
    (singleton : K → List K) (key : K) : Live K M :=
  ⟨newStore capturedInit worker ops fresh singleton key,worker.loopImage.initialId,[],
    worker.loopImage.initialGenerated⟩

theorem live_seed_exact (worker : Worker) (ops : Callees K M) (fresh : M)
    (singleton : K → List K) (one : ∀ key, singleton key = [key]) (start : K) :
    (liveSeed worker ops fresh singleton start).model = seed start := by
  unfold liveSeed Live.model newStore
  rw [Worker.loop_image_exact,one]
  rfl

def executeWithActualMap {K M Memo : Type} [DecidableEq K] (m : Model K) (worker : Worker)
    (ops : Callees K M) (fresh : M) (singleton : K → List K) (resolve : PrivateMemo m Memo)
    (cfg : Config) (samples : Samples) (input : String) (start : K) (memo : Memo) :
    Except Fault (LiveResult K M Memo) :=
  walkLive m worker ops resolve worker.loopImage cfg samples (sourceWord input)
    (liveSeed worker ops fresh singleton start) memo 0

/-- A map initialized by the captured new body remains the inverse of the
exact installed vector after the timed loop. The full projected report,
memo validity, and terminal sample cursor agree with the worker model. -/
theorem execute_with_actual_map_exact {K M Memo : Type} [DecidableEq K] (m : Model K)
    (worker : Worker) (ops : Callees K M) (laws : Laws ops) (fresh : M)
    (absent : ∀ key, ops.get fresh key = none) (singleton : K → List K)
    (one : ∀ key, singleton key = [key]) (resolve : PrivateMemo m Memo)
    (cfg : Config) (samples : Samples) (input : String) (start : K) (memo : Memo)
    (valid : resolve.Valid memo) (wordFits : (sourceWord input).length ≤ cfg.wordMax) :
    let report := run m (limits cfg.cap cfg.deadline samples) start (sourceWord input)
    ∃ actual, executeWithActualMap m worker ops fresh singleton resolve cfg samples input start memo =
      .ok actual ∧ actual.model.report = report ∧ actual.polls = residualPolls report ∧
      Rep ops actual.live.store ∧ resolve.Valid actual.memo := by
  let first := liveSeed worker ops fresh singleton start
  have initial : Rep ops first.store :=
    (captured_initialize_rep worker ops laws fresh absent singleton one start).2
  have startEq := live_seed_exact worker ops fresh singleton one start
  have moved := live_walk_exact m worker ops laws resolve worker.loopImage cfg samples
    (sourceWord input) first memo 0 initial
  have lengthFits : (seed start).generated + (sourceWord input).length ≤ cfg.wordMax := by
    simpa only [seed,Nat.zero_add] using wordFits
  obtain ⟨updated,logical,memoValid⟩ := MatchRelD3MirAntimirov.captured_walk_exact m resolve cfg samples
    (sourceWord input) (seed start) memo start (RustResidualMatch.start_good m start)
    rfl valid lengthFits
  have expose := moved.1
  rw [show first.model = seed start from startEq,Worker.loop_image_exact] at expose
  have executable : executeWithActualMap m worker ops fresh singleton resolve cfg samples input start memo =
      walkLive m worker ops resolve MatchRelD3MirAntimirov.captured cfg samples
        (sourceWord input) first memo 0 := by
    unfold executeWithActualMap
    rw [Worker.loop_image_exact]
  rw [← executable] at expose
  rw [show (seed start).generated = 0 from rfl] at logical
  rw [logical] at expose
  cases capturedRun : executeWithActualMap m worker ops fresh singleton resolve cfg samples input start memo with
  | error fault => simp [capturedRun,Except.map] at expose
  | ok actual =>
    have reports := Except.ok.inj (show Except.ok actual.model = _ from by
      simpa only [capturedRun,Except.map] using expose)
    have memoEq : actual.memo = updated := congrArg MatchRelD3MirAntimirov.Result.memo reports
    exact ⟨actual,rfl,congrArg MatchRelD3MirAntimirov.Result.report reports,
      congrArg MatchRelD3MirAntimirov.Result.polls reports,moved.2 actual capturedRun,
      by rw [memoEq]; exact memoValid⟩

def workerWithActualMap {K M Memo : Type} [DecidableEq K] (m : Model K) (worker : Worker)
    (ops : Callees K M) (fresh : M) (singleton : K → List K) (resolve : PrivateMemo m Memo)
    (cfg : Config) (samples : Samples) (input : String) (start : K) (memo : Memo) : Except Fault RawResult :=
  (executeWithActualMap m worker ops fresh singleton resolve cfg samples input start memo).map fun actual =>
    packRaw worker.loopImage input (clock samples actual.polls) actual.model.report

theorem worker_with_actual_map_exact {K M Memo : Type} [DecidableEq K] (m : Model K)
    (worker : Worker) (ops : Callees K M) (laws : Laws ops) (fresh : M)
    (absent : ∀ key, ops.get fresh key = none) (singleton : K → List K)
    (one : ∀ key, singleton key = [key]) (resolve : PrivateMemo m Memo)
    (cfg : Config) (samples : Samples) (input : String) (start : K) (memo : Memo)
    (valid : resolve.Valid memo) (wordFits : (sourceWord input).length ≤ cfg.wordMax) :
    let report := run m (limits cfg.cap cfg.deadline samples) start (sourceWord input)
    workerWithActualMap m worker ops fresh singleton resolve cfg samples input start memo =
      .ok (MatchOrient.residualRaw input (clock samples (residualPolls report)) report) := by
  obtain ⟨actual,executed,report,polls,_,_⟩ :=
    execute_with_actual_map_exact m worker ops laws fresh absent singleton one resolve cfg samples input
      start memo valid wordFits
  unfold workerWithActualMap
  rw [executed]
  change Except.ok (packRaw worker.loopImage input (clock samples actual.polls) actual.model.report) = _
  rw [Worker.loop_image_exact,MatchRelD3MirAntimirov.captured_raw_exact,polls,report]

/-- Run the Brzozowski body with a chosen concrete representation of the
captured store and the recursive normalized derivative callback. -/
def brzozowskiWithMap {M : Type} (ops : Callees Reg M) (fresh : M) (singleton : Reg → List Reg)
    (hash : MatchRelD2Steps.MemoKey → UInt64) (start : Reg) (input : String)
    (cfg : Config) (samples : Samples) : Except Fault RawResult :=
  workerWithActualMap brzozowski .brzozowski ops fresh singleton
    (MatchRelD2MirDerivative.recursiveMemoWithConstructs hash) cfg samples input start []

/-- Run the Antimirov body with the actual seeded map, decoded LinearForm
inspectors, and recursive RawForm constructor and traversal callbacks. -/
def antimirovWithMap {M : Type} (ops : Callees NormalForm M) (fresh : M)
    (singleton : NormalForm → List NormalForm)
    (hash : MatchRelD3MemoWalk.TermKey → UInt64) (r : Reg) (normal : r.Normal) (input : String)
    (cfg : Config) (samples : Samples) : Except Fault RawResult :=
  workerWithActualMap MatchRelD3MirRawConstruct.inspectedModel .antimirov ops fresh singleton
    (MatchRelD3MirRawConstruct.inspectedMemo hash) cfg samples input (antimirovInitial r normal) []

theorem brzozowski_with_map_exact {M : Type} (ops : Callees Reg M) (laws : Laws ops)
    (fresh : M) (absent : ∀ key, ops.get fresh key = none) (singleton : Reg → List Reg)
    (one : ∀ key, singleton key = [key]) (hash : MatchRelD2Steps.MemoKey → UInt64)
    (start : Reg) (input : String) (cfg : Config) (samples : Samples)
    (wordFits : (sourceWord input).length ≤ cfg.wordMax) :
    let report := run brzozowski (limits cfg.cap cfg.deadline samples) start (sourceWord input)
    brzozowskiWithMap ops fresh singleton hash start input cfg samples =
      .ok (MatchOrient.residualRaw input (clock samples (residualPolls report)) report) := by
  have valid : (MatchRelD2MirDerivative.recursiveMemoWithConstructs hash).Valid [] := by
    intro row h
    cases h
  exact worker_with_actual_map_exact _ .brzozowski ops laws fresh absent singleton one _
    cfg samples input start [] valid wordFits

theorem antimirov_with_map_exact {M : Type} (ops : Callees NormalForm M) (laws : Laws ops)
    (fresh : M) (absent : ∀ key, ops.get fresh key = none) (singleton : NormalForm → List NormalForm)
    (one : ∀ key, singleton key = [key]) (hash : MatchRelD3MemoWalk.TermKey → UInt64)
    (r : Reg) (normal : r.Normal) (input : String) (cfg : Config) (samples : Samples)
    (wordFits : (sourceWord input).length ≤ cfg.wordMax) :
    let report := run antimirov (limits cfg.cap cfg.deadline samples) (initialForm r normal) (sourceWord input)
    antimirovWithMap ops fresh singleton hash r normal input cfg samples =
      .ok (MatchOrient.residualRaw input (clock samples (residualPolls report)) report) := by
  have valid : (MatchRelD3MirRawConstruct.inspectedMemo hash).Valid [] := by
    intro row h
    cases h
  have ran := worker_with_actual_map_exact _ .antimirov ops laws fresh absent singleton one
    (MatchRelD3MirRawConstruct.inspectedMemo hash) cfg samples input (antimirovInitial r normal) []
    valid wordFits
  rw [antimirov_initial_exact] at ran
  unfold antimirovWithMap
  rw [antimirov_initial_exact]
  refine ran.trans ?_
  rw [MatchRelD3MirRawConstruct.inspected_model_eq]

end RegexRel.MatchRelD1MirInit
