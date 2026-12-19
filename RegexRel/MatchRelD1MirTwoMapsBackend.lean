module

public import RegexRel.MatchRelD1MirTwoMapsWalk
public import RegexRel.MatchRelD1MirLiveBackend

@[expose] public section
namespace RegexRel.MatchRelD1MirInit

open RustResidualMatch (Model run brzozowski antimirov)
open RustPublicParsedMatch (sourceWord)
open RustResidualAlgebra (Reg)
open RustAntimirovSearch (NormalForm initialForm)
open MatchRelD1MirIntern (Callees Laws Rep)
open MatchRelD2MemoWalk (PrivateMemo)
open MatchSource (Samples clock limits residualPolls)
open MatchRelD3MirAntimirov (Config Fault packRaw)
open MatchReport (RawResult)

def twoSeed (worker : Worker) (inner : Callees K M) (innerFresh : M) (outerFresh : T)
    (singleton : K → List K) (start : K) : TwoMaps K M T :=
  let seeded := liveSeed worker inner innerFresh singleton start
  ⟨seeded.store,seeded.current,outerFresh,seeded.generated⟩

theorem two_seed_projection (worker : Worker) (inner : Callees K M) (innerFresh : M) (outerFresh : T)
    (singleton : K → List K) (start : K) :
    (twoSeed worker inner innerFresh outerFresh singleton start).project [] =
      liveSeed worker inner innerFresh singleton start := rfl

def executeTwoMaps (m : Model K) (worker : Worker) (inner : Callees K M) (innerFresh : M)
    (outer : Callees EdgeKey T) (outerFresh : T) (singleton : K → List K) (resolve : PrivateMemo m Memo)
    (cfg : Config) (samples : Samples) (input : String) (start : K) (memo : Memo) :
    Except Fault (TwoResult K M T Memo) :=
  walkTwo m worker inner outer resolve worker.loopImage cfg samples (sourceWord input)
    (twoSeed worker inner innerFresh outerFresh singleton start) memo 0

theorem execute_two_maps_exact [DecidableEq K] (m : Model K) (worker : Worker)
    (inner : Callees K M) (innerLaws : Laws inner) (innerFresh : M)
    (noInner : ∀ key, inner.get innerFresh key = none)
    (outer : Callees EdgeKey T) (outerLaws : Laws outer) (outerFresh : T)
    (noOuter : ∀ key, outer.get outerFresh key = none)
    (singleton : K → List K) (one : ∀ key, singleton key = [key]) (resolve : PrivateMemo m Memo)
    (cfg : Config) (samples : Samples) (input : String) (start : K) (memo : Memo)
    (valid : resolve.Valid memo) (wordFits : (sourceWord input).length ≤ cfg.wordMax) :
    let report := run m (limits cfg.cap cfg.deadline samples) start (sourceWord input)
    ∃ out edges, executeTwoMaps m worker inner innerFresh outer outerFresh singleton resolve
        cfg samples input start memo = .ok out ∧
      (out.project edges).model.report = report ∧ out.polls = residualPolls report ∧
      Rep inner out.live.store ∧ EdgeRep outer out.live.outer edges ∧ resolve.Valid out.memo := by
  have compared := walk_two_exact m worker inner outer outerLaws resolve worker.loopImage cfg samples
    (sourceWord input) (twoSeed worker inner innerFresh outerFresh singleton start) [] memo 0
    (edge_empty outer outerFresh noOuter)
  rw [two_seed_projection] at compared
  change TwoAgrees outer (executeTwoMaps m worker inner innerFresh outer outerFresh singleton resolve
    cfg samples input start memo)
    (executeWithActualMap m worker inner innerFresh singleton resolve cfg samples input start memo) at compared
  obtain ⟨live,ran,report,polls,innerOK,memoOK⟩ := execute_with_actual_map_exact m worker inner innerLaws
    innerFresh noInner singleton one resolve cfg samples input start memo valid wordFits
  cases physical : executeTwoMaps m worker inner innerFresh outer outerFresh singleton resolve
    cfg samples input start memo with
  | error fault => simp [physical,ran,TwoAgrees] at compared
  | ok out =>
    rw [physical,ran] at compared
    obtain ⟨edges,outerOK,same⟩ := compared
    have eq := Except.ok.inj same
    subst live
    exact ⟨out,edges,rfl,report,polls,innerOK,outerOK,memoOK⟩

def workerWithTwoMaps (m : Model K) (worker : Worker) (inner : Callees K M) (innerFresh : M)
    (outer : Callees EdgeKey T) (outerFresh : T) (singleton : K → List K) (resolve : PrivateMemo m Memo)
    (cfg : Config) (samples : Samples) (input : String) (start : K) (memo : Memo) : Except Fault RawResult :=
  (executeTwoMaps m worker inner innerFresh outer outerFresh singleton resolve cfg samples input start memo).map
    fun out => packRaw worker.loopImage input (clock samples out.polls)
      ⟨out.stop,(out.live.project []).model⟩

theorem worker_with_two_maps_exact [DecidableEq K] (m : Model K) (worker : Worker)
    (inner : Callees K M) (innerLaws : Laws inner) (innerFresh : M)
    (noInner : ∀ key, inner.get innerFresh key = none)
    (outer : Callees EdgeKey T) (outerLaws : Laws outer) (outerFresh : T)
    (noOuter : ∀ key, outer.get outerFresh key = none)
    (singleton : K → List K) (one : ∀ key, singleton key = [key]) (resolve : PrivateMemo m Memo)
    (cfg : Config) (samples : Samples) (input : String) (start : K) (memo : Memo)
    (valid : resolve.Valid memo) (wordFits : (sourceWord input).length ≤ cfg.wordMax) :
    let report := run m (limits cfg.cap cfg.deadline samples) start (sourceWord input)
    workerWithTwoMaps m worker inner innerFresh outer outerFresh singleton resolve cfg samples input start memo =
      .ok (MatchOrient.residualRaw input (clock samples (residualPolls report)) report) := by
  obtain ⟨out,edges,ran,report,polls,_,_,_⟩ := execute_two_maps_exact m worker inner innerLaws innerFresh
    noInner outer outerLaws outerFresh noOuter singleton one resolve cfg samples input start memo valid wordFits
  rw [workerWithTwoMaps,ran]
  simp only [Except.map,Worker.loop_image_exact,MatchRelD3MirAntimirov.captured_raw_exact,polls]
  rw [← report]
  rfl

/-- Run the Brzozowski body with a chosen concrete representations of both
captured maps and the recursive normalized derivative callback. -/
def brzozowskiWithTwoMaps {M T : Type} (ops : Callees Reg M) (fresh : M)
    (outer : Callees EdgeKey T) (outerFresh : T) (singleton : Reg → List Reg)
    (hash : MatchRelD2Steps.MemoKey → UInt64) (start : Reg) (input : String)
    (cfg : Config) (samples : Samples) : Except Fault RawResult :=
  workerWithTwoMaps brzozowski .brzozowski ops fresh outer outerFresh singleton
    (MatchRelD2MirDerivative.recursiveMemoWithConstructs hash) cfg samples input start []

/-- Run the Antimirov body with both seeded maps, decoded LinearForm
inspectors, and recursive RawForm constructor and traversal callbacks. -/
def antimirovWithTwoMaps {M T : Type} (ops : Callees NormalForm M) (fresh : M)
    (outer : Callees EdgeKey T) (outerFresh : T) (singleton : NormalForm → List NormalForm)
    (hash : MatchRelD3MemoWalk.TermKey → UInt64) (r : Reg) (normal : r.Normal) (input : String)
    (cfg : Config) (samples : Samples) : Except Fault RawResult :=
  workerWithTwoMaps MatchRelD3MirRawConstruct.inspectedModel .antimirov ops fresh outer outerFresh singleton
    (MatchRelD3MirRawConstruct.inspectedMemo hash) cfg samples input (antimirovInitial r normal) []

theorem brzozowski_with_two_maps_exact {M T : Type} (ops : Callees Reg M) (laws : Laws ops)
    (fresh : M) (absent : ∀ key, ops.get fresh key = none)
    (outer : Callees EdgeKey T) (outerLaws : Laws outer) (outerFresh : T)
    (noOuter : ∀ key, outer.get outerFresh key = none) (singleton : Reg → List Reg)
    (one : ∀ key, singleton key = [key]) (hash : MatchRelD2Steps.MemoKey → UInt64)
    (start : Reg) (input : String) (cfg : Config) (samples : Samples)
    (wordFits : (sourceWord input).length ≤ cfg.wordMax) :
    let report := run brzozowski (limits cfg.cap cfg.deadline samples) start (sourceWord input)
    brzozowskiWithTwoMaps ops fresh outer outerFresh singleton hash start input cfg samples =
      .ok (MatchOrient.residualRaw input (clock samples (residualPolls report)) report) := by
  have valid : (MatchRelD2MirDerivative.recursiveMemoWithConstructs hash).Valid [] := by
    intro row h
    cases h
  exact worker_with_two_maps_exact _ .brzozowski ops laws fresh absent outer outerLaws outerFresh noOuter singleton one _
    cfg samples input start [] valid wordFits

theorem antimirov_with_two_maps_exact {M T : Type} (ops : Callees NormalForm M) (laws : Laws ops)
    (fresh : M) (absent : ∀ key, ops.get fresh key = none)
    (outer : Callees EdgeKey T) (outerLaws : Laws outer) (outerFresh : T)
    (noOuter : ∀ key, outer.get outerFresh key = none) (singleton : NormalForm → List NormalForm)
    (one : ∀ key, singleton key = [key]) (hash : MatchRelD3MemoWalk.TermKey → UInt64)
    (r : Reg) (normal : r.Normal) (input : String) (cfg : Config) (samples : Samples)
    (wordFits : (sourceWord input).length ≤ cfg.wordMax) :
    let report := run antimirov (limits cfg.cap cfg.deadline samples) (initialForm r normal) (sourceWord input)
    antimirovWithTwoMaps ops fresh outer outerFresh singleton hash r normal input cfg samples =
      .ok (MatchOrient.residualRaw input (clock samples (residualPolls report)) report) := by
  have valid : (MatchRelD3MirRawConstruct.inspectedMemo hash).Valid [] := by
    intro row h
    cases h
  have ran := worker_with_two_maps_exact _ .antimirov ops laws fresh absent outer outerLaws outerFresh noOuter singleton one
    (MatchRelD3MirRawConstruct.inspectedMemo hash) cfg samples input (antimirovInitial r normal) []
    valid wordFits
  rw [antimirov_initial_exact] at ran
  unfold antimirovWithTwoMaps
  rw [antimirov_initial_exact]
  refine ran.trans ?_
  rw [MatchRelD3MirRawConstruct.inspected_model_eq]

end RegexRel.MatchRelD1MirInit
