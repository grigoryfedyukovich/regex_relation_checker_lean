module
public import RegexRel.SourceMatch.Fix04.Route

public import RegexRel.SourceRelation.SourceBridge
public import RegexRel.SourceRelation.Dispatch

/-! Canonical backend selection from the checked CLI switch, the Automata
receiver coercion, and construction of the oriented trait object. -/

@[expose] public section
namespace RegexRel.SourceRelation.SourceBridgeSelector

open MatchRelG3RawNfa (NativeConfig)
open RustSearchExpand (ObservationSupply)
open SourceMatch.PublicPin (Body Bound)
open SourceMatch.Fix04 (runner)
open SourceBridge (Input runWrapper selectedAnalyzer)

def Backend.tag : Backend → Nat
  | .automata => 0
  | .reversal => 1
  | .minimized => 2
  | .derivatives => 3
  | .antimirov => 4
  | .abstraction => 5
  | .antichain => 6
  | .hkc => 7
  | .portfolio => 8

structure Program where
  destinations : List Nat
  automata : Nat

/-- This decoder admits the canonical slice through basic blocks 49 and
64–66. Its other destinations identify arms whose execution is outside the
canonical route. -/
def decode (body : Body) : Option Program := do
  let selector ← body.blocks[49]?
  let automata ← body.blocks[64]?
  let orient ← body.blocks[65]?
  let build ← body.blocks[66]?
  if selector.statements == [
      "_76 = copy (_1.11: BackendArg);", "_77 = copy (_1.13: AbstractionInnerArg);",
      "_75 = (move _76, move _77);", "_79 = discriminant((_75.0: BackendArg));"] &&
    selector.terminator == "switchInt(move _79) -> [0: bb64, 1: bb63, 2: bb62, 3: bb61, 4: bb60, 5: bb50, 6: bb59, 7: bb58, 8: bb57, otherwise: bb5];" &&
    automata.statements == [
      "_80 = const run::promoted[8];",
      "_74 = copy _80 as &dyn regexrel::RelationBackend (PointerCoercion(Unsize, Implicit));"] &&
    automata.terminator == "goto -> bb65;" &&
    orient.statements == ["_73 = copy _74;", "_96 = copy (_1.12: OrientationArg);"] &&
    orient.terminator == "_95 = <OrientationArg as Into<Orientation>>::into(move _96) -> [return: bb66, unwind unreachable];" &&
    build.statements == [] &&
    build.terminator == "_94 = OrientedBackend::<'_>::new(copy _73, move _95) -> [return: bb67, unwind unreachable];"
  then some ⟨[64,63,62,61,60,50,59,58,57], 64⟩
  else none

def canonicalProgram : Program := ⟨[64,63,62,61,60,50,59,58,57], 64⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem checked_selector : decode runner = some canonicalProgram := by rfl

def Program.resolve (program : Program) (route : Route) : Option Route :=
  if program.destinations[Backend.tag route.backend]? == some program.automata then
    match route.orientation, route.inner with
    | .forward, .automata => some canonical
    | _, _ => none
  else none

theorem selector_outcome (route : Route) :
    canonicalProgram.resolve route = if route = canonical then some canonical else none := by
  obtain ⟨backend, inner, orientation⟩ := route
  cases backend <;> cases inner <;> cases orientation <;> rfl

theorem selector_resolves (route : Route) :
    canonicalProgram.resolve route = some canonical ↔ route = canonical := by
  rw [selector_outcome]
  by_cases h : route = canonical <;> simp [h]

def run (body : Body) (mir : String) (route : Route) (cfg : NativeConfig)
    (clock : ObservationSupply) (input : Input) : Option AnalysisReturn := do
  let program ← decode body
  let resolved ← program.resolve route
  selectedAnalyzer mir resolved cfg clock input

theorem source_selector (body : Body) (mir : String) (cfg : NativeConfig)
    (clock : ObservationSupply) (input : Input)
    (decoded : decode body = some canonicalProgram) :
    run body mir canonical cfg clock input = runWrapper mir cfg clock input := by
  have selected := (selector_resolves canonical).mpr rfl
  simp [run, decoded, selected, SourceBridge.wrapper_selected_equiv]

theorem disabled_arm (body : Body) (mir : String) (route : Route) (cfg : NativeConfig)
    (clock : ObservationSupply) (input : Input)
    (decoded : decode body = some canonicalProgram) (disabled : route ≠ canonical) :
    run body mir route cfg clock input = none := by
  simp [run, decoded, selector_outcome, disabled]

theorem invalid_selector (body : Body) (mir : String) (route : Route) (cfg : NativeConfig)
    (clock : ObservationSupply) (input : Input) (bad : decode body = none) :
    run body mir route cfg clock input = none := by
  simp [run, bad]

theorem pinned_selector {files : SourceMatch.ProcessPin.Files} {checked}
    (pin : SourceMatch.Fix04.ProcessPin.load files = some checked)
    (mir : String) (cfg : NativeConfig) (clock : ObservationSupply) (input : Input) :
    (∃ text : String, files.builtin.publicFiles.cli = text.toUTF8 ∧
      Bound runner (SourceMatch.Artifact.rows text)) ∧
    run runner mir canonical cfg clock input = runWrapper mir cfg clock input :=
  ⟨SourceMatch.Fix04.ProcessPin.run_bound pin, source_selector runner mir cfg clock input checked_selector⟩

end RegexRel.SourceRelation.SourceBridgeSelector
