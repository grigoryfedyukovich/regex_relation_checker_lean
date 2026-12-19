module

public import RegexRel.MatchRelG3CliInnerAliases

@[expose] public section
namespace RegexRel.MatchRelG3CliInnerAliases

open RegexConfig (Backend InnerBackend Orientation Selection)
open MatchRelG3CliEndpoint (Input Format)
open MatchRelG3ConfigFile (Services)
open MatchRelG3Measured (Hashes)
open MatchOrient (Run mode metadata worker select)
open MatchSource (Samples)

def backends : List Backend :=
  [.automata, .reversal, .minimized, .derivatives, .antimirov, .abstraction, .antichain, .hkc, .portfolio]

def inners : List InnerBackend :=
  [.automata, .minimized, .derivatives, .antimirov, .antichain, .hkc]

def orientations : List Orientation := [.forward, .reversed, .auto]

def decodedSelections : List Selection :=
  backends.flatMap fun backend =>
    inners.flatMap fun inner =>
      orientations.map fun orientation => ⟨backend, inner, orientation⟩

def factoryRoute (selection : Selection) : RustPublicRoutes.Backend × MatchOrient.Mode :=
  (select selection.backend selection.inner, mode selection.orientation)

def workerRoute (selection : Selection) : RustPublicMembership.Implementation × MatchOrient.Mode :=
  (worker selection.backend, mode selection.orientation)

def factoryRoutes := (decodedSelections.map factoryRoute).eraseDups
def publicRoutes := (decodedSelections.map canonical).eraseDups
def workerRoutes := (decodedSelections.map workerRoute).eraseDups

theorem all_decoded_choices (sel : Selection) : sel ∈ decodedSelections := by
  obtain ⟨b, i, o⟩ := sel
  apply List.mem_flatMap.mpr
  refine ⟨b, ?_, ?_⟩
  · cases b <;> simp [backends]
  · apply List.mem_flatMap.mpr
    refine ⟨i, ?_, ?_⟩
    · cases i <;> simp [inners]
    · apply List.mem_map.mpr
      exact ⟨o, by cases o <;> simp [orientations], rfl⟩

theorem mapped_routes (selection : Selection) :
    factoryRoute selection ∈ factoryRoutes ∧ canonical selection ∈ publicRoutes ∧
      workerRoute selection ∈ workerRoutes := by
  have total := all_decoded_choices selection
  exact ⟨List.mem_eraseDups.mpr (List.mem_map_of_mem total),
    List.mem_eraseDups.mpr (List.mem_map_of_mem total),
    List.mem_eraseDups.mpr (List.mem_map_of_mem total)⟩

theorem factory_route_exact (sel : Selection) (pattern subject : String) :
    (MatchRelG3Dispatch.capturedFactory.matchCall sel pattern subject).map
      (fun call => (call.backend, call.orientation)) = some (factoryRoute sel) := by
  rw [MatchRelG3Dispatch.captured_match_fields]
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem route_counts :
    decodedSelections.length = 162 ∧ factoryRoutes.length = 42 ∧ publicRoutes.length = 27 ∧
      workerRoutes.length = 9 := by
  decide +kernel

/-- The retained backend name, advertised mode, and order distinguish all
canonical public labels. The inner choice is the only discarded field. -/
theorem public_metadata_classes (a b : Selection) :
    metadata a.backend (mode a.orientation) = metadata b.backend (mode b.orientation) ↔
      canonical a = canonical b := by
  rw [MatchOrient.identified]
  rcases a with ⟨backendA, innerA, orientA⟩
  rcases b with ⟨backendB, innerB, orientB⟩
  simp only [canonical, Selection.mk.injEq, true_and]
  constructor
  · rintro ⟨sameBackend, sameMode⟩
    refine ⟨sameBackend, ?_⟩
    cases orientA <;> cases orientB <;> first | rfl | contradiction
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

def withInner (input : Input) (choice : Option InnerBackend) : Input :=
  { input with options := { input.options with inner := choice } }

/-- The decoded endpoint preserves publication even when an explicitly
supplied inner is replaced by another inner or omitted to use the default. -/
theorem endpoint_inner (input : Input) (choice : Option InnerBackend)
    (services : Services I S) (format : Format I S) (stateSlots edgeSlots : Nat)
    (h : Hashes) (u : Run) (samples : Samples) (old : Nat) (argv : List String) :
    (withInner input choice).process services format stateSlots edgeSlots h u samples old argv =
      input.process services format stateSlots edgeSlots h u samples old argv := by
  rw [Input.process_exact, Input.process_exact]
  exact process_inner h (input.errorText services format) (input.job services stateSlots edgeSlots)
    u samples input.options.selection (choice.getD MatchRelG3CliEndpoint.defaultSelection.inner)
    input.options.json old (MatchRelG3Diagnostic.debugArgs argv)

end RegexRel.MatchRelG3CliInnerAliases
