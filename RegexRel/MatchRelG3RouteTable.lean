module

public import RegexRel.MatchRelG2Complete

@[expose] public section
namespace RegexRel.MatchRelG3

open RegexConfig (Backend InnerBackend Orientation Selection)
open MatchCLI (Rule Status)

def nativeBackends : List Backend :=
  [.automata, .reversal, .minimized, .derivatives, .antimirov, .antichain, .hkc, .portfolio]

def abstractions : List InnerBackend :=
  [.automata, .minimized, .derivatives, .antimirov, .antichain, .hkc]

def workerSelections : List (Backend × InnerBackend) :=
  nativeBackends.map (fun b => (b, .automata)) ++ abstractions.map (fun i => (.abstraction, i))

def matchOrientations : List Orientation := [.forward, .reversed, .auto]
def matchAlphabets : List Alphabet := [.ascii, .unicode]
def ciRules : List Rule := [.never, .no, .unknown, .nonYes]

def selections : List Selection :=
  workerSelections.flatMap fun (backend, inner) =>
    matchOrientations.map fun orientation => ⟨backend, inner, orientation⟩

def routes : List (Alphabet × Selection) :=
  matchAlphabets.flatMap fun alphabet => selections.map fun selection => (alphabet, selection)

structure MatchRegressionCall where
  alphabet : Alphabet
  selection : Selection
  accepts : Bool
  rule : Rule
  json : Bool
  deriving DecidableEq

def regressionCalls : List MatchRegressionCall :=
  routes.flatMap fun (alphabet, selection) =>
    [false, true].flatMap fun accepts =>
      ciRules.flatMap fun rule =>
        [false, true].map fun json => ⟨alphabet, selection, accepts, rule, json⟩

def MatchRegressionCall.expectedVerdict (call : MatchRegressionCall) : Status :=
  if call.accepts then .yes else .no

def MatchRegressionCall.expectedExit (call : MatchRegressionCall) : UInt8 :=
  if MatchCLI.fails call.rule call.expectedVerdict then 10 else 0

theorem listed_workers (backend : Backend) (inner : InnerBackend) :
    (backend, inner) ∈ workerSelections ↔ backend = .abstraction ∨ inner = .automata := by
  cases backend <;> cases inner <;> decide +kernel

theorem listed_route (alphabet : Alphabet) (selection : Selection) :
    (alphabet, selection) ∈ routes ↔
      selection.backend = .abstraction ∨ selection.inner = .automata := by
  rcases selection with ⟨backend, inner, orientation⟩
  have alphabetListed : alphabet ∈ matchAlphabets := by cases alphabet <;> decide +kernel
  have orientationListed : orientation ∈ matchOrientations := by
    cases orientation <;> decide +kernel
  rw [← listed_workers backend inner]
  simp only [routes, selections, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨a, _, s, ⟨⟨b, i⟩, included, m, _, selected⟩, _, eq⟩
    obtain ⟨sameBackend, sameInner, _⟩ := Selection.mk.inj (selected.trans eq)
    exact sameBackend ▸ sameInner ▸ included
  · intro included
    exact ⟨alphabet, alphabetListed, ⟨backend, inner, orientation⟩,
      ⟨(backend, inner), included, orientation, orientationListed, rfl⟩, rfl, rfl⟩

theorem all_route_dimensions (call : MatchRegressionCall) :
    call ∈ regressionCalls ↔ call.selection.backend = .abstraction ∨ call.selection.inner = .automata := by
  rcases call with ⟨alphabet, selection, accepts, rule, json⟩
  have polarity : accepts ∈ [false, true] := by cases accepts <;> decide +kernel
  have ci : rule ∈ ciRules := by cases rule <;> decide +kernel
  have format : json ∈ [false, true] := by cases json <;> decide +kernel
  change _ ↔ _
  rw [← listed_route alphabet selection]
  simp only [regressionCalls, List.mem_flatMap, List.mem_map, MatchRegressionCall.mk.injEq]
  constructor
  · rintro ⟨⟨a, s⟩, inRoutes, _, _, _, _, _, _, sameAlphabet, sameSelection, _, _, _⟩
    change a = alphabet at sameAlphabet
    change s = selection at sameSelection
    exact sameAlphabet ▸ sameSelection ▸ inRoutes
  · intro inRoutes
    exact ⟨(alphabet, selection), inRoutes, accepts, polarity, rule, ci, json, format,
      rfl, rfl, rfl, rfl, rfl⟩

theorem route_count : routes.length = 84 := by decide +kernel

set_option maxRecDepth 3000 in
theorem regression_count : regressionCalls.length = 1344 := by decide +kernel

set_option maxRecDepth 3000 in
theorem route_unique : routes.Nodup := by decide +kernel

end RegexRel.MatchRelG3
