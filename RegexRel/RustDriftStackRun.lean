module

public import RegexRel.RustDriftStackReplay

@[expose] public section

/-!
# Replay fixed stack storage through the exact discovery trace

The slot state starts with no initialized active cells. Every step
observes and then updates the same storage representation. The root
step uses the surviving active cells after the final ordinary step.
-/

namespace RegexRel.RustDriftStackRun

open RustDriftDriver RustDriftOuter RustDriftRoot RustDriftDiscovery
open RustDriftStackReplay RustDriftStackSlots

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

def applyTrace {n scratch : Nat} {start finish : TreeState T} :
    Trace n scratch start finish → Slots T → Slots T
  | .done _, slots => slots
  | @Trace.step _ _ _ state _ tree bounds rest, slots =>
      let depth := stepDepth n scratch state tree bounds
      let collapsed := collapseTrees scratch depth state.stack state.prev
      applyTrace rest (pushCell slots collapsed depth)

def ReadThrough {n scratch : Nat} {start finish : TreeState T} :
    Trace n scratch start finish → Slots T → Prop
  | .done _, _ => True
  | @Trace.step _ _ _ state _ tree bounds rest, slots =>
      let depth := stepDepth n scratch state tree bounds
      let collapsed := collapseTrees scratch depth state.stack state.prev
      ReadTrace slots depth state.stack ∧ ReadThrough rest (pushCell slots collapsed depth)

theorem follow_trace {n scratch : Nat} {start finish : TreeState T}
    (trace : Trace n scratch start finish) (slots : Slots T)
    (valid : start.Valid scratch) (initialized : Initialized slots start.stack) :
    ReadThrough trace slots ∧ Initialized (applyTrace trace slots) finish.stack := by
  induction trace generalizing slots with
  | done state => exact ⟨True.intro, initialized⟩
  | @step state next tree bounds rest ih =>
      let depth := stepDepth n scratch state tree bounds
      let collapsed := collapseTrees scratch depth state.stack state.prev
      have step := ordinary_slots scratch depth slots state tree valid initialized
      have hvalid := driverStep_valid n scratch tree state bounds valid
      have remaining := ih (pushCell slots collapsed depth) hvalid step.2.1
      exact ⟨⟨step.1, remaining.1⟩, remaining.2⟩

theorem discovery_and_root (key : T → K) (smallElement eager : Bool)
    (entries : List T) (scratch : Nat) (fits : entries.length < scaleBase) (positive : 0 < entries.length) :
    let discovery := discover key smallElement eager entries scratch fits initialTreeState entries
      (initial_head key entries scratch)
    let initial := List.replicate 66 (none : Option (TreeCell T))
    let ordinary := applyTrace discovery.trace initial
    let depth := RustDriftScheduler.rootDepth
    let collapsed := collapseTrees scratch depth discovery.finish.stack discovery.finish.prev
    ReadThrough discovery.trace initial ∧
      ReadTrace ordinary depth discovery.finish.stack ∧ collapsed.1.length = 1 ∧
      Initialized (pushCell ordinary collapsed depth) (finalStack scratch discovery.finish) := by
  dsimp only
  let result := discover key smallElement eager entries scratch fits initialTreeState entries
    (initial_head key entries scratch)
  let initial := List.replicate 66 (none : Option (TreeCell T))
  have completed := follow_trace result.trace initial (initialTreeState_valid scratch) initial_slots
  exact ⟨completed.1, final_slots scratch (applyTrace result.trace initial) result.finish
    (result.final_sentinel positive) completed.2⟩

end RegexRel.RustDriftStackRun
