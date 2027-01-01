import RegexRel.OneReader.RelationValidatorWorld
import RegexRel.SourceRelation.Validation
import RegexRel.SourceRelation.Rendering

/-! The pinned relation rechecks execute tight replay on the passed raw
graph packet. On well-formed source graphs this is precisely the existing
relation model's replay even when its certified profile reserves more
scratch slots. The timing total is derived, not a supplied result. -/
namespace RegexRel.OneReader.RelationValidator

open RustSearchMachine (ProductQuery Side)
open RustNfaArena (Nfa NfaWF)
open TimedWorker (graphReserve)
open RustSearchFound (RelationTag)
open SourceRelation.Rendering (tagName)
open MatchValidatorService (ReplayChecks replay refreshInput)
open Validate (Report times)
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem label_model (q : ProductQuery) (a b : Bool) :
    RelationClassifier.label q a b = (RustNfaBackend.binaryTag q a b).map tagName := by
  cases q <;> cases a <;> cases b <;> rfl

/-- Relate the graph-derived tight replay reservation to a pre-existing
source relation profile using the same language, not equating capacities. -/
theorem replayProfile_exact {image : Array String} (checks : ReplayChecks image)
    (g : Nfa) (profile : Side g) (wordBound : g.states.length ≤ (graphReserve g).wordMax)
    (text : String) :
    ∃ hit, replay image (BuilderEntry.encodeNfa g) text = some (.bool hit) ∧
      RustNfaStep.«matches» g profile.capacity (RustSearchWitness.decode text) = some hit := by
  have wf : NfaWF (graphReserve g) g :=
    ⟨⟨Nat.le_refl _,wordBound,Nat.le_refl _,profile.wellFormed.epsilonTargets,
      profile.wellFormed.labeledTargets,profile.wellFormed.labels⟩,
      profile.wellFormed.startValid,profile.wellFormed.acceptValid⟩
  obtain ⟨a,tight,correctA⟩ := RustNfaStep.matches_correct wf _ (Nat.le_refl _) (NfaBridge.word text)
  obtain ⟨b,reserved,correctB⟩ := RustNfaStep.matches_correct profile.wellFormed profile.capacity
    profile.reserved (RustSearchWitness.decode text)
  have same : a = b := Bool.eq_iff_iff.mpr (correctA.trans correctB.symm)
  subst b
  refine ⟨a,?_,reserved⟩
  rw [MatchValidatorService.replay_exact checks g wf text,tight]
  rfl

structure TimingWords (r : Report) (elapsed : Nat) : Type where
  parse : Nat
  build : Nat
  backend : Nat
  extract : Nat
  previous : Val
  rendering : Nat
  total : Val
  fields : r.timings = (.nat parse,.nat build,.nat backend,.nat extract,previous,.nat rendering,total)
  fit : Refresh.total parse build backend extract elapsed rendering < 2^128

def TimingWords.updated {r elapsed} (w : TimingWords r elapsed) : Val :=
  Refresh.timings w.parse w.build w.backend w.extract elapsed w.rendering
    (.nat (Refresh.total w.parse w.build w.backend w.extract elapsed w.rendering))

theorem timing_exact {image : Array String} {r : Report} {elapsed : Nat}
    (gate : BaseReport.refreshCapture.check image = true)
    (typed : Refresh.admitted Refresh.text = true) (w : TimingWords r elapsed) :
    BaseReport.refreshValue image (refreshInput r elapsed) = some w.updated := by
  have eq : refreshInput r elapsed =
      Refresh.timings w.parse w.build w.backend w.extract elapsed w.rendering w.total := by
    simp [refreshInput,w.fields,times,Refresh.timings]
  have lowering : Refresh.admitted BaseReport.refreshCapture.text = true := typed
  simp only [eq,BaseReport.refreshValue,gate,ite_true,Refresh.runTyped_eq lowering]
  change (Refresh.runBody _ (Refresh.entered BaseReport.scratch _)).map (· 17) = _
  have proj (world : World) := congrArg (Option.map Prod.snd) (Refresh.exact world BaseReport.scratch
    w.parse w.build w.backend w.extract elapsed w.rendering w.total (by rw [← Refresh.limit_eq]; exact w.fit))
  simp only [Option.map_map,Function.comp_def,Option.map_some,Prod.snd] at proj
  exact proj _

end RegexRel.OneReader.RelationValidator
