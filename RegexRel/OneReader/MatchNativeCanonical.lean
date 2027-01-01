import RegexRel.OneReader.MatchCanonicalPublic
import RegexRel.OneReader.MatchMetadataFinalWorld
import RegexRel.OneReader.MatchFinalGate

namespace RegexRel.OneReader.MatchSizeBuilderCalls
open ParserOuter
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4BaseReport (Runtime Value invocationRuntime)
open MatchSource (Samples clock)
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

/-- Only two opaque payload shapes are used by the actual forward
AutomataBackend reports: absence of selection and the assumptions vector.
This is their conventional value encoding, not a runtime result callback. -/
def nativeOpaque : Value → Val
  | .absent => .node "None" []
  | .strings xs => .node "slice" (xs.map Val.str)
  | _ => .released

def nativeRuntime (cfg : NativeConfig) : Runtime :=
  invocationRuntime cfg.settings .automata .forward

def nativeMatchCheck (img : Array String) : Bool :=
  fullMatchCheck img && ReportBackendMetadata.gate img

/-- The actual public Match execution with a fully concrete forward
AutomataBackend metadata service and no arbitrary Runtime or encoder
parameter. All accepted body captures and required metadata captures
are checked at the public entry. -/
def runNativePlan (img : Array String) (samples : Samples) (cfg : NativeConfig)
    (form : ConfigForm) (parse build : Nat) (budget : PublicVMPlan) (s : Store)
    (pattern input : String) (fuel : Nat) : Option MatchCheckedEntry.Observation := do
  guard (nativeMatchCheck img)
  MatchCheckedEntry.runPublic img
    (metadataFinalWorld img samples budget.parser cfg form (nativeRuntime cfg) nativeOpaque parse build
      budget.sizeFuel budget.builderFuel budget.repeatFuel budget.depth budget.entryFuel
      budget.validationMs budget.validationFuel)
    s (.str pattern) (.str input) (form.packet cfg) fuel

theorem nativeMatch_bad_capture {img : Array String} (bad : nativeMatchCheck img = false)
    (samples : Samples) (cfg : NativeConfig) (form : ConfigForm) (parse build : Nat)
    (budget : PublicVMPlan) (s : Store) (pattern input : String) (fuel : Nat) :
    runNativePlan img samples cfg form parse build budget s pattern input fuel = none := by
  simp [runNativePlan,guard,bad]

/-- The single complete canonical value-level Match source theorem, with
explicit executable body admission and actual checked metadata methods.
No arbitrary parser, report metadata, graph, worker, or validator
callback is a premise. It retains the independent language theorem on
the funded path. This is not yet the strict source/physical-memory release
or a proof of all allocation requests. -/
theorem nativeCanonicalMatch {img : Array String} {cfg : NativeConfig}
    (gate : nativeMatchCheck img = true) (texts : List String)
    (scope : SourceMatch.Scope.Canonical cfg texts)
    (pattern input : String) (member : pattern ∈ texts) (subjectMember : input ∈ texts)
    (form : ConfigForm) (s : Store) (samples : Samples)
    (extra parse build validation : Nat) (width : ∀ i, parse+build+clock samples i+validation < 2^128) :
    ∃ budget fuel obs,
      PublicVMSpec img samples cfg (nativeRuntime cfg) nativeOpaque parse build validation s pattern input obs ∧
      ∀ k, runNativePlan img samples cfg form parse build budget s pattern input (fuel+k) = some obs := by
  have split : fullMatchCheck img = true ∧ ReportBackendMetadata.gate img = true := by
    simpa [nativeMatchCheck,Bool.and_eq_true] using gate
  have full := fullMatchGates_of_check split.1
  have metadata := ReportBackendMetadata.gates split.2
  have fit : ReportBackendMetadata.Fits (nativeRuntime cfg) nativeOpaque :=
    ReportBackendMetadata.native_fits cfg.settings nativeOpaque rfl
  have runtime := ReportAssumptionsAdapter.native_runtime_fit cfg.settings .automata .forward
    nativeOpaque (fun _ => rfl)
  obtain ⟨budget,fuel,obs,model,ran⟩ := canonicalPublicMatch full texts scope pattern input member subjectMember
    form s samples (nativeRuntime cfg) nativeOpaque runtime extra parse build validation width
  refine ⟨budget,fuel,obs,model,fun k => ?_⟩
  unfold runNativePlan
  rw [gate]
  change MatchCheckedEntry.runPublic img
    (metadataFinalWorld img samples budget.parser cfg form (nativeRuntime cfg) nativeOpaque parse build
      budget.sizeFuel budget.builderFuel budget.repeatFuel budget.depth budget.entryFuel
      budget.validationMs budget.validationFuel) s (.str pattern) (.str input) (form.packet cfg) (fuel+k) = some obs
  rw [metadataFinalWorld_same metadata fit]
  exact ran k

end RegexRel.OneReader.MatchSizeBuilderCalls
