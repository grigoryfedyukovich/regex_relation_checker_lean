import RegexRel.OneReader.ClosedFive
import RegexRel.OneReader.ValueMatchDecisionSpec

/-! The canonical source theorem supplies the public execution and the old
resource-relative decision. Forward child realization remains a separate
obligation on that exact world. -/
namespace RegexRel.OneReader.ClosedRegistry
open MatchSizeBuilderCalls ParserOuter
open MatchRelG3RawNfa (NativeConfig)
open MatchSource (clock)
set_option maxRecDepth 26000
set_option maxHeartbeats 8000000

def matchReference (img : Array String) (cfg : NativeConfig) (form : ConfigForm)
    (time : SourceMatch.Public.Time) (budget : PublicVMPlan) :=
  metadataStrictFinalWorld img time.worker budget.parser cfg form (nativeRuntime cfg) nativeOpaque
    time.measured.parsingMs time.measured.buildMs budget.sizeFuel budget.builderFuel budget.repeatFuel
    budget.depth budget.entryFuel budget.validationMs budget.validationFuel

theorem canonical_match {img : Array String} {cfg : NativeConfig}
    (pin cli candidate : Array String)
    (checked : ClosedImage.checkedPair pin cli img candidate = true)
    (gate : nativeStrictMatchCheck img = true) (typed : Portal.membership.checked img = true)
    (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (pattern input : String) (member : pattern ∈ texts) (subjectMember : input ∈ texts)
    (form : ConfigForm) (s : Store) (time : SourceMatch.Public.Time)
    (extra : Nat) (width : ∀ i, time.measured.parsingMs + time.measured.buildMs +
      clock time.worker i + time.measured.validationMs < 2^128) :
    ∃ budget fuel obs,
      PublicVMSpec img time.worker cfg (nativeRuntime cfg) nativeOpaque time.measured.parsingMs
        time.measured.buildMs time.measured.validationMs s pattern input obs ∧
      ValueMatchDecision cfg pattern input time obs ∧
      ∀ (k d : Nat) (services : Services),
        let a := Invocation.membership ⟨pin,img,fuel+k,services,none⟩ d s pattern input (form.packet cfg)
        let w := matchReference img cfg form time budget
        a.accept cli candidate = true ∧
        (a.completeOnChildren w → a.Agrees w MatchCheckedEntry.observe obs) := by
  obtain ⟨budget,fuel,obs,spec,ran⟩ := nativeStrictCanonicalMatch gate texts scope pattern input
    member subjectMember form s time.worker extra time.measured.parsingMs time.measured.buildMs
    time.measured.validationMs width
  have full := fullMatchGates_of_check (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp gate).1).1
  refine ⟨budget,fuel,obs,spec,publicVM_oldAnswer time scope.cap.2 width spec,?_⟩
  intro k d services
  refine ⟨Bool.and_eq_true_iff.mpr ⟨checked,typed⟩,?_⟩
  intro children
  have success := ran k
  unfold runNativeStrictPlan at success
  rw [gate] at success
  exact Invocation.match_public (matchReference img cfg form time budget)
    ⟨pin,img,fuel+k,services,none⟩ d s (form.packet cfg) pattern input
    full.caller full.promoted typed children success

end RegexRel.OneReader.ClosedRegistry
