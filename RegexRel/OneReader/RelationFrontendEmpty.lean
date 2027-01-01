import RegexRel.OneReader.RelationFrontendEmptyPath

/-! The canonical funded Empty frontend reaches its own actual worker
boundary with the source-language graph and exact remaining Config.
It uses the same checked recursive parser/size/build bodies as Match,
with the real Empty caller's locals and clock sites. -/
namespace RegexRel.OneReader.RelationFrontend
open ParserOuter
open MatchRelG3RawNfa (NativeConfig)
open RustParserRecursive (Parsed)
open RustNfaArena (Nfa NfaWF interpret Resources)
open TimedWorker (graphReserve canonicalGraph)
open MatchSizeBuilderCalls (requiredRaw requiredRaw_exact builderRaw builderRaw_small
  checkedBudgetRaw checkedBudgetRaw_exact follow run_resume)
open SourceMatch.Size (required required_sound)
open SourceMatch.Trust
open RelationValidatorCaller (emptyCode emptyCapture emptyBody)
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def emptyPrefixCheck (image : Array String) : Bool :=
  emptyBody.check image && childCheck image

def runEmptyPrefix (image : Array String) (base : World) (cfg : NativeConfig) (form : ConfigForm)
    (p : FrontendPlan) (parse build : Nat) (s : Store) (pattern : String) (backend : Val) : Option Store := do
  guard (emptyPrefixCheck image)
  let code ← compile emptyCapture.text
  follow (world base image cfg form p parse build) code emptyPCs (initialEmpty s cfg form pattern backend)

theorem runEmptyPrefix_denied {image base cfg form p parse build s pattern backend}
    (bad : emptyPrefixCheck image = false) :
    runEmptyPrefix image base cfg form p parse build s pattern backend = none := by
  simp [runEmptyPrefix,guard,bad]

theorem operand_required {image : Array String} (gate : SizeRec.check image = true)
    (cfg : NativeConfig) (tree : Parsed) (extra n : Nat)
    (sized : required tree.expr cfg.cap.toNat = .ok n) :
    requiredRaw image (ParserGroup.modelValue tree.expr) cfg.cap.toNat (operandFuel tree extra).size =
      some (.node "Ok" [.nat n]) := by
  change requiredRaw image (ParserGroup.modelValue tree.expr) cfg.cap.toNat
    ((2*sizeOf tree.expr+1)+1) = _
  rw [requiredRaw_exact image tree.expr cfg.cap.toNat _ gate cfg.cap.toNat_lt (Nat.le_refl _),sized]
  rfl

theorem operand_builder {image : Array String} {cfg : NativeConfig} {pattern : String} {tree : Parsed}
    {n : Nat} (parsed : SourceMatch.Guarded.parse cfg pattern = .ok tree)
    (sized : required tree.expr cfg.cap.toNat = .ok n) (small : cfg.cap.toNat ≤ 2^20)
    (entryGate : BuilderEntry.check image = true) (builderGate : BuilderRecRepeat.repeatGate image = true)
    (extra : Nat) {g : Nfa} (built : SourceMatch.Build.run (ArenaPlan.reserve tree) tree = some g) :
    builderRaw image (ParserGroup.modelValue tree.expr)
      (operandFuel tree extra).body (operandFuel tree extra).repeatFuel
      (operandFuel tree extra).depth (operandFuel tree extra).entry = some (BuilderEntry.encodeNfa g) := by
  rw [operandFuel,builderRaw_small parsed sized small entryGate builderGate extra,built]
  rfl

theorem graph_size {cfg : NativeConfig} {tree : Parsed} {n : Nat} {g : Nfa}
    (sized : required tree.expr cfg.cap.toNat = .ok n) (reserve : graphReserve g = ArenaPlan.reserve tree) :
    g.states.length = n := by
  have count := congrArg Resources.stateSlots reserve
  exact count.trans (required_sound sized).1.symm

/-- Fully checked Empty frontend run. The downstream worker is not
assumed; the full fuel-run now reaches its actual dispatch boundary with
the correct live owners. -/
theorem canonicalEmptyPrefix {image : Array String} {cfg worker : NativeConfig}
    {pattern : String} {tree : Parsed} {n : Nat}
    (gate : emptyPrefixCheck image = true)
    (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (member : pattern ∈ texts) (parsed : SourceMatch.Guarded.parse cfg pattern = .ok tree)
    (sized : required tree.expr cfg.cap.toNat = .ok n)
    (base : World) (form : ConfigForm) (s : Store) (backend : Val)
    (extra parse build : Nat) (width : build < 2^128)
    (funded : SourceMatch.Guarded.remaining cfg build = some worker) :
    ∃ pb g t, ∃ wf : NfaWF (graphReserve g) g,
      let plan := emptyPlan pattern pb (operandFuel tree extra)
      let w := world base image cfg form plan parse build
      SourceMatch.Build.run (ArenaPlan.reserve tree) tree = some g ∧ g.states.length = n ∧
      (∀ word, word ∈ (interpret g wf).toMathlib.accepts ↔
        word ∈ RegexSourceLanguage.PatternLanguage cfg.policy pattern.toList) ∧
      EmptyReady s t pattern cfg form backend (ParserGroup.modelValue tree.expr)
        (BuilderEntry.encodeNfa g) (form.packet worker) n parse build ∧
      runEmptyPrefix image base cfg form plan parse build s pattern backend = some t ∧
      (∀ fuel, run w emptyCode (11+fuel) 0 (initialEmpty s cfg form pattern backend) =
        run w emptyCode fuel 22 t) ∧
      assignAll w t emptyCode[22].body = some (emptyWorkerBorrowed t (form.packet worker)) := by
  have checks := childChecks_of_check (Bool.and_eq_true_iff.mp gate).2
  obtain ⟨pb,hp⟩ := checkedReportParse_accepts checks.parser cfg form texts scope pattern member tree parsed
  obtain ⟨g,built,wf,reserve,language⟩ := canonicalGraph parsed sized scope.cap.2
  let fuel := operandFuel tree extra
  have hs := operand_required checks.size cfg tree extra n sized
  have hb := operand_builder parsed sized scope.cap.2 checks.builderEntry checks.builderBody extra built
  have hr := checkedBudgetRaw_exact checks.budget cfg form build width
  rw [funded] at hr
  change checkedBudgetRaw image cfg form (form.packet cfg) (.nat build) =
    some (some (form.packet worker)) at hr
  obtain ⟨t,reached,ready⟩ := empty_path base image cfg form s pattern backend
    (ParserGroup.modelValue tree.expr) (BuilderEntry.encodeNfa g) (form.packet worker) n parse build pb
    fuel hp hs hb hr
  have wfTight : NfaWF (graphReserve g) g := reserve.symm ▸ wf
  have count := graph_size sized reserve
  have compiled : compile emptyCapture.text = some emptyCode :=
    ReportHelpers.CheckedBody.compiled (Bool.and_eq_true_iff.mp gate).1
  refine ⟨pb,g,t,wfTight,built,count,language,ready,?_,?_,?_⟩
  · simp [runEmptyPrefix,guard,gate,compiled,reached,fuel]
  · intro f
    exact run_resume [1,2,5,12,13,15,17,18,19,21] 0 22 f reached
  · exact emptyWorkerBorrowed_exact _ _ _ ready.remaining

end RegexRel.OneReader.RelationFrontend
