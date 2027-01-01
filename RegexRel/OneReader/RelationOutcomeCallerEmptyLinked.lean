import RegexRel.OneReader.RelationOutcomeCallerSourceInputs

namespace RegexRel.OneReader.RelationOutcomeCaller
open RustSearchMachine (Side)
open RustNfaArena (Nfa NfaWF)
open RustNfaBackend (BackendReport)
open RegexAbsenceCertificate (Prepared)
open MatchJSON (Phases)
open MatchRelA4BaseReport (Runtime Value)
open MatchRelG3RawNfa (NativeConfig)
open ParserOuter (ConfigForm)
open RegexRel.SourceRelation.Checked
open RelationValidatorCaller (TailE3 emptyTailCheck emptyPost)
open MatchValidatorService (ReplayChecks)
open RelationValidator (emptyExpected okValue)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

/-- Start at the actual Empty report call, not at a report or validator
callback. The real return and owner-drop journal follow from the same graph,
worker report and original config. -/
theorem empty_present_at_report {img} (base : World) (e3 : TailE3 base) (r : Runtime) (enc : Value → Val)
    (s : Store) (pattern : String) (g : Nfa) (side : Side g) (out : BackendReport) (times : Phases)
    (cfg : NativeConfig) (form : ConfigForm) (wf : NfaWF (TimedWorker.graphReserve g) g)
    (bound : g.states.length ≤ (TimedWorker.graphReserve g).wordMax)
    (gate : RelationOutcome.admitted img (.single g) = true) (tailGate : emptyTailCheck img = true)
    (checks : ReplayChecks img) (refreshGate : BaseReport.refreshCapture.check img = true)
    (typed : Refresh.admitted Refresh.text = true)
    (inputs : ReportInputs r enc cfg out times) (live : LiveEmpty s g cfg form out times)
    (word : String) (decided : out.status = .decided) (present : out.witness = some word)
    (elapsed bf : Nat) (timingFit : Refresh.total times.parse times.build times.backend times.extract elapsed 0 < 2^128) :
    ∃ j hit vf fuel t,
      let v := validatorRecord (.empty pattern) cfg.settings (⟨.single g,side⟩ : Prepared) out times
      let mid := emptyAfter s (Validate.report v (Validate.times v.timings),j)
      let timing := validatorTiming (.empty pattern) cfg.settings ⟨.single g,side⟩ out times elapsed timingFit
      let result := emptyExpected v word hit timing.updated (.str "in_language")
      SourceRelation.Validation.validate (query:=.single g) side out =
        (if hit then .ok {out with relation := some .accepted} else .error word) ∧
      emptyPost mid t result ∧
      ∀ k, run (combined base img r enc elapsed bf vf) RelationValidatorCaller.emptyCode (fuel+1+k) 24 s = some t := by
  let built : Prepared := ⟨.single g,side⟩
  let x : RelationModel.Request := .empty pattern
  let v := validatorRecord x cfg.settings built out times
  obtain ⟨j,edge⟩ := empty_source_edge base r enc s pattern g side out times cfg form wf gate
    inputs.metadata inputs.configFit inputs.runtime inputs.widths inputs.total
    live.graph live.raw live.configRef live.config live.receiver live.owner live.parse live.build
  let mid := emptyAfter s (Validate.report v (Validate.times v.timings),j)
  have graph : mid 36 = BuilderEntry.encodeNfa g := by simp [mid,emptyAfter,live.graph,Store.set,RelationValidatorCaller.reportJournal]
  have held : mid 54 = Validate.report v (Validate.times v.timings) := by simp [mid,emptyAfter,Store.set]
  have seen : v.witness = some (.str word,.str "in_language",.nat word.length) := by
    simpa [v,x,OutcomeReport.Code.initialRelation] using validatorWitness_present x cfg.settings built out times word decided present
  obtain ⟨hit,vf,fuel,t,modeled,_,post,ran⟩ := RelationValidatorCaller.empty_model_suffix tailGate checks refreshGate typed
    (install base img r enc) (tailE3 e3 img r enc) mid g side bound elapsed bf v out word (.str "in_language") (.nat word.length)
    graph held seen present (validatorTiming x cfg.settings built out times elapsed timingFit)
  exact ⟨j,hit,vf,fuel,t,modeled,post,empty_extend tailGate edge ran⟩

theorem empty_absent_at_report {img} (base : World) (e3 : TailE3 base) (r : Runtime) (enc : Value → Val)
    (s : Store) (pattern : String) (g : Nfa) (side : Side g) (out : BackendReport) (times : Phases)
    (cfg : NativeConfig) (form : ConfigForm) (wf : NfaWF (TimedWorker.graphReserve g) g)
    (gate : RelationOutcome.admitted img (.single g) = true) (tailGate : emptyTailCheck img = true)
    (inputs : ReportInputs r enc cfg out times) (live : LiveEmpty s g cfg form out times)
    (missing : out.witness = none) (elapsed bf : Nat) :
    ∃ j vf fuel t,
      let v := validatorRecord (.empty pattern) cfg.settings (⟨.single g,side⟩ : Prepared) out times
      let mid := emptyAfter s (Validate.report v (Validate.times v.timings),j)
      SourceRelation.Validation.validate (query:=.single g) side out = .ok out ∧
      emptyPost mid t (okValue,Validate.report v (Validate.times v.timings),.released) ∧
      ∀ k, run (combined base img r enc elapsed bf vf) RelationValidatorCaller.emptyCode (fuel+1+k) 24 s = some t := by
  let built : Prepared := ⟨.single g,side⟩
  let v := validatorRecord (.empty pattern) cfg.settings built out times
  obtain ⟨j,edge⟩ := empty_source_edge base r enc s pattern g side out times cfg form wf gate
    inputs.metadata inputs.configFit inputs.runtime inputs.widths inputs.total
    live.graph live.raw live.configRef live.config live.receiver live.owner live.parse live.build
  let mid := emptyAfter s (Validate.report v (Validate.times v.timings),j)
  have graph : mid 36 = BuilderEntry.encodeNfa g := by simp [mid,emptyAfter,live.graph,Store.set,RelationValidatorCaller.reportJournal]
  have held : mid 54 = Validate.report v (Validate.times v.timings) := by simp [mid,emptyAfter,Store.set]
  have seen : v.witness = none := validatorWitness_absent _ _ _ _ _ (by simp [OutcomeReport.found,missing])
  obtain ⟨modeled,vf,fuel,t,post,ran⟩ := RelationValidatorCaller.empty_model_bypass_suffix tailGate
    (install base img r enc) (tailE3 e3 img r enc) mid g side elapsed bf v out graph held seen missing
  exact ⟨j,vf,fuel,t,modeled,post,empty_extend tailGate edge ran⟩

end RegexRel.OneReader.RelationOutcomeCaller
