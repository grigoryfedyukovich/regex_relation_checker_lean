import RegexRel.OneReader.RelationOutcomeCallerSourceInputs

namespace RegexRel.OneReader.RelationOutcomeCaller
open RustSearchMachine (ProductQuery Side)
open RustNfaArena (Nfa NfaWF)
open RustNfaBackend (BackendReport binaryTag)
open RegexAbsenceCertificate (Prepared)
open MatchJSON (Phases)
open MatchRelA4BaseReport (Runtime Value)
open MatchRelG3RawNfa (NativeConfig)
open ParserOuter (ConfigForm)
open RegexRel.SourceRelation.Checked
open RegexRel.SourceRelation.Rendering (tagName)
open RelationValidatorCaller (TailE3 binaryTailCheck binaryPost)
open MatchValidatorService (ReplayChecks)
open RelationValidator (binaryExpected okValue)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

/-- All three binary relation commands, starting at the actual report
constructor and continuing through compiled witness replay and owner drops. -/
theorem binary_present_at_report {img} (base : World) (e3 : TailE3 base) (r : Runtime) (enc : Value → Val)
    (s : Store) (kind : ProductQuery) (leftText rightText : String) (l right : Nfa) (sideL : Side l) (sideR : Side right)
    (out : BackendReport) (times : Phases) (cfg : NativeConfig) (form : ConfigForm)
    (lw : NfaWF (TimedWorker.graphReserve l) l) (rw : NfaWF (TimedWorker.graphReserve right) right)
    (lb : l.states.length ≤ (TimedWorker.graphReserve l).wordMax) (rb : right.states.length ≤ (TimedWorker.graphReserve right).wordMax)
    (gate : RelationOutcome.admitted img (.product kind l right) = true) (tailGate : binaryTailCheck img = true)
    (checks : ReplayChecks img) (refreshGate : BaseReport.refreshCapture.check img = true)
    (typed : Refresh.admitted Refresh.text = true)
    (inputs : ReportInputs r enc cfg out times) (live : LiveBinary s kind l right cfg form out times)
    (word : String) (decided : out.status = .decided) (present : out.witness = some word)
    (elapsed ef : Nat) (timingFit : Refresh.total times.parse times.build times.backend times.extract elapsed 0 < 2^128) :
    ∃ j a b vf fuel t,
      let x : RelationModel.Request := .pair kind leftText rightText
      let built : Prepared := ⟨.product kind l right,(sideL,sideR)⟩
      let v := validatorRecord x cfg.settings built out times
      let mid := binaryAfter s (Validate.report v (Validate.times v.timings),j)
      let timing := validatorTiming x cfg.settings built out times elapsed timingFit
      let tag := binaryTag kind a b
      let result := binaryExpected v word a b (tag.map tagName) timing.updated
        (.str (OutcomeReport.expected.initialRelation x out.relation))
      SourceRelation.Validation.validate (query:=.product kind l right) (sideL,sideR) out =
        (match tag with | none => .error word | some relation => .ok {out with relation := some relation}) ∧
      binaryPost mid t result ∧
      ∀ k, run (combined base img r enc elapsed vf ef) RelationValidatorCaller.binaryCode (fuel+1+k) 47 s = some t := by
  let built : Prepared := ⟨.product kind l right,(sideL,sideR)⟩
  let x : RelationModel.Request := .pair kind leftText rightText
  let v := validatorRecord x cfg.settings built out times
  obtain ⟨j,edge⟩ := binary_source_edge base r enc s kind leftText rightText l right sideL sideR
    out times cfg form lw rw gate inputs.metadata inputs.configFit inputs.runtime inputs.widths inputs.total
    live.query live.leftGraph live.rightGraph live.raw live.configRef live.config live.receiver live.owner live.parse live.build
  let mid := binaryAfter s (Validate.report v (Validate.times v.timings),j)
  have lgraph : mid 74 = BuilderEntry.encodeNfa l := by simp [mid,binaryAfter,live.leftGraph,Store.set,RelationValidatorCaller.reportJournal]
  have rgraph : mid 76 = BuilderEntry.encodeNfa right := by simp [mid,binaryAfter,live.rightGraph,Store.set,RelationValidatorCaller.reportJournal]
  have query : mid 1 = RelationValidator.queryValue kind := by simp [mid,binaryAfter,live.query,Store.set,RelationValidatorCaller.reportJournal]
  have held : mid 95 = Validate.report v (Validate.times v.timings) := by simp [mid,binaryAfter,Store.set]
  have seen : v.witness = some (.str word,.str (OutcomeReport.expected.initialRelation x out.relation),.nat word.length) :=
    validatorWitness_present x cfg.settings built out times word decided present
  obtain ⟨a,b,vf,fuel,t,modeled,_,post,ran⟩ := RelationValidatorCaller.binary_model_suffix tailGate checks refreshGate typed
    (install base img r enc) (tailE3 e3 img r enc) mid kind l right sideL sideR lb rb elapsed ef v out word
    (.str (OutcomeReport.expected.initialRelation x out.relation)) (.nat word.length)
    query lgraph rgraph held seen present (validatorTiming x cfg.settings built out times elapsed timingFit)
  exact ⟨j,a,b,vf,fuel,t,modeled,post,binary_extend tailGate edge ran⟩

theorem binary_absent_at_report {img} (base : World) (e3 : TailE3 base) (r : Runtime) (enc : Value → Val)
    (s : Store) (kind : ProductQuery) (leftText rightText : String) (l right : Nfa) (sideL : Side l) (sideR : Side right)
    (out : BackendReport) (times : Phases) (cfg : NativeConfig) (form : ConfigForm)
    (lw : NfaWF (TimedWorker.graphReserve l) l) (rw : NfaWF (TimedWorker.graphReserve right) right)
    (gate : RelationOutcome.admitted img (.product kind l right) = true) (tailGate : binaryTailCheck img = true)
    (inputs : ReportInputs r enc cfg out times) (live : LiveBinary s kind l right cfg form out times)
    (missing : out.witness = none) (elapsed ef : Nat) :
    ∃ j vf fuel t,
      let v := validatorRecord (.pair kind leftText rightText) cfg.settings (⟨.product kind l right,(sideL,sideR)⟩ : Prepared) out times
      let mid := binaryAfter s (Validate.report v (Validate.times v.timings),j)
      SourceRelation.Validation.validate (query:=.product kind l right) (sideL,sideR) out = .ok out ∧
      binaryPost mid t (okValue,Validate.report v (Validate.times v.timings),.released) ∧
      ∀ k, run (combined base img r enc elapsed vf ef) RelationValidatorCaller.binaryCode (fuel+1+k) 47 s = some t := by
  let built : Prepared := ⟨.product kind l right,(sideL,sideR)⟩
  let v := validatorRecord (.pair kind leftText rightText) cfg.settings built out times
  obtain ⟨j,edge⟩ := binary_source_edge base r enc s kind leftText rightText l right sideL sideR
    out times cfg form lw rw gate inputs.metadata inputs.configFit inputs.runtime inputs.widths inputs.total
    live.query live.leftGraph live.rightGraph live.raw live.configRef live.config live.receiver live.owner live.parse live.build
  let mid := binaryAfter s (Validate.report v (Validate.times v.timings),j)
  have lgraph : mid 74 = BuilderEntry.encodeNfa l := by simp [mid,binaryAfter,live.leftGraph,Store.set,RelationValidatorCaller.reportJournal]
  have rgraph : mid 76 = BuilderEntry.encodeNfa right := by simp [mid,binaryAfter,live.rightGraph,Store.set,RelationValidatorCaller.reportJournal]
  have query : mid 1 = RelationValidator.queryValue kind := by simp [mid,binaryAfter,live.query,Store.set,RelationValidatorCaller.reportJournal]
  have held : mid 95 = Validate.report v (Validate.times v.timings) := by simp [mid,binaryAfter,Store.set]
  have seen : v.witness = none := validatorWitness_absent _ _ _ _ _ (by simp [OutcomeReport.found,missing])
  obtain ⟨modeled,vf,fuel,t,post,ran⟩ := RelationValidatorCaller.binary_model_bypass_suffix tailGate
    (install base img r enc) (tailE3 e3 img r enc) mid kind l right sideL sideR elapsed ef v out query lgraph rgraph held seen missing
  exact ⟨j,vf,fuel,t,modeled,post,binary_extend tailGate edge ran⟩

end RegexRel.OneReader.RelationOutcomeCaller
