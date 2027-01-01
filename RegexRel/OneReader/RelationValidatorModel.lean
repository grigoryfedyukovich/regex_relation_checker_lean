import RegexRel.OneReader.RelationValidatorModelBase
import RegexRel.OneReader.RelationValidatorExact

/-! Exact compiled relation rechecks meet the independent backend-report
validation model. All replay answers and timing values are derived from
the actual original graph packets, witness text and measured phases. -/
namespace RegexRel.OneReader.RelationValidator

open RustSearchMachine (ProductQuery Side Query)
open RustNfaArena (Nfa)
open TimedWorker (graphReserve)
open RustSearchFound (RelationTag)
open RustNfaBackend (BackendReport binaryTag)
open SourceRelation.Rendering (tagName)
open MatchValidatorService (ReplayChecks replay)
open Validate (Report report times)
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

/-- Binary validation of a present source witness replays both forward
graphs with the source-side profile. It cannot replace either operand or
reuse the search's witness tag. The independent model result and actual raw
error/validated report (including retirement and timings) are simultaneous. -/
theorem binary_model_present {image : Array String} (gate : binaryCheck image = true)
    (checks : ReplayChecks image) (refreshGate : BaseReport.refreshCapture.check image = true)
    (typed : Refresh.admitted Refresh.text = true)
    (left right : Nfa) (first : Side left) (second : Side right)
    (leftBound : left.states.length ≤ (graphReserve left).wordMax)
    (rightBound : right.states.length ≤ (graphReserve right).wordMax)
    (q : ProductQuery) (elapsed : Nat)
    (r : Report) (raw : BackendReport) (text : String) (old length : Val)
    (present : r.witness = some (.str text,old,length))
    (sourceWitness : raw.witness = some text)
    (timing : TimingWords r elapsed) :
    ∃ a b fuel,
      let tag := binaryTag q a b
      replay image (BuilderEntry.encodeNfa left) text = some (.bool a) ∧
      replay image (BuilderEntry.encodeNfa right) text = some (.bool b) ∧
      SourceRelation.Validation.validate (query:=.product q left right) (first,second) raw =
        (match tag with
        | none => .error text
        | some relation => .ok {raw with relation := some relation}) ∧
      ∀ k, invokeBinary image elapsed (report r (times r.timings))
        (BuilderEntry.encodeNfa left) (BuilderEntry.encodeNfa right) q (fuel+k) =
        some (binaryExpected r text a b (tag.map tagName) timing.updated old) := by
  obtain ⟨a,actualA,modelA⟩ := replayProfile_exact checks left first leftBound text
  obtain ⟨b,actualB,modelB⟩ := replayProfile_exact checks right second rightBound text
  have timingRan := timing_exact refreshGate typed timing
  obtain ⟨fuel,ran⟩ := invoke_binary_present gate elapsed r
    (BuilderEntry.encodeNfa left) (BuilderEntry.encodeNfa right) q text old length timing.updated
    a b present actualA actualB (fun _ => timingRan)
  refine ⟨a,b,fuel,actualA,actualB,?_,fun k => ?_⟩
  · simp [SourceRelation.Validation.validate,sourceWitness,RustNfaBackend.replayTag,modelA,modelB] <;> rfl
  · simpa [label_model] using ran k

theorem empty_model_present {image : Array String} (gate : emptyCheck image = true)
    (checks : ReplayChecks image) (refreshGate : BaseReport.refreshCapture.check image = true)
    (typed : Refresh.admitted Refresh.text = true)
    (graph : Nfa) (profile : Side graph) (bound : graph.states.length ≤ (graphReserve graph).wordMax)
    (elapsed : Nat) (r : Report) (raw : BackendReport) (text : String) (old length : Val)
    (present : r.witness = some (.str text,old,length)) (sourceWitness : raw.witness = some text)
    (timing : TimingWords r elapsed) :
    ∃ hit fuel,
      replay image (BuilderEntry.encodeNfa graph) text = some (.bool hit) ∧
      SourceRelation.Validation.validate (query:=.single graph) profile raw =
        (if hit then .ok {raw with relation := some .accepted} else .error text) ∧
      ∀ k, invokeEmpty image elapsed (report r (times r.timings)) (BuilderEntry.encodeNfa graph) (fuel+k) =
        some (emptyExpected r text hit timing.updated old) := by
  obtain ⟨hit,actual,model⟩ := replayProfile_exact checks graph profile bound text
  have timingRan := timing_exact refreshGate typed timing
  obtain ⟨fuel,ran⟩ := invoke_empty_present gate elapsed r (BuilderEntry.encodeNfa graph)
    text old length timing.updated hit present actual (fun _ => timingRan)
  refine ⟨hit,fuel,actual,?_,ran⟩
  cases hit <;> simp [SourceRelation.Validation.validate,sourceWitness,RustNfaBackend.replayTag,model]

/-- Witness absence is a genuine compiled bypass on both validator forms. -/
theorem binary_model_bypass {image : Array String} (gate : binaryCheck image = true)
    (left right : Nfa) (first : Side left) (second : Side right) (q : ProductQuery)
    (elapsed : Nat) (r : Report) (raw : BackendReport)
    (missing : r.witness = none) (sourceWitness : raw.witness = none) :
    SourceRelation.Validation.validate (query:=.product q left right) (first,second) raw = .ok raw ∧
      ∃ fuel, ∀ k, invokeBinary image elapsed (report r (times r.timings))
        (BuilderEntry.encodeNfa left) (BuilderEntry.encodeNfa right) q (fuel+k) =
        some (okValue,report r (times r.timings),.released) :=
  ⟨by simp [SourceRelation.Validation.validate,sourceWitness],
    invoke_binary_bypass gate elapsed r _ _ q missing⟩

theorem empty_model_bypass {image : Array String} (gate : emptyCheck image = true)
    (graph : Nfa) (profile : Side graph) (elapsed : Nat) (r : Report) (raw : BackendReport)
    (missing : r.witness = none) (sourceWitness : raw.witness = none) :
    SourceRelation.Validation.validate (query:=.single graph) profile raw = .ok raw ∧
      ∃ fuel, ∀ k, invokeEmpty image elapsed (report r (times r.timings))
        (BuilderEntry.encodeNfa graph) (fuel+k) =
        some (okValue,report r (times r.timings),.released) :=
  ⟨by simp [SourceRelation.Validation.validate,sourceWitness],invoke_empty_bypass gate elapsed r _ missing⟩

end RegexRel.OneReader.RelationValidator
