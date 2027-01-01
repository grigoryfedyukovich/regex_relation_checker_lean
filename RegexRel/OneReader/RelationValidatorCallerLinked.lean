import RegexRel.OneReader.RelationValidatorCallerBinary
import RegexRel.OneReader.RelationValidatorCallerEmpty
import RegexRel.OneReader.RelationValidatorCallerRun
import RegexRel.OneReader.RelationValidatorModel

/-! At the actual relation caller's validation boundary, the independent
source validation and the pinned caller's public error or validated
report/drop order follow together. This does not assert the unreached
outer parser/build/search prefix. -/
namespace RegexRel.OneReader.RelationValidatorCaller

open RelationValidator (queryValue invokeBinary invokeEmpty okValue binaryExpected emptyExpected TimingWords)
open RustSearchMachine (ProductQuery Side)
open RustNfaArena (Nfa)
open TimedWorker (graphReserve)
open RustNfaBackend (BackendReport binaryTag)
open SourceRelation.Rendering (tagName)
open MatchValidatorService (ReplayChecks replay post)
open Validate (Report report times)
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

/-- Caller execution from the pinned binary bb48 entry, using both exact
source-forward graph packets and the witness in its actual report. -/
theorem binary_model_suffix {image : Array String} (gate : binaryTailCheck image = true)
    (checks : ReplayChecks image) (refreshGate : BaseReport.refreshCapture.check image = true)
    (typed : Refresh.admitted Refresh.text = true)
    (base : World) (e3 : TailE3 base) (s : Store) (q : ProductQuery)
    (left right : Nfa) (first : Side left) (second : Side right)
    (lb : left.states.length ≤ (graphReserve left).wordMax)
    (rb : right.states.length ≤ (graphReserve right).wordMax)
    (elapsed ef : Nat) (r : Report) (raw : BackendReport) (text : String) (old length : Val)
    (query : s 1 = queryValue q) (leftGraph : s 74 = BuilderEntry.encodeNfa left)
    (rightGraph : s 76 = BuilderEntry.encodeNfa right) (held : s 95 = report r (times r.timings))
    (present : r.witness = some (.str text,old,length))
    (sourceWitness : raw.witness = some text)
    (timing : TimingWords r elapsed) :
    ∃ a b vf fuel t,
      let tag := binaryTag q a b
      let result := binaryExpected r text a b (tag.map tagName) timing.updated old
      SourceRelation.Validation.validate (query:=.product q left right) (first,second) raw =
        (match tag with
        | none => .error text
        | some relation => .ok {raw with relation := some relation}) ∧
      invokeBinary image elapsed (s 95) (s 74) (s 76) q vf = some result ∧
      binaryPost s t result ∧
      ∀ k, runBinary image base elapsed vf ef (fuel+k) s = some t := by
  have validGate := (Bool.and_eq_true_iff.mp gate).2
  obtain ⟨a,b,vf,_,_,modeled,ran⟩ := RelationValidator.binary_model_present validGate checks refreshGate typed
    left right first second lb rb q elapsed r raw text old length present sourceWitness timing
  let result := binaryExpected r text a b ((binaryTag q a b).map tagName) timing.updated old
  have actual : invokeBinary image elapsed (s 95) (s 74) (s 76) q vf = some result := by
    simpa [held,leftGraph,rightGraph,result] using ran 0
  have body : Returns (install base image elapsed vf ef) binaryCode 48 s (fun t => binaryPost s t result) := by
    cases classified : (binaryTag q a b).map tagName with
    | none =>
      have called : invokeBinary image elapsed (s 95) (s 74) (s 76) q vf =
          some (RelationValidator.binaryError text a b,report r (times r.timings),.released) := by
        simpa [result,binaryExpected,classified] using actual
      apply post (binary_error_returns base image elapsed vf ef e3 s q _ _ _ query called)
      intro t h
      simp [binaryPost,result,binaryExpected,classified,RelationValidator.binaryError]
      tauto
    | some tag =>
      have called : invokeBinary image elapsed (s 95) (s 74) (s 76) q vf =
          some (okValue,report (RelationValidator.relabel r tag) timing.updated,.node "retired" [old]) := by
        simpa [result,binaryExpected,classified] using actual
      apply post (binary_success_returns base image elapsed vf ef e3 s q _ _ query called)
      intro t h
      simp [binaryPost,result,binaryExpected,classified,okValue]
      tauto
  obtain ⟨fuel,t,finished,caller⟩ := runBinary_returns gate body
  exact ⟨a,b,vf,fuel,t,modeled,actual,finished,caller⟩

theorem empty_model_suffix {image : Array String} (gate : emptyTailCheck image = true)
    (checks : ReplayChecks image) (refreshGate : BaseReport.refreshCapture.check image = true)
    (typed : Refresh.admitted Refresh.text = true)
    (base : World) (e3 : TailE3 base) (s : Store)
    (graph : Nfa) (profile : Side graph)
    (bound : graph.states.length ≤ (graphReserve graph).wordMax)
    (elapsed bf : Nat) (r : Report) (raw : BackendReport) (text : String) (old length : Val)
    (rawGraph : s 36 = BuilderEntry.encodeNfa graph) (held : s 54 = report r (times r.timings))
    (present : r.witness = some (.str text,old,length)) (sourceWitness : raw.witness = some text)
    (timing : TimingWords r elapsed) :
    ∃ hit vf fuel t,
      let result := emptyExpected r text hit timing.updated old
      SourceRelation.Validation.validate (query:=.single graph) profile raw =
        (if hit then .ok {raw with relation := some .accepted} else .error text) ∧
      invokeEmpty image elapsed (s 54) (s 36) vf = some result ∧ emptyPost s t result ∧
      ∀ k, runEmpty image base elapsed bf vf (fuel+k) s = some t := by
  have validGate := (Bool.and_eq_true_iff.mp gate).2
  obtain ⟨hit,vf,_,modeled,ran⟩ := RelationValidator.empty_model_present validGate checks refreshGate typed
    graph profile bound elapsed r raw text old length present sourceWitness timing
  let result := emptyExpected r text hit timing.updated old
  have actual : invokeEmpty image elapsed (s 54) (s 36) vf = some result := by
    simpa [held,rawGraph,result] using ran 0
  have body : Returns (install base image elapsed bf vf) emptyCode 25 s (fun t => emptyPost s t result) := by
    cases hit
    · have called : invokeEmpty image elapsed (s 54) (s 36) vf =
          some (RelationValidator.emptyError text,report r (times r.timings),.released) := actual
      apply post (empty_error_returns base image elapsed bf vf e3 s _ _ _ called)
      intro t h
      simp [emptyPost,result,emptyExpected,RelationValidator.emptyError]
      tauto
    · have called : invokeEmpty image elapsed (s 54) (s 36) vf =
          some (okValue,report (RelationValidator.relabel r "in_language") timing.updated,.node "retired" [old]) := actual
      apply post (empty_success_returns base image elapsed bf vf e3 s _ _ called)
      intro t h
      simp [emptyPost,result,emptyExpected,okValue]
      tauto
  obtain ⟨fuel,t,finished,caller⟩ := runEmpty_returns gate body
  exact ⟨hit,vf,fuel,t,modeled,actual,finished,caller⟩

theorem binary_model_bypass_suffix {image : Array String} (gate : binaryTailCheck image = true)
    (base : World) (e3 : TailE3 base) (s : Store) (q : ProductQuery)
    (left right : Nfa) (first : Side left) (second : Side right) (elapsed ef : Nat)
    (r : Report) (raw : BackendReport) (query : s 1 = queryValue q)
    (leftGraph : s 74 = BuilderEntry.encodeNfa left) (rightGraph : s 76 = BuilderEntry.encodeNfa right)
    (held : s 95 = report r (times r.timings)) (missing : r.witness = none)
    (sourceWitness : raw.witness = none) :
    SourceRelation.Validation.validate (query:=.product q left right) (first,second) raw = .ok raw ∧
      ∃ vf fuel t, binaryPost s t (okValue,report r (times r.timings),.released) ∧
        ∀ k, runBinary image base elapsed vf ef (fuel+k) s = some t := by
  obtain ⟨modeled,vf,ran⟩ := RelationValidator.binary_model_bypass (Bool.and_eq_true_iff.mp gate).2
    left right first second q elapsed r raw missing sourceWitness
  have actual : invokeBinary image elapsed (s 95) (s 74) (s 76) q vf =
      some (okValue,report r (times r.timings),.released) := by
    simpa [held,leftGraph,rightGraph] using ran 0
  have body := binary_success_returns base image elapsed vf ef e3 s q _ _ query actual
  have body' := post body (Q:=fun t => binaryPost s t (okValue,report r (times r.timings),.released))
    (fun t h => by simp [binaryPost,okValue]; tauto)
  obtain ⟨fuel,t,finished,caller⟩ := runBinary_returns gate body'
  exact ⟨modeled,vf,fuel,t,finished,caller⟩

theorem empty_model_bypass_suffix {image : Array String} (gate : emptyTailCheck image = true)
    (base : World) (e3 : TailE3 base) (s : Store)
    (graph : Nfa) (profile : Side graph) (elapsed bf : Nat)
    (r : Report) (raw : BackendReport) (rawGraph : s 36 = BuilderEntry.encodeNfa graph)
    (held : s 54 = report r (times r.timings)) (missing : r.witness = none)
    (sourceWitness : raw.witness = none) :
    SourceRelation.Validation.validate (query:=.single graph) profile raw = .ok raw ∧
      ∃ vf fuel t, emptyPost s t (okValue,report r (times r.timings),.released) ∧
        ∀ k, runEmpty image base elapsed bf vf (fuel+k) s = some t := by
  obtain ⟨modeled,vf,ran⟩ := RelationValidator.empty_model_bypass (Bool.and_eq_true_iff.mp gate).2
    graph profile elapsed r raw missing sourceWitness
  have actual : invokeEmpty image elapsed (s 54) (s 36) vf =
      some (okValue,report r (times r.timings),.released) := by simpa [held,rawGraph] using ran 0
  have body := empty_success_returns base image elapsed bf vf e3 s _ _ actual
  have body' := post body (Q:=fun t => emptyPost s t (okValue,report r (times r.timings),.released))
    (fun t h => by simp [emptyPost,okValue]; tauto)
  obtain ⟨fuel,t,finished,caller⟩ := runEmpty_returns gate body'
  exact ⟨modeled,vf,fuel,t,finished,caller⟩

end RegexRel.OneReader.RelationValidatorCaller
