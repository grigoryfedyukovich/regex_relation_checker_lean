import RegexRel.OneReader.RelationOutcomeBinaryPrefix
import RegexRel.OneReader.RelationBaseQuery

namespace RegexRel.OneReader.RelationOutcome
open RelationOutcomeCapture MatchSizeBuilderCalls
open RustSearchMachine (Query ProductQuery)
open RustNfaArena (Nfa)
open MatchRelA4BaseReport (Runtime Value)
open MatchRelA4MatchReport (modelBase)
open MatchReport (RawResult)
open MatchJSON (Settings)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

private theorem bind_return_map (x : Option α) (f : α → β) :
    x.bind (fun a => some (f a)) = x.map f := by cases x <;> rfl

theorem admitted_parts {img task} (gate : admitted img task = true) :
    (selectedBody task).check img = true ∧ BaseReport.admitted img = true ∧
      ReportHelpers.witnessBody.check img = true ∧ ReportAssumptions.gate img = true ∧
        ReportBackendMetadata.Gates img := by
  simp only [admitted,Bool.and_eq_true,and_assoc] at gate
  exact ⟨gate.1,gate.2.1,gate.2.2.1,gate.2.2.2.1,ReportBackendMetadata.gates gate.2.2.2.2⟩

/-- Whole empty constructor invokes the original nested report body with
the independent Empty selection, witness and measured resource fields. -/
theorem exact_empty {img} (r : Runtime) (enc : Value → Val) (g : Nfa) (raw : RawResult)
    (cfg : Settings) (p b : Nat) (gate : admitted img (.single g) = true) :
    let q : Request := ⟨.single g,raw,cfg,p,b⟩
    invoke img r enc q = baseResult img r enc q := by
  let q : Request := ⟨.single g,raw,cfg,p,b⟩
  obtain ⟨body,_,wit,_,_⟩ := admitted_parts gate
  have bodyOk : emptyBody.check img = true := body
  obtain ⟨t,path,held⟩ := empty_prefix wit r enc g raw cfg p b
  change invoke img r enc q = _
  simp only [invoke,q,selectedBody,gate,guard,ite_true,emptyBody.compiled bodyOk,bind,pure,Option.bind_some]
  simp only [bind_return_map]
  change (run (world img r enc) emptyCode 13 0 (frame q BaseReport.scratch)).map (· 0) = baseResult img r enc q
  let fuel := 9 - (emptyPath raw.code).length
  have enough : 13 = (emptyPath raw.code).length+1+(fuel+3) := by
    cases h : raw.code <;> simp [fuel,emptyPath,h]
  rw [enough,run_resume (emptyPath raw.code) 0 10 (fuel+3) path]
  exact empty_tail r enc g raw cfg p b fuel t held

/-- Whole binary constructor handles all three product queries and every
backend status, invoking exactly the same checked nested BaseReport. -/
theorem exact_binary {img} (runtime : Runtime) (enc : Value → Val) (k : ProductQuery)
    (l r : Nfa) (raw : RawResult) (cfg : Settings) (p b : Nat)
    (gate : admitted img (.product k l r) = true) :
    let q : Request := ⟨.product k l r,raw,cfg,p,b⟩
    invoke img runtime enc q = baseResult img runtime enc q := by
  let q : Request := ⟨.product k l r,raw,cfg,p,b⟩
  obtain ⟨body,_,wit,_,_⟩ := admitted_parts gate
  have bodyOk : binaryBody.check img = true := body
  obtain ⟨t,path,held⟩ := binary_prefix wit runtime enc k l r raw cfg p b
  change invoke img runtime enc q = _
  simp only [invoke,q,selectedBody,gate,guard,ite_true,binaryBody.compiled bodyOk,bind,pure,Option.bind_some]
  simp only [bind_return_map]
  change (run (world img runtime enc) binaryCode 28 0 (frame q BaseReport.scratch)).map (· 0) =
    baseResult img runtime enc q
  let fuel := 23 - (binaryPath k raw.code).length
  have enough : 28 = (binaryPath k raw.code).length+1+(fuel+4) := by
    cases k <;> cases h : raw.code <;> simp [fuel,binaryPath,h]
  rw [enough,run_resume (binaryPath k raw.code) 0 24 (fuel+4) path]
  exact binary_tail runtime enc k l r raw cfg p b fuel t held

theorem exact_nested {img} (runtime : Runtime) (enc : Value → Val) (q : Request)
    (gate : admitted img q.task = true) :
    invoke img runtime enc q = baseResult img runtime enc q := by
  rcases q with ⟨task,raw,cfg,p,b⟩
  cases task
  · exact exact_empty runtime enc _ raw cfg p b gate
  · exact exact_binary runtime enc _ _ _ raw cfg p b gate

/-- All report fields, including the original query and actual right NFA
size, equal the typed model. Overflow refuses instead of constructing a
partial report. Both nested report bodies and witness are actually run. -/
theorem exact_model {img} (r : Runtime) (enc : Value → Val) (q : Request)
    (gate : admitted img q.task = true) (metaFits : ReportBackendMetadata.Fits r enc)
    (fit : ReportAssumptions.WordFit q.config) (runtime : ReportAssumptionsAdapter.RuntimeFits r enc q.config)
    (widths : BaseReport.WordInputs (baseInput q)) :
    invoke img r enc q =
      if (modelBase (baseInput q)).total < 2^128 then
        put (queryValue q.task)
          (BaseReport.encodeRecord r enc .«match» (sizes q.task).2 (modelBase (baseInput q))) [3]
      else none := by
  obtain ⟨_,base,_,assumptions,metadata⟩ := admitted_parts gate
  rw [exact_nested r enc q gate]
  exact RelationBaseQuery.actual_base_exact base assumptions metadata r enc metaFits q fit runtime widths

end RegexRel.OneReader.RelationOutcome
