import RegexRel.OneReader.BuildRefusalSuffix

namespace RegexRel.OneReader.BuildRefusal
open BuildRefusalCapture
open MatchRelA4BaseReport (Runtime)
open MatchRelA4MatchReport (modelBase)
open BaseReport (OpaqueValue)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- Full pinned construction-refusal report including both actual drops,
base report's exact old model, and refusal on a timing addition overflow.
The body takes eight steps along every valid build-error branch. -/
theorem exact {img} (cap : gate img = true) (r : Runtime) (enc : OpaqueValue)
    (s : Store) (a : Input) (widths : BaseReport.WordInputs (baseArgs a)) :
    runRefusal img r enc s a =
      if (modelBase (baseArgs a)).total < 2^128 then
        (expectedValue r enc a).map (·,expectedLog r enc) else none := by
  have ready := cap
  simp only [gate,Bool.and_eq_true] at ready
  obtain ⟨⟨bodyOk,msgOk⟩,baseOk⟩ := ready
  unfold runRefusal
  rw [cap,refusalLowered bodyOk]
  simp only [guard,ite_true,Option.bind_some]
  change (run (world img r enc) refusalCode 8 0 (frame s a)).bind (fun t => some (t 0,t dropSlot)) = _
  have mapEq : ∀ v : Option Store, v.bind (fun t => some (t 0,t dropSlot)) = v.map (fun t => (t 0,t dropSlot)) := by
    intro v; cases v <;> rfl
  rw [mapEq]
  rw [prefixRun msgOk r enc s a 5]
  have base := baseAdvance baseOk r enc s a widths
  by_cases fits : (modelBase (baseArgs a)).total < 2^128
  · simp only [fits,ite_true] at base ⊢
    rw [runStep 4 rfl (by decide) base]
    exact suffixRun img r enc s a
  · simp only [fits,ite_false] at base ⊢
    rw [runStepNone 4 rfl (by decide) base]
    rfl

theorem accepted {img} (cap : gate img = true) (r : Runtime) (enc : OpaqueValue)
    (s : Store) (a : Input) (fits : (modelBase (baseArgs a)).total < 2^128) :
    runRefusal img r enc s a = some (shaped r enc a (.node "Some" [.str a.label]) (.node "None" []),
      expectedLog r enc) := by
  have sum : (modelBase (baseArgs a)).total = a.parseElapsed + a.buildElapsed := rfl
  have widths : BaseReport.WordInputs (baseArgs a) := by
    rw [sum] at fits
    change a.parseElapsed < 2^128 ∧ a.buildElapsed < 2^128 ∧ 0 < 2^128 ∧ 0 < 2^128
    exact ⟨by omega,by omega,by decide,by decide⟩
  rw [exact cap r enc s a widths,if_pos fits,expectedShaped]; rfl

/-- The returned value is the existing model record, with its locally
written input and an absent orientation selection. This is a record
encoding law, not an assumed result of the checked body. -/
theorem old_record_encoding (r : Runtime) (enc : OpaqueValue) (a : Input)
    (absent : enc .absent = .node "None" []) :
    expectedValue r enc a = some (BaseReport.encodeRecord {r with selection := .absent}
      enc .match a.right (record a)) := by
  rw [expectedShaped]
  change some (shaped r enc a (.node "Some" [.str a.label]) (.node "None" [])) =
    some (shaped r enc a (.node "Some" [.str a.label]) (enc .absent))
  rw [absent]

theorem accepted_record {img} (cap : gate img = true) (r : Runtime) (enc : OpaqueValue)
    (s : Store) (a : Input) (fits : (modelBase (baseArgs a)).total < 2^128)
    (absent : enc .absent = .node "None" []) :
    runRefusal img r enc s a = some (BaseReport.encodeRecord {r with selection := .absent}
      enc .match a.right (record a),expectedLog r enc) := by
  rw [accepted cap r enc s a fits]
  have eq := (expectedShaped r enc a).symm.trans (old_record_encoding r enc a absent)
  exact congrArg (fun v => v.map (·,expectedLog r enc)) eq

end RegexRel.OneReader.BuildRefusal
