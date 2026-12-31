import RegexRel.OneReader.GroupSccNextRankLocal

namespace RegexRel.OneReader.ParserGroup
open RustParserStream
open RegexSourceLanguage (Policy)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

theorem sccDispatch_cursorActual (img : Array String) (lim : Nat) (schedule : SccBudgetSchedule)
    (input : String) (config : Val) (depth d b : Nat) (positive : 0 < depth)
    (known : SccCursorSchedule schedule d b) (facts : SccCursorFacts input config d b) :
    RepeatCursorActual input config (sccDispatch img lim schedule depth) ∧
    (∀ pos, pos ≤ input.toList.length → sccDispatch img lim schedule depth .offset (Owner input pos config) =
      some (.nat (currentOffset input pos),Owner input pos config)) := by
  refine ⟨?_,?_⟩
  · intro pos inside
    rw [sccCursorCall img lim schedule depth d b .peek _ (Or.inl rfl) positive known]
    rw [sccCursorCall img lim schedule depth d b .bump _ (Or.inr (Or.inl rfl)) positive known]
    exact facts.1 pos inside
  · intro pos inside
    rw [sccCursorCall img lim schedule depth d b .offset _ (Or.inr (Or.inr rfl)) positive known]
    exact facts.2 pos inside

/-- Construct one budget schedule for all phases/positions at the specified
depth. Every lower-depth actual callback is preserved. The only premise
not proved by the collector/repeat/rank theorems is the explicitly local
atom body theorem with its one direct alt edge, SccAtomWithAlt.
Choice selects natural budgets only; the evaluator obtains every value
by executing the captured instruction bodies. -/
theorem sccRanked_schedule {img : Array String} (gate : sccCheck img = true)
    (policy : Policy) (word : policy.wordMax = Decimal.maximum) (input : String) (config : Val)
    (atomWithAlt : SccAtomWithAlt img policy input config)
    (len : (charIndices input).length < Decimal.bound) (clen : input.toList.length < Decimal.bound)
    (bytes : input.utf8ByteSize < Decimal.bound)
    (d b : Nat) (cursorFacts : SccCursorFacts input config d b) (depth : Nat) :
    ∃ schedule, SccCursorSchedule schedule d b ∧
      SccRanked policy input config depth (sccDispatch img policy.maxRepeat schedule depth) := by
  induction depth with
  | zero =>
    refine ⟨fun _ _ _ => sccCursorBudget d b,fun _ _ _ => ⟨rfl,rfl⟩,?_⟩
    intro id pos inside rank fuel enough
    cases id <;> simp [sccRank] at rank
  | succ depth ih =>
    obtain ⟨old,known,ranked⟩ := ih
    by_cases positive : 0 < depth
    · let child := sccDispatch img policy.maxRepeat old depth
      obtain ⟨cursor,offset⟩ := sccDispatch_cursorActual img policy.maxRepeat old input config depth d b positive known cursorFacts
      have localExists : ∀ id pos, pos ≤ input.toList.length → sccRank input id pos ≤ depth+1 →
          ∃ budget, SccBudgetAt img policy input config child d b id pos budget :=
        sccBudget_local gate policy word input config atomWithAlt len clen bytes child depth d b ranked cursor offset
      let selected : Id → Nat → SccLocalBudget := fun id pos =>
        if h : pos ≤ input.toList.length ∧ sccRank input id pos ≤ depth+1 then
          Classical.choose (localExists id pos h.1 h.2)
        else sccCursorBudget d b
      have selectedFits : ∀ id pos, pos ≤ input.toList.length → sccRank input id pos ≤ depth+1 →
        SccBudgetAt img policy input config child d b id pos (selected id pos) := by
        intro id pos safe rank
        simp only [selected,dif_pos (And.intro safe rank)]
        exact Classical.choose_spec (localExists id pos safe rank)
      have selectedCursor : ∀ id pos, (selected id pos).cursorDepth = d ∧ (selected id pos).cursorBlocks = b := by
        intro id pos
        by_cases h : pos ≤ input.toList.length ∧ sccRank input id pos ≤ depth+1
        · exact ⟨(selectedFits id pos h.1 h.2).1,(selectedFits id pos h.1 h.2).2.1⟩
        · simp [selected,h,sccCursorBudget]
      let schedule : SccBudgetSchedule := fun k id owner =>
        if k ≤ depth then old k id owner else
          match readPos owner with
          | none => sccCursorBudget d b
          | some pos => selected id pos
      have scheduleKnown : SccCursorSchedule schedule d b := by
        intro k id owner
        by_cases h : k ≤ depth
        · simpa [schedule,h] using known k id owner
        · cases p : readPos owner with
          | none => simp [schedule,h,p,sccCursorBudget]
          | some pos => simpa [schedule,h,p] using selectedCursor id pos
      have childEq : sccDispatch img policy.maxRepeat schedule depth = child := by
        apply sccDispatch_scheduleEq
        intro k h id owner
        simp [schedule,h]
      refine ⟨schedule,scheduleKnown,?_⟩
      intro id pos inside rank fuel enough
      have own : readPos (Owner input pos config) = some pos := rfl
      have budgetEq : schedule (depth+1) id (Owner input pos config) = selected id pos := by
        simp [schedule,own,show ¬ depth+1 ≤ depth by omega]
      rw [sccDispatch_local,childEq,budgetEq]
      have ran := (selectedFits id pos inside rank).2.2
      exact (sccRefines_stable policy input config (sccFuel input pos) fuel id pos _ inside
        (by simp [sccFuel]) enough).mp ran
    · have zero : depth=0 := by omega
      subst depth
      refine ⟨old,known,?_⟩
      intro id pos inside rank fuel enough
      cases id <;> simp [sccRank] at rank
      all_goals exact True.intro

/-- Whole SCC through one checked actual dispatcher, conditional only
on the separately stated local atom layer. Covers arbitrary successful
or failing ASTs at all four phases, not merely the nested-spine family. -/
theorem sccRanked_checked {img : Array String} (gate : sccCheck img = true)
    (policy : Policy) (word : policy.wordMax = Decimal.maximum) (input : String) (config : Val)
    (atomWithAlt : SccAtomWithAlt img policy input config)
    (len : (charIndices input).length < Decimal.bound) (clen : input.toList.length < Decimal.bound)
    (bytes : input.utf8ByteSize < Decimal.bound) :
    ∃ schedule, ∀ id pos, pos ≤ input.toList.length →
      ∀ fuel, 6*(input.toList.length-pos)+3 ≤ fuel →
      SccSiteRefines policy input config fuel id pos
        (checkedScc img policy.maxRepeat schedule (4*input.toList.length+5) id (Owner input pos config)) := by
  obtain ⟨d,b,cursor⟩ := sccCursorFacts input config clen
  obtain ⟨schedule,known,ranked⟩ := sccRanked_schedule gate policy word input config atomWithAlt len clen bytes d b cursor (4*input.toList.length+5)
  refine ⟨schedule,?_⟩
  intro id pos inside fuel enough
  have rank : sccRank input id pos ≤ 4*input.toList.length+5 := by cases id <;> simp [sccRank] <;> omega
  simpa [checkedScc,gate] using ranked id pos inside rank fuel enough

end RegexRel.OneReader.ParserGroup
