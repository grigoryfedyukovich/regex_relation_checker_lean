import RegexRel.OneReader.RelocateScc
import RegexRel.OneReader.RelocateCursorTrace

/-! Choose local budgets with the older ranked parser proof. At each depth
the child uses the same schedule as all previous depths. Successful cursor
calls have uniform budgets over the whole bounded input. -/
namespace RegexRel.OneReader.Relocate
open RegexSourceLanguage (Policy)
open RustParserStream
open ParserGroup (Id Owner execute fixed sccRank sccFuel sccLocalRun sccSite sccCheck
  sccCursorBudget sccTestBudget sccAtom SccModelCall SccLocalBudget SccCursorFacts SccRanked SccSiteRefines SccAtomWithAlt RepeatCursorActual)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def TokenCursorSchedule (schedule : TokenSchedule) (d b : Nat) : Prop :=
  ∀ level id pos, (schedule level id pos).cursorDepth = d ∧ (schedule level id pos).cursorBlocks = b

structure TokenSccSchedule (img : Array String) (policy : Policy) (input : String) (cfg : Val)
    (depth : Nat) (schedule : TokenSchedule) : Prop where
  cursor : ∃ d b, TokenCursorSchedule schedule d b ∧ SccCursorFacts input token d b
  ranked : ∀ level, level ≤ depth →
    SccRanked policy input token level (tokenDispatch img policy.maxRepeat input cfg schedule level)

theorem tokenDispatch_cursor {img : Array String} {limit : Nat} {input : String} {cfg : Val}
    {schedule : TokenSchedule} {level d b : Nat} {id : Id} {pos : Nat}
    (cursor : CursorBody id) (positive : 0 < level) (inside : pos ≤ input.toList.length)
    (known : TokenCursorSchedule schedule d b) :
    tokenDispatch img limit input cfg schedule level id (Owner input pos token) =
      execute fixed {} b d id (Owner input pos token) := by
  cases level with
  | zero => omega
  | succ level =>
    have rank : sccRank input id pos ≤ level+1 := by
      rcases cursor with rfl | rfl | rfl <;> simp [sccRank]
    obtain ⟨hd,hb⟩ := known (level+1) id pos
    rw [tokenDispatch_at inside rank]
    rcases cursor with rfl | rfl | rfl <;> simp [tokenLocalRun,sccLocalRun,hd,hb]

theorem tokenDispatch_cursorActual {img : Array String} {limit : Nat} {input : String} {cfg : Val}
    {schedule : TokenSchedule} {level d b : Nat} (positive : 0 < level)
    (known : TokenCursorSchedule schedule d b) (facts : SccCursorFacts input token d b) :
    RepeatCursorActual input token (tokenDispatch img limit input cfg schedule level) ∧
    (∀ pos, pos ≤ input.toList.length →
      tokenDispatch img limit input cfg schedule level .offset (Owner input pos token) =
        some (.nat (currentOffset input pos),Owner input pos token)) := by
  constructor
  · intro pos inside
    rw [tokenDispatch_cursor (Or.inl rfl) positive inside known,
      tokenDispatch_cursor (Or.inr (Or.inr rfl)) positive inside known]
    exact facts.1 pos inside
  · intro pos inside
    rw [tokenDispatch_cursor (Or.inr (Or.inl rfl)) positive inside known]
    exact facts.2 pos inside

def TokenBudgetAt (img : Array String) (policy : Policy) (input : String) (cfg : Val)
    (child : Invoke) (d b : Nat) (id : Id) (pos : Nat) (budget : SccLocalBudget) : Prop :=
  budget.cursorDepth = d ∧ budget.cursorBlocks = b ∧
    SccSiteRefines policy input token (sccFuel input pos) id pos
      (tokenLocalRun img policy.maxRepeat input cfg child budget id pos)

private theorem tokenBrace_ready {img : Array String} (gate : Brace.syntaxCheck img = true)
    (policy : Policy) (word : policy.wordMax = Decimal.maximum) (input : String) (pos : Nat)
    (len : (charIndices input).length < Decimal.bound) (clen : input.toList.length < Decimal.bound)
    (bytes : input.utf8ByteSize < Decimal.bound) :
    ∃ nf bf, ParserGroup.RepeatBraceActual policy input token pos (tokenBrace img policy.maxRepeat input nf bf) ∧
      ParserGroup.CanonicalBrace input token pos (tokenBrace img policy.maxRepeat input nf bf) := by
  obtain ⟨nf,bf,ordinary,canonical⟩ := ParserGroup.repeatBraceWithOwner gate policy word input pos token len clen bytes
  have opening (off : Nat) (look : peek input pos = some ⟨off,'{'⟩) :
      tokenBrace img policy.maxRepeat input nf bf (Owner input pos token) =
        ParserGroup.checkedBraceCallback img policy.maxRepeat nf bf (Owner input pos token) :=
    tokenBrace_at (bump_success input pos ⟨off,'{'⟩ look).2.1
  refine ⟨nf,bf,⟨?_,?_⟩,?_⟩
  · intro off value look model
    rw [opening off look]
    exact ordinary.1 off value look model
  · intro off error look model
    simp only [opening off look]
    exact ordinary.2 off error look model
  · intro off look
    simp only [opening off look]
    exact canonical off look

/-- Atom receives the actual configuration and an adapted alt callback. For
the other rows the original local budget theorem applies to the token owner. -/
theorem tokenBudget_local {img : Array String} (gate : sccCheck img = true)
    (policy : Policy) (word : policy.wordMax = Decimal.maximum) (input : String) (cfg : Val)
    (atomWithAlt : SccAtomWithAlt img policy input cfg) (len : (charIndices input).length < Decimal.bound)
    (clen : input.toList.length < Decimal.bound) (bytes : input.utf8ByteSize < Decimal.bound)
    (child : Invoke) (depth d b : Nat) (ranked : SccRanked policy input token depth child)
    (cursor : RepeatCursorActual input token child)
    (offset : ∀ pos, pos ≤ input.toList.length →
      child .offset (Owner input pos token) = some (.nat (currentOffset input pos),Owner input pos token))
    (id : Id) (pos : Nat) (inside : pos ≤ input.toList.length) (rank : sccRank input id pos ≤ depth+1) :
    ∃ budget, TokenBudgetAt img policy input cfg child d b id pos budget := by
  by_cases which : id = .atom
  · subst id
    obtain ⟨clip,classFuel,blocks,actual⟩ := atomWithAlt (realChild input cfg child) pos
      (sccFuel input pos) inside le_rfl (fun fuel bound enough => realChild_modelCall.mpr
        (ParserGroup.sccRanked_altChild policy input token child depth pos ranked rank fuel bound enough))
    let budget := {sccCursorBudget d b with atomClip := clip, atomClass := classFuel, atomBlocks := blocks}
    refine ⟨budget,rfl,rfl,?_⟩
    change SccModelCall input token ((ParserSites.layer policy input (sccFuel input pos)).leaf pos)
      (sccRebaseResult input cfg token (sccAtom img budget (realChild input cfg child) (Owner input pos cfg)))
    have same : sccAtom img budget (realChild input cfg child) (Owner input pos cfg) =
        sccAtom img {sccTestBudget with atomClip := clip, atomClass := classFuel, atomBlocks := blocks}
          (realChild input cfg child) (Owner input pos cfg) := rfl
    rw [same]
    exact sccRebaseResult_modelCall.mpr actual
  · by_cases repeated : id = .repeat
    · subst id
      have checks := gate
      simp only [sccCheck,Bool.and_eq_true] at checks
      let fuel := sccFuel input pos
      obtain ⟨nf,bf,blocks,value,final,bounded,model,ran⟩ :=
        ParserGroup.repeatLayer_boundedChecked_using checks.1.1.2 child policy input token fuel pos
          (ParserGroup.sccRanked_atom policy input token child depth fuel pos ranked inside rank (by simp [fuel,sccFuel]))
          cursor inside bytes (tokenBrace img policy.maxRepeat input)
          (fun at_ => tokenBrace_ready checks.1.2 policy word input at_ len clen bytes)
      have run := ran 0
      rw [Nat.add_zero] at run
      refine ⟨{sccCursorBudget d b with braceNumber := nf, braceBlocks := bf, repeatBlocks := blocks},rfl,rfl,?_⟩
      change SccModelCall input token (sccSite policy input fuel .repeat pos)
        (ParserGroup.checkedRepeat img child (tokenBrace img policy.maxRepeat input nf bf) blocks (Owner input pos token))
      rw [run]
      cases h : ParserGroup.layerRepeat policy input fuel pos with
      | error f =>
        obtain ⟨stop,safe,own⟩ := bounded
        simp [ParserGroup.modelRepeatedAnswer,h] at model
        simp only [sccSite,h,Except.map,SccModelCall]
        exact ⟨stop,safe,by simp [model,own]⟩
      | ok pair =>
        rcases pair with ⟨body,next⟩
        simpa [sccSite,SccModelCall,h,Except.map,ParserGroup.modelRepeatedAnswer] using
          (show ParserGroup.modelRepeatedAnswer input token (.ok (body,next)) value final by simpa [h] using model)
    · obtain ⟨budget,hd,hb,actual⟩ := ParserGroup.sccBudget_local_on gate policy word input token
        len clen bytes child depth d b ranked cursor offset id pos inside rank (fun form => (which form).elim)
      exact ⟨budget,hd,hb,by simpa [tokenLocalRun,which,repeated] using actual⟩

/-- For a chosen recursion limit, retain correctness at every lower depth as
well as at the top. A schedule entry contains only natural execution budgets. -/
theorem tokenRanked_schedule {img : Array String} (gate : sccCheck img = true)
    (policy : Policy) (word : policy.wordMax = Decimal.maximum) (input : String) (cfg : Val)
    (atomWithAlt : SccAtomWithAlt img policy input cfg) (len : (charIndices input).length < Decimal.bound)
    (clen : input.toList.length < Decimal.bound) (bytes : input.utf8ByteSize < Decimal.bound)
    (d b : Nat) (cursorFacts : SccCursorFacts input token d b) (depth : Nat) :
    ∃ schedule, TokenCursorSchedule schedule d b ∧ ∀ level, level ≤ depth →
      SccRanked policy input token level (tokenDispatch img policy.maxRepeat input cfg schedule level) := by
  induction depth with
  | zero =>
    refine ⟨fun _ _ _ => sccCursorBudget d b,fun _ _ _ => ⟨rfl,rfl⟩,?_⟩
    intro level lower id pos _ rank
    have : level = 0 := by omega
    subst level
    cases id <;> simp [sccRank] at rank
  | succ depth ih =>
    obtain ⟨old,known,ranked⟩ := ih
    let child := tokenDispatch img policy.maxRepeat input cfg old depth
    have localExists (id pos) (safe : pos ≤ input.toList.length) (rank : sccRank input id pos ≤ depth+1) :
        ∃ budget, TokenBudgetAt img policy input cfg child d b id pos budget := by
      by_cases positive : 0 < depth
      · obtain ⟨cursor,offset⟩ := tokenDispatch_cursorActual positive known cursorFacts
        exact tokenBudget_local gate policy word input cfg atomWithAlt len clen bytes child depth d b
          (ranked depth le_rfl) cursor offset id pos safe rank
      · refine ⟨sccCursorBudget d b,rfl,rfl,?_⟩
        cases id <;> simp only [sccRank] at rank <;> first | omega | exact True.intro
    let selected : Id → Nat → SccLocalBudget := fun id pos =>
      if h : pos ≤ input.toList.length ∧ sccRank input id pos ≤ depth+1 then
        Classical.choose (localExists id pos h.1 h.2)
      else sccCursorBudget d b
    have chosen (id pos) (h : pos ≤ input.toList.length ∧ sccRank input id pos ≤ depth+1) :
        TokenBudgetAt img policy input cfg child d b id pos (selected id pos) := by
      simpa only [selected,dite_eq_left h] using Classical.choose_spec (localExists id pos h.1 h.2)
    let schedule : TokenSchedule := fun level id pos =>
      if level ≤ depth then old level id pos else selected id pos
    have previous (level) (lower : level ≤ depth) :
        tokenDispatch img policy.maxRepeat input cfg schedule level =
          tokenDispatch img policy.maxRepeat input cfg old level :=
      tokenDispatch_scheduleEq (fun k le id pos => by simp [schedule,le_trans le lower])
    refine ⟨schedule,?_,?_⟩
    · intro level id pos
      by_cases lower : level ≤ depth
      · simpa [schedule,lower] using known level id pos
      · by_cases h : pos ≤ input.toList.length ∧ sccRank input id pos ≤ depth+1
        · have good := chosen id pos h
          simpa only [schedule,ite_eq_right lower] using And.intro good.1 good.2.1
        · simp [schedule,lower,selected,h,sccCursorBudget]
    · intro level lower
      by_cases already : level ≤ depth
      · rw [previous level already]
        exact ranked level already
      · have atTop : level = depth+1 := by omega
        subst level
        intro id pos inside rank fuel enough
        have fromTop : schedule (depth+1) id pos = selected id pos := by simp [schedule]
        rw [tokenDispatch_at inside rank,previous depth le_rfl,fromTop]
        exact (ParserGroup.sccRefines_stable policy input token (sccFuel input pos) fuel id pos _
          inside (by simp [sccFuel]) enough).mp (chosen id pos ⟨inside,rank⟩).2.2

theorem tokenSccSchedule_exists {img : Array String} (gate : sccCheck img = true)
    (policy : Policy) (word : policy.wordMax = Decimal.maximum) (input : String) (cfg : Val)
    (atomWithAlt : SccAtomWithAlt img policy input cfg) (len : (charIndices input).length < Decimal.bound)
    (clen : input.toList.length < Decimal.bound) (bytes : input.utf8ByteSize < Decimal.bound)
    (depth : Nat) : ∃ schedule, TokenSccSchedule img policy input cfg depth schedule := by
  obtain ⟨d,b,cursors⟩ := ParserGroup.sccCursorFacts input token clen
  obtain ⟨schedule,known,ranked⟩ :=
    tokenRanked_schedule gate policy word input cfg atomWithAlt len clen bytes d b cursors depth
  exact ⟨schedule,⟨d,b,known,cursors⟩,ranked⟩

/-- Reattaching the actual configuration gives the original canonical
success and rejection contracts at all four recursive parser phases. -/
theorem TokenSccSchedule.canonical {img : Array String} {policy : Policy} {input : String}
    {cfg : Val} {schedule : TokenSchedule} {depth level pos fuel : Nat} {id : Id}
    (known : TokenSccSchedule img policy input cfg depth schedule) (lower : level ≤ depth)
    (inside : pos ≤ input.toList.length) (rank : sccRank input id pos ≤ level)
    (enough : 6*(input.toList.length-pos)+3 ≤ fuel) :
    SccSiteRefines policy input cfg fuel id pos
      (realChild input cfg (tokenDispatch img policy.maxRepeat input cfg schedule level)
        id (Owner input pos cfg)) := by
  have result := known.ranked level lower id pos inside rank fuel enough
  cases id <;> first | exact True.intro | exact realChild_modelCall.mpr result

end RegexRel.OneReader.Relocate
