import RegexRel.OneReader.GroupSccNextDispatcher
import RegexRel.OneReader.GroupSccNextSiteStable
import RegexRel.OneReader.ParserAtomNextGroupWhole
import RegexRel.OneReader.GroupSccInduction

namespace RegexRel.OneReader.ParserGroup
open RustParserStream
open RegexSourceLanguage (Policy)
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

/-- Schedules agreeing through a depth have exactly the same executable
dispatcher through that depth. Only an actual local budget is added by
the composition below, not a callback value. -/
theorem sccDispatch_scheduleEq (img : Array String) (lim : Nat) (a b : SccBudgetSchedule)
    (depth : Nat) (agrees : ∀ k, k ≤ depth → ∀ id owner, a k id owner = b k id owner) :
    sccDispatch img lim a depth = sccDispatch img lim b depth := by
  induction depth with
  | zero => rfl
  | succ n ih =>
    have child := ih (fun k hk => agrees k (by omega))
    funext id owner
    simp only [sccDispatch,agrees (n+1) le_rfl id owner,child]

def putSccLevel (schedule : SccBudgetSchedule) (depth : Nat) (budget : SccLocalBudget) : SccBudgetSchedule :=
  fun k id owner => if k ≤ depth then schedule k id owner else budget

theorem sccDispatch_putLevel (img : Array String) (lim : Nat) (schedule : SccBudgetSchedule)
    (depth : Nat) (budget : SccLocalBudget) :
    sccDispatch img lim (putSccLevel schedule depth budget) depth =
      sccDispatch img lim schedule depth := by
  exact sccDispatch_scheduleEq _ _ _ _ _ (by intro k hk id owner; simp [putSccLevel,hk])

def SccCursorSchedule (schedule : SccBudgetSchedule) (d b : Nat) : Prop :=
  ∀ depth id owner, (schedule depth id owner).cursorDepth = d ∧ (schedule depth id owner).cursorBlocks = b

def SccCursorFacts (input : String) (config : Val) (d b : Nat) : Prop :=
  RepeatCursorActual input config (execute fixed {} b d) ∧
    ∀ pos, pos ≤ input.toList.length →
      execute fixed {} b d .offset (Owner input pos config) = some (.nat (currentOffset input pos),Owner input pos config)

theorem sccCursorFacts (input : String) (config : Val) (fits : input.toList.length < 2^64) :
    ∃ d b, SccCursorFacts input config d b :=
  groupCommon (groupEventuallyAnd (repeatCursorActual input config fits)
    (groupEventuallyBounded _ (fun i => groupEventuallyCall (offsetRun input i config)) _))

theorem sccCursorSchedule_put (schedule : SccBudgetSchedule) (depth d b : Nat)
    (budget : SccLocalBudget) (old : SccCursorSchedule schedule d b)
    (hd : budget.cursorDepth = d) (hb : budget.cursorBlocks = b) :
    SccCursorSchedule (putSccLevel schedule depth budget) d b := by
  intro k id owner
  by_cases h : k ≤ depth
  · simpa [putSccLevel,h] using old k id owner
  · simp [putSccLevel,h,hd,hb]

theorem sccCursorCall (img : Array String) (lim : Nat) (schedule : SccBudgetSchedule) (depth d b : Nat)
    (id : Id) (owner : Val) (which : id = .peek ∨ id = .bump ∨ id = .offset)
    (positive : 0 < depth) (known : SccCursorSchedule schedule d b) :
    sccDispatch img lim schedule depth id owner = execute fixed {} b d id owner := by
  cases depth with
  | zero => omega
  | succ n =>
    obtain ⟨hd,hb⟩ := known (n+1) id owner
    rcases which with rfl | rfl | rfl <;> simp [sccDispatch,hd,hb]

def SccActualRun (img : Array String) (lim : Nat) (input : String) (config : Val) (d b : Nat)
    (id : Id) (start : Nat) (value : Val) (stop : Nat) : Prop :=
  ∃ depth schedule, 0 < depth ∧ SccCursorSchedule schedule d b ∧
    sccDispatch img lim schedule depth id (Owner input start config) = some (value,Owner input stop config)

theorem sccActualConcatBody {img : Array String} (gate : checkFixed img = true) (invoke : Invoke)
    (owner value final : Val)
    (ret : Returns (world fixed {} invoke) code54411 0 (frame owner)
      (fun t => t 0 = value ∧ t parserOwner = final)) :
    ∃ blocks, checkedConcatWithInvoke img invoke blocks owner = some (value,final) := by
  obtain ⟨blocks,t,post,ran⟩ := ret
  have lower := (Bool.and_eq_true_iff.mp gate).2
  simp only [exactLowering,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq] at lower
  have h := ran 0
  rw [Nat.add_zero] at h
  exact ⟨blocks,by simp [checkedConcatWithInvoke,gate,lower.2.1,h,post.1,post.2]⟩

theorem sccActualAltBody {img : Array String} (gate : checkFixed img = true) (invoke : Invoke)
    (owner value final : Val)
    (ret : Returns (world fixed {} invoke) code54102 0 (frame owner)
      (fun t => t 0 = value ∧ t parserOwner = final)) :
    ∃ blocks, checkedAltWithInvoke img invoke blocks owner = some (value,final) := by
  obtain ⟨blocks,t,post,ran⟩ := ret
  have lower := (Bool.and_eq_true_iff.mp gate).2
  simp only [exactLowering,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq] at lower
  have h := ran 0
  rw [Nat.add_zero] at h
  exact ⟨blocks,by simp [checkedAltWithInvoke,gate,lower.1,h,post.1,post.2]⟩

private def budgetCursor (d b : Nat) : SccLocalBudget := {sccTestBudget with cursorDepth := d,cursorBlocks := b}

theorem sccActualEmptyConcat {img : Array String} (gate : checkFixed img = true) (lim : Nat)
    (input : String) (config : Val) (d b pos : Nat) (inside : pos ≤ input.toList.length)
    (cursor : SccCursorFacts input config d b) (stopped : StopsGroup input pos) :
    SccActualRun img lim input config d b .concat pos
      (.node "Ok" [emptyExpr (currentOffset input pos) (currentOffset input pos)]) pos := by
  let base : SccBudgetSchedule := fun _ _ _ => budgetCursor d b
  let invoke := sccDispatch img lim base 1
  have baseKnown : SccCursorSchedule base d b := by intro _ _ _; exact ⟨rfl,rfl⟩
  obtain ⟨close,look⟩ := groupStopLook stopped
  have off : invoke .offset (Owner input pos config) = some (.nat (currentOffset input pos),Owner input pos config) :=
    by dsimp only [invoke]; rw [sccCursorCall img lim base 1 d b .offset _ (Or.inr (Or.inr rfl)) (by decide) baseKnown]; exact cursor.2 pos inside
  have pe : invoke .peek (Owner input pos config) = some (closingLook close,Owner input pos config) := by
    dsimp only [invoke]
    rw [sccCursorCall img lim base 1 d b .peek _ (Or.inl rfl) (by decide) baseKnown,←look]
    exact (cursor.1 pos inside).1
  obtain ⟨blocks,ran⟩ := sccActualConcatBody gate invoke _ _ _
    (groupWeaken (concatEmpty invoke _ _ close off pe) (fun _ h => ⟨h.1,h.2.1⟩))
  let budget := {budgetCursor d b with concatBlocks := blocks}
  let schedule := putSccLevel base 1 budget
  refine ⟨2,schedule,by decide,sccCursorSchedule_put _ _ _ _ _ baseKnown rfl rfl,?_⟩
  simpa [sccDispatch_concat,putSccLevel,schedule,budget,sccDispatch_putLevel,invoke] using ran

theorem sccActualSingletonAlt {img : Array String} (gate : checkFixed img = true) (lim : Nat)
    (input : String) (config : Val) (d b start stop : Nat) (kind : Val) (lo hi : Nat)
    (inside : start ≤ input.toList.length) (fits : stop ≤ input.toList.length)
    (cursor : SccCursorFacts input config d b) (stopped : StopsGroup input stop)
    (child : SccActualRun img lim input config d b .concat start (.node "Ok" [expr kind lo hi]) stop) :
    SccActualRun img lim input config d b .alt start (.node "Ok" [expr kind lo hi]) stop := by
  obtain ⟨depth,old,positive,known,call⟩ := child
  let invoke := sccDispatch img lim old depth
  obtain ⟨close,look⟩ := groupStopLook stopped
  have off : invoke .offset (Owner input start config) = some (.nat (currentOffset input start),Owner input start config) :=
    by dsimp only [invoke]; rw [sccCursorCall img lim old depth d b .offset _ (Or.inr (Or.inr rfl)) positive known]; exact cursor.2 start inside
  have pe : invoke .peek (Owner input stop config) = some (closingLook close,Owner input stop config) := by
    dsimp only [invoke]
    rw [sccCursorCall img lim old depth d b .peek _ (Or.inl rfl) positive known,←look]
    exact (cursor.1 stop fits).1
  obtain ⟨blocks,ran⟩ := sccActualAltBody gate invoke _ _ _
    (groupWeaken (altSingleton invoke _ _ kind _ lo hi close off call pe) (fun _ h => ⟨h.1,h.2.1⟩))
  let budget := {budgetCursor d b with altBlocks := blocks}
  let schedule := putSccLevel old depth budget
  refine ⟨depth+1,schedule,by omega,sccCursorSchedule_put _ _ _ _ _ known rfl rfl,?_⟩
  simp only [sccDispatch_alt,schedule,sccDispatch_putLevel,putSccLevel,show ¬ depth+1 ≤ depth by omega,ite_false,budget]
  exact ran

theorem sccActualPlainRepeat {img : Array String} (gate : repeatGate img = true) (lim : Nat)
    (input : String) (config : Val) (d b start stop : Nat) (childVal : Val)
    (fits : stop ≤ input.toList.length) (cursor : SccCursorFacts input config d b)
    (stopped : StopsGroup input stop)
    (child : SccActualRun img lim input config d b .atom start (.node "Ok" [childVal]) stop) :
    SccActualRun img lim input config d b .repeat start (.node "Ok" [childVal]) stop := by
  obtain ⟨depth,old,positive,known,call⟩ := child
  let invoke := sccDispatch img lim old depth
  let brace := checkedBraceCallback img lim 0 0
  have plain : NoQuantifierLook (peek input stop) := by
    rcases stopped with h | ⟨off,h⟩
    · simp [h,NoQuantifierLook]
    · rw [h]; simp [NoQuantifierLook] <;> decide
  have pe : invoke .peek (Owner input stop config) =
      some (Cursor.result (peek input stop),Owner input stop config) := by
    dsimp only [invoke]
    rw [sccCursorCall img lim old depth d b .peek _ (Or.inl rfl) positive known]
    exact (cursor.1 stop fits).1
  obtain ⟨blocks,ran⟩ := repeatCheckedRun gate
    (groupWeaken (repeatPlainExtended img invoke brace _ _ childVal (peek input stop) plain call pe)
      (fun _ h => ⟨h.1,h.2.1⟩))
  let budget := {budgetCursor d b with repeatBlocks := blocks, braceNumber := 0, braceBlocks := 0}
  let schedule := putSccLevel old depth budget
  refine ⟨depth+1,schedule,by omega,sccCursorSchedule_put _ _ _ _ _ known rfl rfl,?_⟩
  simp only [sccDispatch_repeat,schedule,sccDispatch_putLevel,putSccLevel,show ¬ depth+1 ≤ depth by omega,ite_false,budget]
  simpa [invoke,brace] using ran 0

theorem sccActualSingleConcat {img : Array String} (gate : checkFixed img = true) (lim : Nat)
    (input : String) (config : Val) (d b start stop : Nat) (kind : Val) (lo hi : Nat)
    (inside : start ≤ input.toList.length) (fits : stop ≤ input.toList.length)
    (cursor : SccCursorFacts input config d b) (opening : peek input start = some ⟨lo,'('⟩)
    (stopped : StopsGroup input stop)
    (child : SccActualRun img lim input config d b .repeat start (.node "Ok" [expr kind lo hi]) stop) :
    SccActualRun img lim input config d b .concat start (.node "Ok" [expr kind lo hi]) stop := by
  obtain ⟨depth,old,positive,known,call⟩ := child
  let invoke := sccDispatch img lim old depth
  obtain ⟨close,look⟩ := groupStopLook stopped
  have off : invoke .offset (Owner input start config) = some (.nat (currentOffset input start),Owner input start config) :=
    by dsimp only [invoke]; rw [sccCursorCall img lim old depth d b .offset _ (Or.inr (Or.inr rfl)) positive known]; exact cursor.2 start inside
  have pe : invoke .peek (Owner input stop config) = some (closingLook close,Owner input stop config) := by
    dsimp only [invoke]
    rw [sccCursorCall img lim old depth d b .peek _ (Or.inl rfl) positive known,←look]
    exact (cursor.1 stop fits).1
  have op : invoke .peek (Owner input start config) =
      some (.node "Some" [.node "" [.nat lo,.char '(']],Owner input start config) := by
    dsimp only [invoke]
    rw [sccCursorCall img lim old depth d b .peek _ (Or.inl rfl) positive known]
    have h := (cursor.1 start inside).1
    rw [opening] at h
    exact h
  obtain ⟨blocks,ran⟩ := sccActualConcatBody gate invoke _ _ _
    (groupWeaken (concatSingle invoke _ _ kind _ lo hi close off op call pe) (fun _ h => ⟨h.1,h.2.1⟩))
  let budget := {budgetCursor d b with concatBlocks := blocks}
  let schedule := putSccLevel old depth budget
  refine ⟨depth+1,schedule,by omega,sccCursorSchedule_put _ _ _ _ _ known rfl rfl,?_⟩
  simp only [sccDispatch_concat,schedule,sccDispatch_putLevel,putSccLevel,show ¬ depth+1 ≤ depth by omega,ite_false,budget]
  exact ran

theorem sccActualGroupAtom {img : Array String} (gate : ParserAtomLeaves.groupCheck img = true)
    (lim : Nat) (policy : Policy) (input : String) (a x y : Val) (rest : List Val)
    (d b start mid : Nat) (kind : Val) (lo hi off close lookOff : Nat) (look : Char)
    (len : (charIndices input).length < 2^64) (scalarFits : input.toList.length+2 < 2^64)
    (bytes : input.utf8ByteSize < 2^64)
    (opening : peek input start = some ⟨off,'('⟩)
    (looking : peek input (start+1) = some ⟨lookOff,look⟩) (notPrefix : look.toNat ≠ 63)
    (closing : peek input mid = some ⟨close,')'⟩)
    (child : SccActualRun img lim input (ParserAtomLeaves.leafCfg policy.alphabet a x y policy.dotMatchesNewline rest)
      d b .alt (start+1) (.node "Ok" [expr kind lo hi]) mid) :
    SccActualRun img lim input (ParserAtomLeaves.leafCfg policy.alphabet a x y policy.dotMatchesNewline rest)
      d b .atom start (.node "Ok" [expr kind off (close+1)]) (mid+1) := by
  let cfg := ParserAtomLeaves.leafCfg policy.alphabet a x y policy.dotMatchesNewline rest
  obtain ⟨depth,old,positive,known,call⟩ := child
  let invoke := sccDispatch img lim old depth
  let alt := sccRebaseAlt invoke input cfg
  let inner := ParserAtomLeaves.AltAnswer.success kind lo hi mid
  have startFits : start < 2^64 := by
    have h := (bump_success input start ⟨off,'('⟩ opening).2.1
    omega
  have midFits : mid < 2^64 := by
    have h := (bump_success input mid ⟨close,')'⟩ closing).2.1
    omega
  have altCall : alt (ClassParser.ownerValue input (start+1)) =
      some (inner.out,ClassParser.ownerValue input mid) := by
    exact sccRebaseAlt_exact invoke input cfg _ _ _ call
  obtain ⟨out,stop,clip,classFuel,blocks,spec,ran⟩ :=
    ParserAtomLeaves.runAtomExact gate input start policy.alphabet a x y policy.dotMatchesNewline rest alt inner
      len scalarFits startFits bytes (fun _ _ _ _ => ⟨altCall,midFits⟩)
  have specEq : ParserAtomLeaves.atomSpec policy.alphabet policy.dotMatchesNewline inner input start =
      some (.node "Ok" [expr kind off (close+1)],mid+1) := by
    simp [ParserAtomLeaves.atomSpec,opening,ParserAtomLeaves.leafTarget,ParserAtomLeaves.groupBranchSpec,
      looking,notPrefix,inner,ParserAtomLeaves.closeSpec,closing,ClassParser.ok,ClassParser.expr,ClassParser.span,expr,span]
  rw [specEq] at spec
  simp only [Option.some.injEq,Prod.mk.injEq] at spec
  obtain ⟨rfl,rfl⟩ := spec
  let budget := {budgetCursor d b with atomClip := clip, atomClass := classFuel, atomBlocks := blocks}
  let schedule := putSccLevel old depth budget
  have actual := ran 0
  rw [Nat.add_zero] at actual
  have rebased := sccAtom_exact budget invoke input cfg start (mid+1) (.node "Ok" [expr kind off (close+1)]) actual
  refine ⟨depth+1,schedule,by omega,sccCursorSchedule_put _ _ _ _ _ known rfl rfl,?_⟩
  simp only [sccDispatch,schedule,sccDispatch_putLevel,putSccLevel,show ¬ depth+1 ≤ depth by omega,ite_false,budget]
  exact rebased

/-- Genuine recursive SCC induction through the *new* executable dispatcher
on every balanced-empty-group spine, with arbitrary nesting, arbitrary
UTF-8 prefix/suffix satisfying the family, and an explicit real callback
budget at each depth. No model-valued substitutes and no assumed atom,
repeat, concat or alt results appear. -/
theorem spineDispatcher_actual {img : Array String} (gate : sccCheck img = true)
    (policy : Policy) (input : String) (a x y : Val) (rest : List Val)
    (d b : Nat) (len : (charIndices input).length < 2^64)
    (scalarFits : input.toList.length+2 < 2^64) (bytes : input.utf8ByteSize < 2^64)
    (cursor : SccCursorFacts input (ParserAtomLeaves.leafCfg policy.alphabet a x y policy.dotMatchesNewline rest) d b)
    {start stop n : Nat} (sp : Spine input start stop n) (inside : stop ≤ input.toList.length) :
    SccActualRun img policy.maxRepeat input (ParserAtomLeaves.leafCfg policy.alphabet a x y policy.dotMatchesNewline rest) d b
      .alt start (.node "Ok" [emptyExpr (currentOffset input start) (currentOffset input stop)]) stop := by
  have checks := gate
  simp only [sccCheck,Bool.and_eq_true] at checks
  have fixedGate := checks.1.1.1
  have repeatGate := (Bool.and_eq_true_iff.mp checks.1.1.2).1
  have groupGate := checks.2
  induction sp with
  | @nil pos halted =>
    exact sccActualSingletonAlt fixedGate policy.maxRepeat input _ d b pos pos (.node "Empty" []) _ _
      inside inside cursor halted (sccActualEmptyConcat fixedGate policy.maxRepeat input _ d b pos inside cursor halted)
  | @wrap start mid n off close opening nested closing stopped ih =>
    have midInside : mid ≤ input.toList.length := by omega
    have startInside : start ≤ input.toList.length := by
      have h := (bump_success input start ⟨off,'('⟩ opening).2.1
      omega
    obtain ⟨lookOff,ch,looking,plain⟩ := nested.first closing
    have notPrefix : ch.toNat ≠ 63 := by rcases plain with rfl | rfl <;> decide
    have atom := sccActualGroupAtom groupGate policy.maxRepeat policy input a x y rest d b start mid (.node "Empty" [])
      (currentOffset input (start+1)) (currentOffset input mid) off close lookOff ch len scalarFits bytes
      opening looking notPrefix closing (ih midInside)
    have rep := sccActualPlainRepeat repeatGate policy.maxRepeat input _ d b start (mid+1) _ inside cursor stopped atom
    have cat := sccActualSingleConcat fixedGate policy.maxRepeat input _ d b start (mid+1) _ off (close+1)
      startInside inside cursor opening stopped rep
    have alt := sccActualSingletonAlt fixedGate policy.maxRepeat input _ d b start (mid+1) _ off (close+1)
      startInside inside cursor stopped cat
    have hStart := (bump_success input start ⟨off,'('⟩ opening).2.2.1
    have hStop := (bump_success input mid ⟨close,')'⟩ closing).2.2.2.1
    change off = currentOffset input start at hStart
    change currentOffset input (mid+1) = close+1 at hStop
    simpa only [emptyExpr,hStart,←hStop] using alt

/-- Actual checked dispatcher equals the independent parser model on the
entire arbitrary-depth family, with kernel-selected executable local budgets. -/
theorem spineDispatcher_linked {img : Array String} (gate : sccCheck img = true)
    (policy : Policy) (input : String) (a x y : Val) (rest : List Val)
    (len : (charIndices input).length < 2^64)
    (scalarFits : input.toList.length+2 < 2^64) (bytes : input.utf8ByteSize < 2^64)
    {start stop n : Nat} (sp : Spine input start stop n) (inside : stop ≤ input.toList.length)
    (fuel : Nat) (enough : 3*n+2 ≤ fuel) :
    ∃ depth schedule,
      checkedScc img policy.maxRepeat schedule depth .alt
        (Owner input start (ParserAtomLeaves.leafCfg policy.alphabet a x y policy.dotMatchesNewline rest)) =
        some (.node "Ok" [modelValue (.empty (sourceSpan input start stop))],
          Owner input stop (ParserAtomLeaves.leafCfg policy.alphabet a x y policy.dotMatchesNewline rest)) ∧
      (ParserSites.layer policy input fuel).alt start = .ok ⟨.empty (sourceSpan input start stop),stop⟩ := by
  obtain ⟨d,b,cursor⟩ := sccCursorFacts input _ (by omega)
  obtain ⟨depth,schedule,_,_,ran⟩ := spineDispatcher_actual gate policy input a x y rest d b len scalarFits bytes cursor sp inside
  refine ⟨depth,schedule,?_,?_⟩
  · simpa [checkedScc,gate,modelValue,modelKind,RustAstAdapter.Expr.span,sourceSpan,emptyExpr] using ran
  · have model := spineModel policy input sp fuel enough
    have eq := (ParserSites.layer_eq policy input fuel).2.2.2 start
    rw [model] at eq
    cases h : (ParserSites.layer policy input fuel).alt start <;> simp_all [ParserSites.forget]

end RegexRel.OneReader.ParserGroup
