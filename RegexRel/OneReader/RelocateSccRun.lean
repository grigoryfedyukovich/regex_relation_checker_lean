import RegexRel.OneReader.RelocateSccRank

/-! Invert a successful token-dispatch call to the exact old body equation
that the corresponding installed-frame theorem needs. Rejections retain
the real returned cursor and the encoded source diagnostic. -/
namespace RegexRel.OneReader.Relocate
open RustParserStream
open RegexSourceLanguage (Policy)
open ParserGroup (Id Owner execute fixed checkedAltWithInvoke checkedConcatWithInvoke checkedRepeat
  sccAtom sccRank sccFuel sccLocalRun sccSite SccModelCall SccLocalBudget)
set_option maxRecDepth 20000

def TokenBodyRun (img : Array String) (limit : Nat) (input : String) (cfg : Val)
    (child : Invoke) (budget : SccLocalBudget) (id : Id) (pos stop : Nat) (v : Val) : Prop :=
  let old := Owner input pos token
  let done := some (v,Owner input stop token)
  match id with
  | .alt => checkedAltWithInvoke img child budget.altBlocks old = done
  | .concat => checkedConcatWithInvoke img child budget.concatBlocks old = done
  | .repeat =>
    checkedRepeat img child (tokenBrace img limit input budget.braceNumber budget.braceBlocks)
      budget.repeatBlocks old = done
  | .atom => sccAtom img budget (realChild input cfg child) (Owner input pos cfg) =
      some (v,Owner input stop cfg)
  | .peek =>
    v = Cursor.result (peek input pos) ∧ stop = pos ∧
      execute fixed {} budget.cursorBlocks budget.cursorDepth .peek old = done
  | .offset =>
    v = .nat (currentOffset input pos) ∧ stop = pos ∧
      execute fixed {} budget.cursorBlocks budget.cursorDepth .offset old = done
  | .bump =>
    v = Cursor.result (bump input pos).1 ∧ stop = (bump input pos).2 ∧
      execute fixed {} budget.cursorBlocks budget.cursorDepth .bump old = done

private theorem modelCall_return {input : String} {cfg v next : Val}
    {model : ParserSites.Result RustParserRecursive.Parsed}
    (agrees : SccModelCall input cfg model (some (v,next))) :
    ∃ stop, next = Owner input stop cfg ∧ solid v = true := by
  have value := sccModelCall_solid agrees
  cases model with
  | ok parsed =>
    have eq := Prod.mk.inj (Option.some.inj agrees)
    exact ⟨parsed.next,eq.2,value⟩
  | error fault =>
    obtain ⟨stop,_,actual⟩ := agrees
    exact ⟨stop,(Prod.mk.inj (Option.some.inj actual)).2,value⟩

theorem TokenSccSchedule.old_run {img : Array String} {policy : Policy} {input : String}
    {cfg o v next : Val} {schedule : TokenSchedule} {depth level : Nat} {id : Id}
    (known : TokenSccSchedule img policy input cfg depth schedule) (lower : level+1 ≤ depth)
    (called : tokenDispatch img policy.maxRepeat input cfg schedule (level+1) id o = some (v,next)) :
    ∃ pos stop, o = Owner input pos token ∧ next = Owner input stop token ∧
      pos ≤ input.toList.length ∧ sccRank input id pos ≤ level+1 ∧ solid v = true ∧
      TokenBodyRun img policy.maxRepeat input cfg (tokenDispatch img policy.maxRepeat input cfg schedule level)
        (schedule (level+1) id pos) id pos stop v := by
  obtain ⟨pos,rfl,inside,rank,old⟩ := tokenDispatch_in called
  let child := tokenDispatch img policy.maxRepeat input cfg schedule level
  let budget := schedule (level+1) id pos
  suffices packet : ∃ stop, next = Owner input stop token ∧ solid v = true ∧
      TokenBodyRun img policy.maxRepeat input cfg child budget id pos stop v by
    obtain ⟨stop,shape,value,actual⟩ := packet
    exact ⟨pos,stop,rfl,shape,inside,rank,value,actual⟩
  have recursive (which : ¬ CursorBody id) : ∃ stop, next = Owner input stop token ∧ solid v = true := by
    have out := known.ranked (level+1) lower id pos inside rank (sccFuel input pos) (by simp [sccFuel])
    rw [called] at out
    have agrees : SccModelCall input token (sccSite policy input (sccFuel input pos) id pos) (some (v,next)) := by
      cases id <;> first | exact out | exact (which (by simp [CursorBody])).elim
    exact modelCall_return agrees
  have cursor (which : CursorBody id) : ∃ stop, next = Owner input stop token ∧ solid v = true ∧
      TokenBodyRun img policy.maxRepeat input cfg child budget id pos stop v := by
    obtain ⟨d,b,uniform,facts⟩ := known.cursor
    obtain ⟨hd,hb⟩ := uniform (level+1) id pos
    have run := tokenDispatch_cursor (img := img) (limit := policy.maxRepeat) (cfg := cfg) which (show 0 < level+1 by omega) inside uniform
    rw [run] at called
    rcases which with same | same | same <;> subst id
    · have executed := (facts.1 pos inside).1
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (called.symm.trans executed))
      exact ⟨pos,rfl,cursorResult_solid _,rfl,rfl,by simpa [budget,hd,hb] using executed⟩
    · have executed := facts.2 pos inside
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (called.symm.trans executed))
      exact ⟨pos,rfl,rfl,rfl,rfl,by simpa [budget,hd,hb] using executed⟩
    · have executed := (facts.1 pos inside).2
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (called.symm.trans executed))
      exact ⟨(bump input pos).2,rfl,cursorResult_solid _,rfl,rfl,by simpa [budget,hd,hb] using executed⟩
  cases id
  case peek => exact cursor (Or.inl rfl)
  case offset => exact cursor (Or.inr (Or.inl rfl))
  case bump => exact cursor (Or.inr (Or.inr rfl))
  all_goals
    obtain ⟨stop,rfl,value⟩ := recursive (by simp [CursorBody])
    exact ⟨stop,rfl,value,by
      simpa [TokenBodyRun,tokenLocalRun,sccLocalRun,sccRebaseResult_some] using old⟩

end RegexRel.OneReader.Relocate
