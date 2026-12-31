import RegexRel.OneReader.GroupSccNextRank

namespace RegexRel.OneReader.ParserGroup
open RustParserStream
open RegexSourceLanguage (Policy)
open RustParserRecursive (Parsed Sequence stopsConcat concatNode)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def sccLocalRun (img : Array String) (lim : Nat) (child : Invoke) (budget : SccLocalBudget) : Invoke :=
  fun id owner =>
    match id with
    | .atom => sccAtom img budget child owner
    | .repeat => checkedRepeat img child (checkedBraceCallback img lim budget.braceNumber budget.braceBlocks) budget.repeatBlocks owner
    | .concat => checkedConcatWithInvoke img child budget.concatBlocks owner
    | .alt => checkedAltWithInvoke img child budget.altBlocks owner
    | .peek | .bump | .offset => execute fixed {} budget.cursorBlocks budget.cursorDepth id owner

theorem sccDispatch_local (img : Array String) (lim : Nat) (schedule : SccBudgetSchedule)
    (depth : Nat) (id : Id) (owner : Val) :
    sccDispatch img lim schedule (depth+1) id owner =
      sccLocalRun img lim (sccDispatch img lim schedule depth) (schedule (depth+1) id owner) id owner := rfl

def sccCursorBudget (d b : Nat) : SccLocalBudget := {sccTestBudget with cursorDepth:=d,cursorBlocks:=b}

def SccBudgetAt (img : Array String) (policy : Policy) (input : String) (config : Val) (child : Invoke)
    (d b : Nat) (id : Id) (pos : Nat) (budget : SccLocalBudget) : Prop :=
  budget.cursorDepth = d ∧ budget.cursorBlocks = b ∧
    SccSiteRefines policy input config (sccFuel input pos) id pos
      (sccLocalRun img policy.maxRepeat child budget id (Owner input pos config))

/-- Exactly one local frame budget exists for each ranked row and cursor.
All recursive result premises here follow from a single lower-depth
actual interpreter via SccRanked. Only the direct atom-layer theorem
remains external; it must likewise produce an actual local budget,
not an assumed final SCC result. -/
theorem sccBudget_local_on {img : Array String}
    (gate : sccCheck img = true) (policy : Policy) (word : policy.wordMax = Decimal.maximum)
    (input : String) (config : Val)
    (len : (charIndices input).length < Decimal.bound) (clen : input.toList.length < Decimal.bound)
    (bytes : input.utf8ByteSize < Decimal.bound)
    (child : Invoke) (depth d b : Nat) (ranked : SccRanked policy input config depth child)
    (cursor : RepeatCursorActual input config child)
    (offset : ∀ pos, pos ≤ input.toList.length → child .offset (Owner input pos config) =
      some (.nat (currentOffset input pos),Owner input pos config))
    (id : Id) (pos : Nat) (inside : pos ≤ input.toList.length)
    (rank : sccRank input id pos ≤ depth+1)
    (atomWithAlt : id = .atom → SccAtomWithAlt img policy input config) :
    ∃ budget, SccBudgetAt img policy input config child d b id pos budget := by
  have checks := gate
  simp only [sccCheck,Bool.and_eq_true] at checks
  let fuel := sccFuel input pos
  have enough : 6*(input.toList.length-pos)+6 ≤ fuel := le_rfl
  cases id with
  | atom =>
    obtain ⟨clip,cf,blocks,ran⟩ := atomWithAlt rfl child pos fuel inside le_rfl
      (sccRanked_altChild policy input config child depth pos ranked rank)
    exact ⟨{sccCursorBudget d b with atomClip:=clip,atomClass:=cf,atomBlocks:=blocks},rfl,rfl,ran⟩
  | «repeat» =>
    obtain ⟨nf,bf,blocks,value,final,bounded,model,ran⟩ :=
      repeatLayer_boundedChecked checks.1.1.2 checks.1.2 child policy word input config fuel pos
        (sccRanked_atom policy input config child depth fuel pos ranked inside rank (by omega))
        cursor inside len clen bytes
    have run := ran 0
    rw [Nat.add_zero] at run
    refine ⟨{sccCursorBudget d b with braceNumber:=nf,braceBlocks:=bf,repeatBlocks:=blocks},rfl,rfl,?_⟩
    change SccModelCall input config (sccSite policy input fuel .repeat pos)
      (checkedRepeat img child (checkedBraceCallback img policy.maxRepeat nf bf) blocks (Owner input pos config))
    rw [run]
    cases h : layerRepeat policy input fuel pos with
    | error f =>
      obtain ⟨stop,safe,own⟩ := bounded
      simp [modelRepeatedAnswer,h] at model
      simp only [sccSite,h,Except.map,SccModelCall]
      exact ⟨stop,safe,by simp [model,own]⟩
    | ok pair =>
      rcases pair with ⟨body,next⟩
      simpa [sccSite,SccModelCall,h,Except.map,modelRepeatedAnswer] using (show modelRepeatedAnswer input config (.ok (body,next)) value final by simpa [h] using model)
  | concat =>
    obtain ⟨blocks,t,post,ran⟩ := concatLayer_boundedChecked checks.1.1.1 child policy input config pos
      (sccRanked_repeat policy input config child depth pos ranked rank) cursor fuel pos le_rfl inside (by omega) (offset pos inside)
    have run := ran 0
    rw [Nat.add_zero] at run
    refine ⟨{sccCursorBudget d b with concatBlocks:=blocks},rfl,rfl,?_⟩
    change SccModelCall input config (sccSite policy input fuel .concat pos)
      (checkedConcatWithInvoke img child blocks (Owner input pos config))
    rw [run]
    cases h : (ParserSites.layer policy input fuel).cat pos with
    | error f =>
      simp only [h,ConcatBoundedReturn] at post
      obtain ⟨stop,safe,own⟩ := post.2.2.2
      simp only [sccSite,h,Except.map,SccModelCall]
      exact ⟨stop,safe,by simp [post.1,own]⟩
    | ok seq =>
      simpa [sccSite,SccModelCall,h,Except.map,ConcatBoundedReturn] using (show ConcatBoundedReturn input config pos (.ok seq) t by simpa [h] using post)
  | alt =>
    obtain ⟨blocks,t,post,ran⟩ := altLayer_boundedChecked checks.1.1.1 child policy input config pos
      (sccRanked_concat policy input config child depth pos ranked rank) cursor fuel pos le_rfl inside (by omega) (offset pos inside)
    have run := ran 0
    rw [Nat.add_zero] at run
    refine ⟨{sccCursorBudget d b with altBlocks:=blocks},rfl,rfl,?_⟩
    change SccModelCall input config (sccSite policy input fuel .alt pos)
      (checkedAltWithInvoke img child blocks (Owner input pos config))
    rw [run]
    cases h : (ParserSites.layer policy input fuel).alt pos with
    | error f =>
      simp only [h,AltBoundedReturn] at post
      obtain ⟨stop,safe,own⟩ := post.2.2.2
      simp only [sccSite,h,Except.map,SccModelCall]
      exact ⟨stop,safe,by simp [post.1,own]⟩
    | ok x =>
      simp only [h,AltBoundedReturn] at post
      simp [sccSite,SccModelCall,h,post.1,post.2.1]
  | offset | peek | bump => exact ⟨sccCursorBudget d b,rfl,rfl,True.intro⟩

theorem sccBudget_local {img : Array String}
    (gate : sccCheck img = true) (policy : Policy) (word : policy.wordMax = Decimal.maximum)
    (input : String) (config : Val) (atomWithAlt : SccAtomWithAlt img policy input config)
    (len : (charIndices input).length < Decimal.bound) (clen : input.toList.length < Decimal.bound)
    (bytes : input.utf8ByteSize < Decimal.bound)
    (child : Invoke) (depth d b : Nat) (ranked : SccRanked policy input config depth child)
    (cursor : RepeatCursorActual input config child)
    (offset : ∀ pos, pos ≤ input.toList.length → child .offset (Owner input pos config) =
      some (.nat (currentOffset input pos),Owner input pos config))
    (id : Id) (pos : Nat) (inside : pos ≤ input.toList.length)
    (rank : sccRank input id pos ≤ depth+1) :
    ∃ budget, SccBudgetAt img policy input config child d b id pos budget :=
  sccBudget_local_on gate policy word input config len clen bytes child depth d b ranked cursor offset
    id pos inside rank (fun _ => atomWithAlt)

end RegexRel.OneReader.ParserGroup
