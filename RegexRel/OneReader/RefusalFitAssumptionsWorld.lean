import RegexRel.OneReader.RefusalFitLeafCalls
import RegexRel.OneReader.RefusalFitAssumptionsPrefix

namespace RegexRel.OneReader.RefusalFit

open ClosedRegistry ClosedImage ValueMemory ClosedCallbacks ReportAssumptions ReportAssumptionsCapture
open MatchJSON (Settings)
set_option maxHeartbeats 11000000
set_option maxRecDepth 22000
set_option linter.unusedSimpArgs false

def alphabetGate (img : Array String) : Bool :=
  match captureLocalLayout AlphabetFmt.capture img with
  | none => false
  | some ls => decide (compileTyped (LocalLayout.lookup ls) AlphabetFmt.capture.text = some AlphabetFmt.code) &&
      typedAuditGate AlphabetFmt.capture img AlphabetFmt.code

private theorem alphabet_gate {img : Array String} (h : alphabetGate img = true) :
    ∃ ls, captureLocalLayout AlphabetFmt.capture img = some ls ∧
      compileTyped (LocalLayout.lookup ls) AlphabetFmt.capture.text = some AlphabetFmt.code ∧
      typedAuditGate AlphabetFmt.capture img AlphabetFmt.code = true := by
  unfold alphabetGate at h
  split at h
  · contradiction
  · rename_i ls read
    exact ⟨ls,read,of_decide_eq_true (Bool.and_eq_true_iff.mp h).1,(Bool.and_eq_true_iff.mp h).2⟩

private theorem invoke_alphabet (cfg : Setup) (obs : Bool) (d : Nat) (r : Val) (s : Store)
    (ascii : Bool) (held : readRef s r = some (alphabetVal ascii))
    (gate : alphabetGate cfg.img = true) :
    (machineFor cfg obs).invoke ((machineFor cfg obs).eval d) (.direct "assumptions")
      alphabetFmtName [r] s = some (.str (AlphabetFmt.label ascii),s) := by
  obtain ⟨ls,read,compiled,admitted⟩ := alphabet_gate gate
  let f : Frame := ⟨0,AlphabetFmt.code,AlphabetFmt.code.length,0,AlphabetFmt.frame ascii "",
    ClosedCallbacks.ReportChild.finish .alphabet s⟩
  have input : callbackInput alphabetFmtName [r] s =
      some ⟨AlphabetFmt.capture,AlphabetFmt.frame ascii "",ClosedCallbacks.ReportChild.finish .alphabet s⟩ := by
    have kind : callbackChild alphabetFmtName = some (.report .alphabet) := rfl
    cases ascii <;> simp [callbackInput,kind,Child.initial,Child.capture,Child.finish,
      ReportChild.initial,ReportChild.capture,held,alphabetVal]
  have picked : selectCallbackFrame cfg.img 0 alphabetFmtName [r] s = some f := by
    simp [selectCallbackFrame,input,FrameInput.select,show isChildName alphabetFmtName = true by decide,
      guard,read,compiled,admitted,f]
  have selected : cfg.pick (.direct "assumptions") alphabetFmtName [r] s =
      some (f,.callback alphabetFmtName) := by
    change cfg.standardPick (.direct "assumptions") alphabetFmtName [r] s = _
    simp [Setup.standardPick,show isChildName alphabetFmtName = true by decide,picked]
  have selection : (machineFor cfg obs).pick (.direct "assumptions") alphabetFmtName [r] s =
      some (f,.callback alphabetFmtName) := by
    cases obs
    · exact selected
    · rw [machineFor,if_pos rfl,LiveRelation.unobserved_pick (by decide : LiveRelationJournal.kind alphabetFmtName = none)]
      exact selected
  have allowed : ((machineFor cfg obs).policy (.direct "assumptions")).child alphabetFmtName = true := by
    cases obs <;> rfl
  rw [ClosedRegistry.Machine.invoke,ClosedRegistry.Machine.select,if_pos allowed,selection]
  simp only [Option.bind_some,Frame.invoke,f]
  cases obs <;> cases d <;> cases ascii <;> rfl

private theorem assumption_wrapper (cfg : Setup) (obs : Bool) {name : String}
    (wrapper : nested.wrapper name = true) (d : Nat) (args : List Val) (s : Store) :
    (inside cfg obs (d+1) "assumptions").call name args s =
      ((machineFor cfg obs).wrap (.direct "assumptions") name args s).answer
        (fun _ => (machineFor cfg obs).invoke ((machineFor cfg obs).eval d) (.direct "assumptions")) := by
  have policy : (machineFor cfg obs).policy = ClosedRegistry.Place.policy := by cases obs <;> rfl
  simp only [inside,ClosedRegistry.Machine.eval,policy,ClosedRegistry.Place.policy,wrapper,↓reduceIte]

private theorem alphabet_argument (cfg : Setup) (obs : Bool) (d : Nat) (r : Val) (s : Store)
    (ascii : Bool) (value : readRef s r = some (alphabetVal ascii)) :
    (inside cfg obs (d+1) "assumptions").call alphabetArgumentName [r] s =
      some (argumentVal "DebugAlphabet" r,s) := by
  rw [assumption_wrapper cfg obs (by decide)]
  have policy : (machineFor cfg obs).policy = ClosedRegistry.Place.policy := by cases obs <;> rfl
  have library : (machineFor cfg obs).library = cfg.machine.library := by cases obs <;> rfl
  have norm : normalizeSeeds alphabetArgumentName [r] = [r] := rfl
  rw [ClosedRegistry.Machine.wrap,library,policy]
  cases ascii <;>
    simp [Setup.machine,norm,program,show rule alphabetArgumentName = some .alphabetArgument from rfl,Rule.program,
      alphabetArgument,value,alphabetVal,Protocol.scope,Protocol.answer,Protocol.run,argumentVal]

private theorem alphabet_format (cfg : Setup) (obs : Bool) (d : Nat) (r : Val) (s : Store)
    (ascii : Bool) (held : readRef s r = some (alphabetVal ascii)) (gate : alphabetGate cfg.img = true) :
    (inside cfg obs (d+1) "assumptions").call formatName [formatArgs "alphabet mode is " "" "DebugAlphabet" r] s =
      some (.str (String.ofList ("alphabet mode is ".toList ++ (if ascii then "Ascii" else "Unicode").toList ++ "".toList)),s) := by
  rw [assumption_wrapper cfg obs (by decide)]
  have checked := invoke_alphabet cfg obs d r s ascii held gate
  have policy : (machineFor cfg obs).policy = ClosedRegistry.Place.policy := by cases obs <;> rfl
  have library : (machineFor cfg obs).library = cfg.machine.library := by cases obs <;> rfl
  rw [ClosedRegistry.Machine.wrap,library,policy]
  simp [Setup.machine,normalizeSeeds,program,show rule formatName = some .format from rfl,Rule.program,
    formatProgram,formatArgs,argumentVal,Protocol.scope,Protocol.answer,Protocol.run,checked,
    show isChildName alphabetFmtName = true by decide,show nested.child alphabetFmtName = true by decide,
    ClosedRegistry.Place.policy,AlphabetFmt.label]
  cases ascii <;> decide

private theorem scalar_format (cfg : Setup) (obs : Bool) (d : Nat) (r : Val) (s : Store)
    (pre post kind : String) (text : String) (ordinary : kind ≠ "DebugAlphabet" ∧ kind ≠ "DebugQuery")
    (answer : ordinaryFormat pinnedScalarFormat s kind r = some text) :
    (inside cfg obs (d+1) "assumptions").call formatName [formatArgs pre post kind r] s =
      some (.str (pre++text++post),s) := by
  rw [assumption_wrapper cfg obs (by decide)]
  have policy : (machineFor cfg obs).policy = ClosedRegistry.Place.policy := by cases obs <;> rfl
  have library : (machineFor cfg obs).library = cfg.machine.library := by cases obs <;> rfl
  rw [ClosedRegistry.Machine.wrap,library,policy]
  simp [Setup.machine,normalizeSeeds,program,show rule formatName = some .format from rfl,Rule.program,
    formatProgram,formatArgs,argumentVal,ordinary.1,ordinary.2,answer,Protocol.ofResult,Protocol.scope,
    Protocol.answer,Protocol.run]

private theorem assumption_outside (cfg : Setup) (obs : Bool) (d : Nat) {address : Nat} {journal : Bool}
    (ext : ReportE3 cfg address journal) {name : String} (allowed : name ∈ assumptionOutsideNames)
    (args : List Val) (s : Store) :
    (inside cfg obs d "assumptions").call name args s = (ReportAssumptions.world cfg.img address).call name args s := by
  have outside := List.all_eq_true.mp assumption_names_e3 name allowed
  rw [external_unobserved cfg obs d (by decide) outside (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact ext.assumptionsOutside name allowed args s

private theorem assumptions_consts (cfg : Setup) (obs : Bool) (d : Nat) (n : String) :
    (inside cfg obs d "assumptions").const n = cfg.services.constant (.direct "assumptions") n := by
  have base : (machineFor cfg obs).base (.direct "assumptions") = cfg.base (.direct "assumptions") := by
    cases obs
    · rfl
    · exact LiveRelation.unobserved_direct (by decide)
  cases d <;> simp [inside,ClosedRegistry.Machine.eval,base,Setup.base,scalarBaseWorld,Sync.directWorld,SyncWorker.instrumentWorld,
    SyncReport.instrumentWorld,SyncReport.recorded,SyncValidation.instrumentWorld,staticConstant,staticOwner,
    SyncWorker.workerName,SyncValidation.validatorName]

private theorem packed_read (t : Store) (root : Nat) (c : Settings) (tail : List Val)
    (here : t root = reportConfig c tail) :
    readRef t (.ref root [0]) = some (alphabetVal c.ascii) ∧
    readRef t (.ref root [1]) = some (.nat c.cap) ∧
    readRef t (.ref root [2]) = some (.nat c.timeout) ∧
    readRef t (.ref root [3]) = some (.nat c.repeatBound) ∧
    readRef t (.ref root [4]) = some (.bool c.dotNewline) := by simp [readRef,sub,here,reportConfig,alphabetVal,BaseReport.alphabetValue]

theorem assumptions_ops (cfg : Setup) (obs : Bool) (d : Nat) {address journal}
    (ext : ReportE3 cfg address journal) (alphabet : alphabetGate cfg.img = true)
    (c : Settings) (root : Nat) (tail : List Val) (words : WordFit c) :
    AssumptionOps (inside cfg obs (d+1) "assumptions") c root tail address journal := by
  let callable := @assumption_outside cfg obs (d+1) address journal ext
  have consts := assumptions_consts cfg obs (d+1)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [consts]; exact ext.assumptionsAlign
  · rw [consts]; exact ext.assumptionsSize
  · intro s h
    rw [callable (name := "Box::<[std::string::String; 6]>::new_uninit") (by decide)]
    simp [ReportAssumptions.world,h]
  · intro s
    rw [callable (name := "<str as ToOwned>::to_owned") (by decide)]
    rfl
  · intro s h
    exact alphabet_argument cfg obs d _ s c.ascii (packed_read s root c tail h).1
  · intro s h
    rw [callable (name := "core::fmt::rt::Argument::<'_>::new_display::<usize>") (by decide)]
    have fit := words.1
    simp [ReportAssumptions.world,argument,Decimal.readRef,sub,h,reportConfig,fit,guard,argumentVal]
  · intro s h
    rw [callable (name := "core::fmt::rt::Argument::<'_>::new_display::<u64>") (by decide)]
    have fit := words.2.1
    simp [ReportAssumptions.world,argument,Decimal.readRef,sub,h,reportConfig,fit,guard,argumentVal]
  · intro s h
    rw [callable (name := "core::fmt::rt::Argument::<'_>::new_display::<usize>") (by decide)]
    have fit := words.2.2
    simp [ReportAssumptions.world,argument,Decimal.readRef,sub,h,reportConfig,fit,guard,argumentVal]
  · intro s h
    rw [callable (name := "core::fmt::rt::Argument::<'_>::new_display::<bool>") (by decide)]
    simp [ReportAssumptions.world,argument,Decimal.readRef,sub,h,reportConfig,guard,argumentVal]
  · intro name bytes arr kind ref pre post s read args
    have allowed : name ∈ assumptionOutsideNames := by
      unfold template at read
      split at read <;> simp_all <;> decide
    rw [callable allowed]
    unfold template at read
    split at read <;> try contradiction
    all_goals simp_all [ReportAssumptions.world,template,Decimal.readRef,sub,argumentVal,formatArgs,guard]
  · intro s h
    exact alphabet_format cfg obs d _ s c.ascii (packed_read s root c tail h).1 alphabet
  · intro s h
    have rendered : ordinaryFormat pinnedScalarFormat s "DisplayUsize" (.ref root [1]) = some (String.ofList (MatchJSON.dec c.cap)) := by
      simp [ordinaryFormat,(packed_read s root c tail h).2.1,guard,pinnedScalarFormat, (show c.cap < 18446744073709551616 from words.1),MatchJSON.dec]
    refine (scalar_format cfg obs d (.ref root [1]) s "NFA and product-state limit is " "" "DisplayUsize" (String.ofList (MatchJSON.dec c.cap)) (by decide) rendered).trans ?_
    simp only [texts,List.getElem_cons_succ,List.getElem_cons_zero,← String.toList_append,String.ofList_toList]
  · intro s h
    have rendered : ordinaryFormat pinnedScalarFormat s "DisplayU64" (.ref root [2]) = some (String.ofList (MatchJSON.dec c.timeout)) := by
      simp [ordinaryFormat,(packed_read s root c tail h).2.2.1,guard,pinnedScalarFormat, (show c.timeout < 18446744073709551616 from words.2.1),MatchJSON.dec]
    refine (scalar_format cfg obs d (.ref root [2]) s "timeout is " " ms" "DisplayU64" (String.ofList (MatchJSON.dec c.timeout)) (by decide) rendered).trans ?_
    simp only [texts,List.getElem_cons_succ,List.getElem_cons_zero,← String.toList_append,String.ofList_toList]
  · intro s h
    have rendered : ordinaryFormat pinnedScalarFormat s "DisplayUsize" (.ref root [3]) = some (String.ofList (MatchJSON.dec c.repeatBound)) := by
      simp [ordinaryFormat,(packed_read s root c tail h).2.2.2.1,guard,pinnedScalarFormat, (show c.repeatBound < 18446744073709551616 from words.2.2),MatchJSON.dec]
    refine (scalar_format cfg obs d (.ref root [3]) s "max_repeat is " "" "DisplayUsize" (String.ofList (MatchJSON.dec c.repeatBound)) (by decide) rendered).trans ?_
    simp only [texts,List.getElem_cons_succ,List.getElem_cons_zero,← String.toList_append,String.ofList_toList]
  · intro s h
    have rendered : ordinaryFormat pinnedScalarFormat s "DisplayBool" (.ref root [4]) = some (toString c.dotNewline) := by
      simp [ordinaryFormat,(packed_read s root c tail h).2.2.2.2]
    refine (scalar_format cfg obs d (.ref root [4]) s "dot_matches_newline is " "" "DisplayBool" (toString c.dotNewline) (by decide) rendered).trans ?_
    simp only [texts,List.getElem_cons_succ,List.getElem_cons_zero,← String.toList_append,String.ofList_toList]
  · intro s t
    rw [callable (name := "must_use::<std::string::String>") (by decide)]
    rfl
  · intro s h
    rw [callable (name := "<std::string::String as Deref>::deref") (by decide)]
    simp [ReportAssumptions.world,Decimal.readRef,sub,h]
  · intro s
    rw [callable (name := "std::str::<impl str>::to_lowercase") (by decide)]
    rfl
  · intro s h
    rw [callable (name := "std::boxed::box_assume_init_into_vec_unsafe::<std::string::String, 6>") (by decide)]
    simp [ReportAssumptions.world,boxVal,guard,assumptionBox,sub,h,texts,isText]
  · intro s h
    rw [external_unobserved cfg obs (d+1) (caller := "assumptions") (n := "@drop") (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact ext.assumptionsDrop c s h

structure AllocationFit (address : Nat) : Prop where
  nonzero : 0 < address
  word : address < 2^64
  aligned : address % 8 = 0


theorem AllocationFit.masked {address : Nat} (fit : AllocationFit address) : Nat.land address 7 = 0 := by
  change address &&& (2^3-1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact fit.aligned

end RegexRel.OneReader.RefusalFit
