import RegexRel.OneReader.ParseFitOuterCode
import RegexRel.OneReader.ClosedInstall
import RegexRel.OneReader.ClosedCallbackOptionSemantics
import RegexRel.OneReader.ValueCallSites

/-! The installed map_err wrappers invoke the checked default-hint
callback on the live error. Its local drop result is written only into
the parser's private journal. -/
namespace RegexRel.OneReader.ClosedRegistry.ParseFit
open ValueMemory ClosedCallbacks ParserOuter
set_option maxRecDepth 29000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

theorem eval_outside {C : Type} (m : Machine C) (d : Nat) (c : C) (n : String)
    (outside : (m.policy c).outside n = true) (vs : List Val) (s : Store) :
    (m.eval d c).call n vs s = (m.base c).call n vs s := by
  have noWrapper : (m.policy c).wrapper n = false := by
    have h := (Bool.and_eq_true_iff.mp outside).1
    have absent := (Bool.not_eq_true' _).mp h
    exact (Bool.or_eq_false_iff.mp absent).2
  cases d <;> simp only [Machine.eval,noWrapper,outside,Bool.false_eq_true,↓reduceIte]

theorem eval_child {C : Type} (m : Machine C) (d : Nat) (c : C) (n : String)
    (direct : (m.policy c).child n = true) (vs : List Val) (s : Store) :
    (m.eval (d+1) c).call n vs s = m.invoke (m.eval d) c n vs s := by
  have first := (Bool.and_eq_true_iff.mp direct).1
  have noWrapper := (Bool.not_eq_true' _).mp (Bool.and_eq_true_iff.mp direct).2
  have outside : (m.policy c).outside n = false := by simp [Policy.outside,Policy.first,first]
  simp only [Machine.eval,noWrapper,outside,Bool.false_eq_true,↓reduceIte]

structure OuterE3 (cfg : Setup) : Prop where
  continueTag : (cfg.services.world (.direct "parse")).tagNumber "Continue" = 0
  breaks : (cfg.services.world (.direct "parse")).tagNumber "Break" = 1
  constant : (cfg.services.world (.direct "parse")).const "FrontendError::with_default_hint" =
    some defaultFn
  branch : ∀ r s, (cfg.services.world (.direct "parse")).call branchName [r] s =
    (branch r).map (·,s)
  residual : ∀ e s, (cfg.services.world (.direct "parse")).call residualName [.node "Err" [e]] s =
    some (.node "Err" [e],s)

theorem outerOps (cfg : Setup) (d : Nat) (e3 : OuterE3 cfg) :
    OuterOps (cfg.machine.eval d (.direct "parse")) := by
  have base : cfg.machine.base (.direct "parse") = cfg.services.world (.direct "parse") := rfl
  have tags : (cfg.machine.eval d (.direct "parse")).tagNumber =
      (cfg.services.world (.direct "parse")).tagNumber := by
    cases d <;> simp only [Machine.eval,base]
  have constants : (cfg.machine.eval d (.direct "parse")).const =
      (cfg.services.world (.direct "parse")).const := by
    cases d <;> simp only [Machine.eval,base]
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (tags.symm ▸ e3.continueTag)
  · exact (tags.symm ▸ e3.breaks)
  · exact (constants.symm ▸ e3.constant)
  · intro r s
    rw [eval_outside _ _ _ _ (by decide : nested.outside branchName = true),base]
    exact e3.branch r s
  · intro e s
    rw [eval_outside _ _ _ _ (by decide : nested.outside residualName = true),base]
    exact e3.residual e s

theorem select_default_hint {img : Array String} (typed : typedAuditGate
    FrontendErrors.defaultHintCapture img FrontendErrors.defaultHintCode = true) (e : Val) (s : Store) :
    selectCallbackFrame img 0 defaultHintName [defaultFn,e] s =
      some ⟨0,FrontendErrors.defaultHintCode,6,0,FrontendErrors.frame [e],
        fun t => some (t 0,s.set defaultLog (t FrontendErrors.dropLog))⟩ := by
  have valid : isChildName defaultHintName = true := by decide
  change (do
      guard (isChildName defaultHintName)
      let i ← callbackInput defaultHintName [defaultFn,e] s
      i.select img 0) = _
  have input : callbackInput defaultHintName [defaultFn,e] s =
      some ⟨FrontendErrors.defaultHintCapture,FrontendErrors.frame [e],
        fun t => some (t 0,s.set defaultLog (t FrontendErrors.dropLog))⟩ := rfl
  have lowered := typed
  unfold typedAuditGate at lowered
  split at lowered
  · contradiction
  · rename_i layout found
    have code := of_decide_eq_true lowered
    simp [valid,input,FrameInput.select,guard,found,code,typed]
    rfl

private theorem hint_external_names :
    (callNames FrontendErrors.defaultHintCode).all nested.outside = true := by decide

theorem default_hint_body (cfg : Setup) (d : Nat) (e : Val) {t : Store}
    (ran : run FrontendErrors.services FrontendErrors.defaultHintCode 6 0 (FrontendErrors.frame [e]) = some t) :
    run (cfg.machine.eval d (.callback defaultHintName)) FrontendErrors.defaultHintCode
      6 0 (FrontendErrors.frame [e]) = some t := by
  obtain ⟨cs,recorded,_⟩ := runCalls_exists ran
  have same : SameOps FrontendErrors.services (cfg.machine.eval d (.callback defaultHintName)) := by
    cases d <;> exact ⟨rfl,rfl⟩
  apply same.replay recorded
  intro r mem
  have name := runCalls_name_in_code recorded mem
  have outside := List.all_eq_true.mp hint_external_names _ name
  unfold CallRecord.Exact
  rw [eval_outside _ _ _ _ outside]
  exact runCalls_exact recorded _ mem

theorem default_hint_invoke (cfg : Setup) (d : Nat) (e out dropped : Val) (s : Store)
    (typed : typedAuditGate FrontendErrors.defaultHintCapture cfg.img FrontendErrors.defaultHintCode = true)
    (checked : FrontendErrors.defaultHintCheck cfg.img = true)
    (mapped : FrontendErrors.withDefault cfg.img e = some (out,dropped)) :
    cfg.machine.invoke (cfg.machine.eval d) (.direct "parse")
      defaultHintName [defaultFn,e] s = some (out,s.set defaultLog dropped) := by
  have child : nested.child defaultHintName = true := by decide
  have named : isChildName defaultHintName = true := by decide
  simp only [FrontendErrors.withDefault,checked,↓reduceIte,FrontendErrors.observe,
    Option.map_eq_some_iff] at mapped
  obtain ⟨t,ran,ret⟩ := mapped
  have replay := default_hint_body cfg d e ran
  change ((if nested.child defaultHintName then
    cfg.standardPick (.direct "parse") defaultHintName [defaultFn,e] s else none).bind
      (fun (f,c) => f.invoke (fun _ => cfg.machine.eval d c))) = _
  obtain ⟨h0,hlog⟩ := Prod.mk.inj ret
  simp [child,Setup.standardPick,named,select_default_hint typed,Frame.invoke,replay,h0,hlog]

def isParserMap (n : String) : Prop := n = mapGuardName ∨ n = mapExprName

theorem parser_map_ok (cfg : Setup) (d : Nat) {n : String} (map : isParserMap n)
    (value : Val) (s : Store) :
    (cfg.machine.eval (d+1) (.direct "parse")).call n [.node "Ok" [value],defaultFn] s =
      some (.node "Ok" [value],s) := by
  rcases map with rfl|rfl <;> rfl

theorem parser_map_error (cfg : Setup) (d : Nat) {n : String} (map : isParserMap n)
    (e out dropped : Val) (s : Store)
    (typed : typedAuditGate FrontendErrors.defaultHintCapture cfg.img FrontendErrors.defaultHintCode = true)
    (checked : FrontendErrors.defaultHintCheck cfg.img = true)
    (mapped : FrontendErrors.withDefault cfg.img e = some (out,dropped)) :
    (cfg.machine.eval (d+1) (.direct "parse")).call n [.node "Err" [e],defaultFn] s =
      some (.node "Err" [out],s.set defaultLog dropped) := by
  let invoke := cfg.machine.invoke (cfg.machine.eval d) (.direct "parse")
  have wrap : (cfg.machine.eval (d+1) (.direct "parse")).call n [.node "Err" [e],defaultFn] s =
      (combinatorProgram 0 defaultHintName .mapErr s (.node "Err" [e]) defaultFn).answer (fun _ => invoke) := by
    rcases map with rfl|rfl <;> rfl
  rw [wrap,mapErr_answer]
  change (invoke defaultHintName [defaultFn,e] s).map _ = _
  have called : invoke defaultHintName [defaultFn,e] s = some (out,s.set defaultLog dropped) :=
    default_hint_invoke cfg d e out dropped s typed checked mapped
  rw [called]
  rfl

end RegexRel.OneReader.ClosedRegistry.ParseFit
