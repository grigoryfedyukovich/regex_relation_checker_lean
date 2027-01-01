import RegexRel.OneReader.BuildRefusalWorld

namespace RegexRel.OneReader.BuildRefusal
open BuildRefusalCapture
open BuilderErrorMessage (Kind tag message)
open MatchRelA4BaseReport (Runtime)
open MatchRelA4MatchReport (modelBase)
open BaseReport (OpaqueValue)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def errorNumber : Kind → Nat
  | .stateLimit => 0 | .timeout => 1 | .depthLimit => 2

def branch : Kind → Nat
  | .stateLimit => 4 | .timeout => 3 | .depthLimit => 2

def branchCode : Kind → Code
  | .stateLimit => refusalCode[4] | .timeout => refusalCode[3] | .depthLimit => refusalCode[2]

def statusSlot : Kind → Nat
  | .stateLimit => 12 | .timeout => 13 | .depthLimit => 14

def selected (s : Store) (a : Input) : Store :=
  let t := (frame s a).set 11 (.nat (errorNumber a.kind))
  let u := t.set (statusSlot a.kind) (BaseReport.statusValue (statusOf a.kind))
  u.set 10 (.node "" [.str (idOf a.kind),BaseReport.statusValue (statusOf a.kind)])

def payloadArgs (s : Store) (a : Input) : Store :=
  let t := ((selected s a).set 8 (.str (idOf a.kind))).set 9 (BaseReport.statusValue (statusOf a.kind))
  let u := ((t.set 16 (.node "None" [])).set 17 (.node "None" [])).set 15 (BaseReport.outcomeValue (baseArgs a).outcome)
  (u.set 19 (.node "Unknown" [])).set 20 (.node "None" [])

def payloadFrame (s : Store) (a : Input) : Store :=
  (payloadArgs s a).set 21 (.str (message a.kind))

def baseFrame (s : Store) (a : Input) : Store :=
  let t := ((payloadFrame s a).set 22 (.nat a.left)).set 23 (BaseReport.optionValue .nat a.right)
  (t.set 24 (.nat a.parseElapsed)).set 25 (.nat a.buildElapsed)

def reportFrame (r : Runtime) (enc : OpaqueValue) (s : Store) (a : Input) : Store :=
  (baseFrame s a).set 18 (baseValue r enc a)

theorem runStep {w g pc s c next t} (fuel : Nat)
    (found : g[pc]? = some c) (live : c.last ≠ .ret)
    (moved : advance w c s = some (next,t)) :
    run w g (fuel+1) pc s = run w g fuel next t := by
  simp only [advance,Option.bind_eq_some_iff] at moved
  obtain ⟨m,body,step⟩ := moved
  simp [run,found,live,body,step]

theorem runStepNone {w g pc s c} (fuel : Nat)
    (found : g[pc]? = some c) (live : c.last ≠ .ret)
    (moved : advance w c s = none) : run w g (fuel+1) pc s = none := by
  unfold advance at moved
  rw [run,found]
  cases hb : assignAll w s c.body with
  | none => simp [hb]
  | some t =>
    rw [hb] at moved
    simp only [Option.bind_some] at moved
    simp [hb,live,moved]

theorem prefixRun {img} (msgOk : BuilderErrorMessage.check img = true)
    (r : Runtime) (enc : OpaqueValue) (s : Store) (a : Input) (fuel : Nat) :
    run (world img r enc) refusalCode (fuel+3) 0 (frame s a) =
      run (world img r enc) refusalCode fuel 6 (payloadFrame s a) := by
  let t := (frame s a).set 11 (.nat (errorNumber a.kind))
  have h0 : advance (world img r enc) refusalCode[0] (frame s a) = some (branch a.kind,t) := by
    rcases a with ⟨k,l,left,right,cfg,p,b⟩; cases k <;> rfl
  have h1 : advance (world img r enc) (branchCode a.kind) t = some (5,selected s a) := by
    rcases a with ⟨k,l,left,right,cfg,p,b⟩; cases k <;> rfl
  have at1 : refusalCode[branch a.kind]? = some (branchCode a.kind) := by
    cases a.kind <;> rfl
  have live1 : (branchCode a.kind).last ≠ .ret := by cases a.kind <;> decide
  have h5 : advance (world img r enc) refusalCode[5] (selected s a) = some (6,payloadFrame s a) := by
    have hass : assignAll (world img r enc) (selected s a) refusalCode[5].body = some (payloadArgs s a) := by
      rcases a with ⟨k,l,left,right,cfg,p,b⟩; cases k <;> rfl
    unfold advance; rw [hass]
    have err : payloadArgs s a 3 = BuilderErrorMessage.tag a.kind := by
      rcases a with ⟨k,l,left,right,cfg,p,b⟩; cases k <;> rfl
    change ((world img r enc).call "NfaBuildError::message" [payloadArgs s a 3] (payloadArgs s a)).bind
      (fun (v,t) => some (6,t.set 21 v)) = _
    rw [err]
    change ((BuilderErrorMessage.runMessage img (BuilderErrorMessage.tag a.kind)).bind
      (fun v => some (v,payloadArgs s a))).bind (fun (v,t) => some (6,t.set 21 v)) = _
    rw [BuilderErrorMessage.exact msgOk]; rfl
  rw [show fuel+3=(fuel+2)+1 by omega,runStep (fuel+2) rfl (by decide) h0,
    show fuel+2=(fuel+1)+1 by omega,runStep (fuel+1) at1 live1 h1,
    runStep fuel rfl (by decide) h5]

theorem baseAdvance {img} (baseOk : BaseReport.admitted img = true)
    (r : Runtime) (enc : OpaqueValue) (s : Store) (a : Input)
    (widths : BaseReport.WordInputs (baseArgs a)) :
    advance (world img r enc) refusalCode[6] (payloadFrame s a) =
      if (modelBase (baseArgs a)).total < 2^128 then some (7,reportFrame r enc s a) else none := by
  have hass : assignAll (world img r enc) (payloadFrame s a) refusalCode[6].body = some (baseFrame s a) := by
    rcases a with ⟨k,l,left,right,cfg,p,b⟩; cases k <;> rfl
  have args : [baseFrame s a 1,baseFrame s a 19,baseFrame s a 20,baseFrame s a 8,baseFrame s a 21,
      baseFrame s a 22,baseFrame s a 23,baseFrame s a 15,baseFrame s a 5,baseFrame s a 24,
      baseFrame s a 25,baseFrame s a 7] = BaseReport.argumentValues (baseArgs a) configRef := by
    rcases a with ⟨k,l,left,right,cfg,p,b⟩; cases k <;> rfl
  have cfg : receiver (baseFrame s a) configRef = some (none,BaseReport.configValue a.config) := by
    rcases a with ⟨k,l,left,right,cfg,p,b⟩; cases k <;> rfl
  unfold advance; rw [hass]
  change ((world img r enc).call "base_report" [baseFrame s a 1,baseFrame s a 19,baseFrame s a 20,
    baseFrame s a 8,baseFrame s a 21,baseFrame s a 22,baseFrame s a 23,baseFrame s a 15,
    baseFrame s a 5,baseFrame s a 24,baseFrame s a 25,baseFrame s a 7] (baseFrame s a)).bind
      (fun (v,t) => some (7,t.set 18 v)) = _
  rw [args]
  have callEq : (world img r enc).call "base_report" (BaseReport.argumentValues (baseArgs a) configRef) (baseFrame s a) =
      (BaseReport.invokeArgs img r enc (baseFrame s a) (BaseReport.argumentValues (baseArgs a) configRef)).bind
        (fun v => some (v,baseFrame s a)) := rfl
  rw [callEq]
  rw [BaseReport.invokeArgs_exact baseOk r enc (baseArgs a) (baseFrame s a) configRef cfg widths]
  rw [show (2:Nat)^128 = 340282366920938463463374607431768211456 from rfl]
  by_cases h : (modelBase (baseArgs a)).total < 340282366920938463463374607431768211456

  · rw [if_pos h,if_pos h]; rfl
  · rw [if_neg h,if_neg h]; rfl

end RegexRel.OneReader.BuildRefusal
