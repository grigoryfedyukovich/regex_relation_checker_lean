import RegexRel.OneReader.RefusalFitStack
import RegexRel.OneReader.LiveRelationMachine

/-! Interface to the installed stack selector shared by relational and
membership refusal reports. Body admission checks the selected code and
arity. Invocation uses the machine's actual synchronous stack. -/
namespace RegexRel.OneReader.RefusalFit

open ClosedRegistry ClosedImage ValueMemory
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

def machineFor (cfg : Setup) (observed : Bool) : ClosedRegistry.Machine ClosedRegistry.Place :=
  if observed then LiveRelation.machine cfg else cfg.machine

def inside (cfg : Setup) (observed : Bool) (d : Nat) (name : String) : World :=
  (machineFor cfg observed).eval d (.direct name)

def BodyReady (cfg : Setup) (name : String) (code : List Code) (arity : Nat) : Prop :=
  ∃ b, directBody cfg.pin cfg.img name = some b ∧
    ClosedStack.selectedCode b = some code ∧
    parserTypedAuditGate b.capture cfg.img code = true ∧
    ClosedStack.arguments b (List.replicate arity Val.released) = true ∧
    Sync.available cfg.pin cfg.img name = true

def bodyGate (pin img : Array String) (name : String) (code : List Code) (arity : Nat) : Bool :=
  match directBody pin img name with
  | none => false
  | some b =>
    decide (ClosedStack.selectedCode b = some code) && parserTypedAuditGate b.capture img code &&
    ClosedStack.arguments b (List.replicate arity Val.released) && Sync.available pin img name

theorem body_ready {cfg : Setup} {name code arity}
    (h : bodyGate cfg.pin cfg.img name code arity = true) : BodyReady cfg name code arity := by
  unfold bodyGate at h
  split at h
  · contradiction
  · rename_i b hit
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨b,hit,h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem args_of_length {b : Body} {arity : Nat} {args : List Val}
    (accepted : ClosedStack.arguments b (List.replicate arity Val.released) = true)
    (len : args.length = arity) : ClosedStack.arguments b args = true := by
  simpa only [ClosedStack.arguments,List.length_replicate,len] using accepted

theorem ordinary_child (cfg : Setup) (observed : Bool) (caller : ClosedRegistry.Place)
    {n : String} (direct : caller.policy.child n = true) (same : LiveRelationJournal.kind n = none)
    (depth : Nat) (args : List Val) (s : Store) :
    ((machineFor cfg observed).eval (depth+1) caller).call n args s =
      (cfg.pick caller n args s).bind fun (f,c) => f.invoke (fun _ => (machineFor cfg observed).eval depth c) := by
  have policy : (machineFor cfg observed).policy = ClosedRegistry.Place.policy := by cases observed <;> rfl
  have noWrap := (Bool.not_eq_true' _).mp (Bool.and_eq_true_iff.mp direct).2
  have outside : caller.policy.outside n = false :=
    no_first_external _ (Bool.or_eq_true_iff.mpr (.inl (Bool.and_eq_true_iff.mp direct).1))
  have pick : (machineFor cfg observed).pick caller n args s = cfg.pick caller n args s := by
    cases observed
    · rfl
    · exact LiveRelation.unobserved_pick same
  simp only [ClosedRegistry.Machine.eval,ClosedRegistry.Machine.invoke,ClosedRegistry.Machine.select,policy,direct,noWrap,outside,pick,
    Bool.false_eq_true,↓reduceIte]

theorem ordinary_external (cfg : Setup) (observed : Bool) (name : String)
    {n : String} (external : nested.outside n = true) (same : LiveRelationJournal.kind name = none)
    (depth : Nat) (args : List Val) (s : Store) :
    (inside cfg observed depth name).call n args s = (cfg.base (.direct name)).call n args s := by
  have policy : (machineFor cfg observed).policy = ClosedRegistry.Place.policy := by cases observed <;> rfl
  have base : (machineFor cfg observed).base (.direct name) = cfg.base (.direct name) := by
    cases observed
    · rfl
    · exact LiveRelation.unobserved_direct same
  have noWrap : nested.wrapper n = false := (nested_external external).2.1
  cases depth <;> simp only [inside,ClosedRegistry.Machine.eval,policy,ClosedRegistry.Place.policy,noWrap,external,base,
    Bool.false_eq_true,↓reduceIte]

theorem standardPick_present (cfg : Setup) (caller : ClosedRegistry.Place) (n : String) (args : List Val) (s : Store)
    {body : Body} {code : List Code}
    (notWrapperChild : ClosedCallbacks.isChildName n = false)
    (noStatic : staticOwner n = none) (noTree : readsTree n = false) (noBuilder : builderAdaptName n = false) (noScalar : n ≠ scalarCallName)
    (loaded : directBody cfg.pin cfg.img n = some body) (lowered : ClosedStack.selectedCode body = some code)
    (gate : parserTypedAuditGate body.capture cfg.img code = true)
    (valid : ClosedStack.arguments body args = true) (space : Sync.available cfg.pin cfg.img n = true) :
    cfg.standardPick caller n args s =
      some (Sync.observeFrame caller.journalOwner n args s (ClosedStack.makeFrame body code cfg.fuel args s),.direct n) := by
  rw [Setup.standardPick_other _ _ noScalar,ClosedStack.select_present loaded lowered gate valid]
  simp [Sync.prepare,prepared_small noStatic noTree noBuilder,notWrapperChild,space]

theorem nestedPick_plain (cfg : Setup) (caller n : String) (args : List Val) (s : Store)
    {body : Body} {code : List Code}
    (notWrapperChild : ClosedCallbacks.isChildName n = false)
    (noStatic : staticOwner n = none) (noTree : readsTree n = false) (noBuilder : builderAdaptName n = false) (noScalar : n ≠ scalarCallName)
    (loaded : directBody cfg.pin cfg.img n = some body) (lowered : ClosedStack.selectedCode body = some code)
    (gate : parserTypedAuditGate body.capture cfg.img code = true)
    (valid : ClosedStack.arguments body args = true) (space : Sync.available cfg.pin cfg.img n = true)
    (notBackend : caller ≠ SyncWorker.backendName) (notWorker : caller ≠ SyncWorker.workerName) :
    cfg.pick (.direct caller) n args s = some (ClosedStack.makeFrame body code cfg.fuel args s,.direct n) := by
  change cfg.standardPick (.direct caller) n args s = _
  rw [standardPick_present cfg (.direct caller) n args s notWrapperChild noStatic noTree noBuilder noScalar loaded lowered gate valid space]
  simp [ClosedRegistry.Place.journalOwner,notBackend,notWorker,Sync.observeFrame]

end RegexRel.OneReader.RefusalFit
