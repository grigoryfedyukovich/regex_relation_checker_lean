import RegexRel.OneReader.RelationDispatchWorker
import RegexRel.OneReader.RelationFrontendWorld

/-! Full default forward public entry wrappers. Checked promotions supply
the Automata receiver, the actual wrapper performs the unsize, and the
callee is the actual checked core body rather than a result callback.
The return value and all four caller/worker/report/validator logs are
observed unchanged. -/
namespace RegexRel.OneReader.RelationDispatch

open RustSearchMachine (ProductQuery)
open MatchRelG3RawNfa (NativeConfig)
open ParserOuter (ConfigForm)
open RelationValidatorCaller (binaryBody binaryCode emptyBody emptyCode callerJournal
  validationJournal reportJournal workerJournal)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

structure Observation where
  result : Val
  callerDrops : Val
  validationDrops : Val
  reportDrops : Val
  worker : Val
  deriving Repr

def observe (s : Store) : Observation :=
  ⟨s 0,s callerJournal,s validationJournal,s reportJournal,s workerJournal⟩

def passBack (outer inner : Store) : Store :=
  let t := (outer.set callerJournal (inner callerJournal)).set validationJournal (inner validationJournal)
  (t.set reportJournal (inner reportJournal)).set workerJournal (inner workerJournal)

def binaryEntryFrame (s : Store) (q l r cfg receiver : Val) : Store :=
  let t := ((((s.set 1 q).set 2 l).set 3 r).set 4 (.ref 994 [])).set 994 cfg
  t.set backendOwner receiver

def emptyEntryFrame (s : Store) (pattern cfg receiver : Val) : Store :=
  (((s.set 1 pattern).set 2 (.ref 994 [])).set 994 cfg).set backendOwner receiver

def binaryEntered (s : Store) (q l r cfg : Val) : Store :=
  ((binaryEntryFrame s q l r cfg backendValue).set 6 backendRef).set 5 backendReceiver

def emptyEntered (s : Store) (pattern cfg : Val) : Store :=
  ((emptyEntryFrame s pattern cfg backendValue).set 4 backendRef).set 3 backendReceiver

def binaryRawInitial (s : Store) (q l r cfg backend : Val) : Store :=
  let t := ((((s.set 1 q).set 2 l).set 3 r).set 4 (.ref 994 [])).set 5 backend
  t.set 994 cfg

def emptyRawInitial (s : Store) (pattern cfg backend : Val) : Store :=
  (((s.set 1 pattern).set 2 (.ref 994 [])).set 3 backend).set 994 cfg

def binaryCoreInitial (s : Store) (q l r cfg : Val) : Store :=
  binaryRawInitial (binaryEntered s q l r cfg) q l r cfg backendReceiver

def emptyCoreInitial (s : Store) (pattern cfg : Val) : Store :=
  emptyRawInitial (emptyEntered s pattern cfg) pattern cfg backendReceiver

theorem binaryCoreInitial_frontend (s : Store) (cfg : NativeConfig) (form : ConfigForm)
    (q : ProductQuery) (l r : String) :
    binaryCoreInitial s (RelationValidator.queryValue q) (.str l) (.str r) (form.packet cfg) =
      RelationFrontend.initialBinary
        (binaryEntered s (RelationValidator.queryValue q) (.str l) (.str r) (form.packet cfg))
        cfg form q l r backendReceiver := rfl

theorem emptyCoreInitial_frontend (s : Store) (cfg : NativeConfig) (form : ConfigForm)
    (pattern : String) :
    emptyCoreInitial s (.str pattern) (form.packet cfg) =
      RelationFrontend.initialEmpty
        (emptyEntered s (.str pattern) (form.packet cfg)) cfg form pattern backendReceiver := rfl

theorem binaryEntered_preservation (s : Store) (q l r cfg : Val) :
    binaryEntered s q l r cfg backendOwner = backendValue ∧
    binaryEntered s q l r cfg callerJournal = s callerJournal ∧
    binaryEntered s q l r cfg validationJournal = s validationJournal ∧
    binaryEntered s q l r cfg reportJournal = s reportJournal ∧
    binaryEntered s q l r cfg workerJournal = s workerJournal := by
  simp [binaryEntered,binaryEntryFrame,backendOwner,callerJournal,validationJournal,reportJournal,
    workerJournal,Store.set]

theorem emptyEntered_preservation (s : Store) (pattern cfg : Val) :
    emptyEntered s pattern cfg backendOwner = backendValue ∧
    emptyEntered s pattern cfg callerJournal = s callerJournal ∧
    emptyEntered s pattern cfg validationJournal = s validationJournal ∧
    emptyEntered s pattern cfg reportJournal = s reportJournal ∧
    emptyEntered s pattern cfg workerJournal = s workerJournal := by
  simp [emptyEntered,emptyEntryFrame,backendOwner,callerJournal,validationJournal,reportJournal,
    workerJournal,Store.set]

def binaryEntryService (img : Array String) (core : World) (fuel : Nat) : World where
  tagNumber := fun _ => 0
  const name := if name = "analysis::analyze_binary::promoted[0]" then some backendRef else none
  call name args s :=
    match name,args with
    | "analyze_binary_with_backend",[q,l,r,.ref 994 [],b] => do
      guard (binaryBody.check img)
      let code ← compile binaryBody.capture.text
      let child ← run core code fuel 0 (binaryRawInitial s q l r (s 994) b)
      return (child 0,passBack s child)
    | _,_ => none

def emptyEntryService (img : Array String) (core : World) (fuel : Nat) : World where
  tagNumber := fun _ => 0
  const name := if name = "analysis::analyze_empty::promoted[0]" then some backendRef else none
  call name args s :=
    match name,args with
    | "analyze_empty_with_backend",[pattern,.ref 994 [],b] => do
      guard (emptyBody.check img)
      let code ← compile emptyBody.capture.text
      let child ← run core code fuel 0 (emptyRawInitial s pattern (s 994) b)
      return (child 0,passBack s child)
    | _,_ => none

def binaryPublicGate (img : Array String) : Bool :=
  binaryPublic.check img && binaryBody.check img && Promotions.check img #[] .binaryBackend

def emptyPublicGate (img : Array String) : Bool :=
  emptyPublic.check img && emptyBody.check img && Promotions.check img #[] .emptyBackend

def promotion (img : Array String) (s : Store) (id : Promotions.Id) : Option (Val × Val × Option Val) :=
  (Promotions.runChecked img #[] id s).map Promotions.observe

def runBinaryPublic (img : Array String) (core : World) (s : Store) (q l r cfg : Val)
    (fuel : Nat) : Option Observation := do
  guard (binaryPublicGate img)
  let (_,_,some receiver) ← promotion img s .binaryBackend | none
  let code ← compile binaryPublic.capture.text
  let out ← run (binaryEntryService img core fuel) code 2 0 (binaryEntryFrame s q l r cfg receiver)
  return observe out

def runEmptyPublic (img : Array String) (core : World) (s : Store) (pattern cfg : Val)
    (fuel : Nat) : Option Observation := do
  guard (emptyPublicGate img)
  let (_,_,some receiver) ← promotion img s .emptyBackend | none
  let code ← compile emptyPublic.capture.text
  let out ← run (emptyEntryService img core fuel) code 2 0 (emptyEntryFrame s pattern cfg receiver)
  return observe out

theorem runBinaryPublic_denied {img core s q l r cfg fuel} (bad : binaryPublicGate img = false) :
    runBinaryPublic img core s q l r cfg fuel = none := by simp [runBinaryPublic,guard,bad]

theorem runEmptyPublic_denied {img core s pattern cfg fuel} (bad : emptyPublicGate img = false) :
    runEmptyPublic img core s pattern cfg fuel = none := by simp [runEmptyPublic,guard,bad]

theorem runBinaryPublic_exact {img : Array String} (gate : binaryPublicGate img = true)
    (core : World) (s : Store) (q l r cfg : Val) (fuel : Nat) :
    runBinaryPublic img core s q l r cfg fuel =
      (run core binaryCode fuel 0 (binaryCoreInitial s q l r cfg)).map observe := by
  have gates : (binaryPublic.check img = true ∧ binaryBody.check img = true) ∧
      Promotions.check img #[] .binaryBackend = true := by
    simpa only [binaryPublicGate,Bool.and_eq_true] using gate
  have c1 := ReportHelpers.CheckedBody.compiled gates.1.1
  have c2 := ReportHelpers.CheckedBody.compiled gates.1.2
  have promo := Promotions.checked_exact img #[] .binaryBackend s gates.2
  change promotion img s .binaryBackend = some (_,_,some backendValue) at promo
  let a := binaryEntryFrame s q l r cfg backendValue
  let t := binaryEntered s q l r cfg
  let w := binaryEntryService img core fuel
  unfold runBinaryPublic
  rw [gate,promo]
  simp only [guard,ite_true,c1,Option.bind_some]
  change (run w binaryPublicCode 2 0 a).bind (fun out => some (observe out)) = _
  have step : run w binaryPublicCode 2 0 a =
      (w.call "analyze_binary_with_backend" [q,l,r,.ref 994 [],backendReceiver] t).bind
        (fun ans => some (ans.2.set 0 ans.1)) := by
    rw [run]
    change (do
      let v ← w.call "analyze_binary_with_backend" [q,l,r,.ref 994 [],backendReceiver] t
      let st ← store v.2 ⟨0,[]⟩ v.1
      pure (1,st)).bind (fun z => run w binaryPublicCode 1 z.1 z.2) = _
    simp [Option.bind_assoc,store,locate,put,run,binaryPublicCode,assignAll]
  rw [step]
  have config : t 994 = cfg := by simp [t,binaryEntered,binaryEntryFrame,backendOwner,Store.set]
  have child : w.call "analyze_binary_with_backend" [q,l,r,.ref 994 [],backendReceiver] t =
      (run core binaryCode fuel 0 (binaryCoreInitial s q l r cfg)).map (fun u => (u 0,passBack t u)) := by
    simp [w,binaryEntryService,gates.1.2,c2,guard,config,binaryCoreInitial,t]
    change ((run core binaryCode fuel 0 (binaryCoreInitial s q l r cfg)).bind (fun u => some (u 0,passBack t u))) =
      (run core binaryCode fuel 0 (binaryCoreInitial s q l r cfg)).map (fun u => (u 0,passBack t u))
    cases run core binaryCode fuel 0 (binaryCoreInitial s q l r cfg) <;> rfl
  rw [child]
  cases run core binaryCode fuel 0 (binaryCoreInitial s q l r cfg) with
  | none => rfl
  | some out => simp [observe,passBack,Store.set,callerJournal,validationJournal,reportJournal,workerJournal]

theorem runEmptyPublic_exact {img : Array String} (gate : emptyPublicGate img = true)
    (core : World) (s : Store) (pattern cfg : Val) (fuel : Nat) :
    runEmptyPublic img core s pattern cfg fuel =
      (run core emptyCode fuel 0 (emptyCoreInitial s pattern cfg)).map observe := by
  have gates : (emptyPublic.check img = true ∧ emptyBody.check img = true) ∧
      Promotions.check img #[] .emptyBackend = true := by
    simpa only [emptyPublicGate,Bool.and_eq_true] using gate
  have c1 := ReportHelpers.CheckedBody.compiled gates.1.1
  have c2 := ReportHelpers.CheckedBody.compiled gates.1.2
  have promo := Promotions.checked_exact img #[] .emptyBackend s gates.2
  change promotion img s .emptyBackend = some (_,_,some backendValue) at promo
  let a := emptyEntryFrame s pattern cfg backendValue
  let t := emptyEntered s pattern cfg
  let w := emptyEntryService img core fuel
  unfold runEmptyPublic
  rw [gate,promo]
  simp only [guard,ite_true,c1,Option.bind_some]
  change (run w emptyPublicCode 2 0 a).bind (fun out => some (observe out)) = _
  have step : run w emptyPublicCode 2 0 a =
      (w.call "analyze_empty_with_backend" [pattern,.ref 994 [],backendReceiver] t).bind
        (fun ans => some (ans.2.set 0 ans.1)) := by
    rw [run]
    change (do
      let v ← w.call "analyze_empty_with_backend" [pattern,.ref 994 [],backendReceiver] t
      let st ← store v.2 ⟨0,[]⟩ v.1
      pure (1,st)).bind (fun z => run w emptyPublicCode 1 z.1 z.2) = _
    simp [Option.bind_assoc,store,locate,put,run,emptyPublicCode,assignAll]
  rw [step]
  have config : t 994 = cfg := by simp [t,emptyEntered,emptyEntryFrame,backendOwner,Store.set]
  have child : w.call "analyze_empty_with_backend" [pattern,.ref 994 [],backendReceiver] t =
      (run core emptyCode fuel 0 (emptyCoreInitial s pattern cfg)).map (fun u => (u 0,passBack t u)) := by
    simp [w,emptyEntryService,gates.1.2,c2,guard,config,emptyCoreInitial,t]
    change ((run core emptyCode fuel 0 (emptyCoreInitial s pattern cfg)).bind (fun u => some (u 0,passBack t u))) =
      (run core emptyCode fuel 0 (emptyCoreInitial s pattern cfg)).map (fun u => (u 0,passBack t u))
    cases run core emptyCode fuel 0 (emptyCoreInitial s pattern cfg) <;> rfl
  rw [child]
  cases run core emptyCode fuel 0 (emptyCoreInitial s pattern cfg) with
  | none => rfl
  | some out => simp [observe,passBack,Store.set,callerJournal,validationJournal,reportJournal,workerJournal]

end RegexRel.OneReader.RelationDispatch
