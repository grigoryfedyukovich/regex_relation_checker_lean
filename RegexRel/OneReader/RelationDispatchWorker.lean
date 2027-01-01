import RegexRel.OneReader.MatchCheckedEntry
import RegexRel.OneReader.RelationDispatchBodies
import RegexRel.OneReader.RelationSearchCode
import RegexRel.OneReader.RelationSearchWorldFacts
import RegexRel.OneReader.RelationValidatorCallerWorld

/-! Live relation worker dispatch through the captured trait and concrete
Automata implementations. The private callee frames carry literal operands;
read-only borrow paths continue to refer to the caller's original store.
Only the worker result and exact clock/drop journals cross back. -/
namespace RegexRel.OneReader.RelationDispatch
open RustSearchMachine (Query ProductQuery)
open RustNfaArena (Nfa)
open RelationSearch (Services proofWorld initial events clockSlot dropSlot kind graph deref)
open RelationValidatorCaller (workerJournal)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def backendOwner : Nat := 995
def backendRef : Val := .ref backendOwner []
def backendReceiver : Val := .dynRef "analysis::RelationBackend" backendOwner []
def backendValue : Val := .node "AutomataBackend" []
def isBackend : Option Val → Bool
  | some (.node "AutomataBackend" []) => true
  | _ => false

/-- These are the two observable E3 logs of the reached checked worker.
No model answer or witness is supplied. -/
def searchJournal (clocks drops : List Val) : Val :=
  .node "RelationWorkerJournal" [.node "Clock" clocks,.node "Drops" drops]

def workerRun (img : Array String) (svc : Services) (fuel : Nat) (q : Query)
    (cfg : Val) : Option (Val × Val) := do
  guard (RelationSearch.gate img q && (kind q).body.check img)
  let t ← (kind q).run img (proofWorld img q svc) fuel (initial q cfg)
  return (t 0,searchJournal (← events t clockSlot "Clock") (← events t dropSlot "Drops"))

theorem workerRun_exact {img svc fuel q cfg} (checked : RelationSearch.gate img q = true)
    (compiled : (kind q).body.check img = true) :
    workerRun img svc fuel q cfg =
    (run (proofWorld img q svc) (kind q).code fuel 0 (initial q cfg)).bind (fun t =>
      do return (t 0,searchJournal (← events t clockSlot "Clock") (← events t dropSlot "Drops"))) := by
  simp [workerRun,guard,checked,compiled,RelationSearchCapture.Kind.run_exact compiled]

/-- Read the actual graph and Config owners, then enter the pinned search
on that exact decoded packet. No graph, abstract result, or orientation
is an independent parameter of this service. -/
def callProduct (img : Array String) (svc : Services) (fuel : Nat) (caller : Store)
    (raw left right cfg : Val) : Option (Val × Val) := do
  let q ← RelationValidator.queryModel raw
  let l ← graph caller left
  let r ← graph caller right
  let c ← deref caller cfg
  workerRun img svc fuel (.product q l r) c

def callSingle (img : Array String) (svc : Services) (fuel : Nat) (caller : Store)
    (nfa cfg : Val) : Option (Val × Val) := do
  let g ← graph caller nfa
  let c ← deref caller cfg
  workerRun img svc fuel (.single g) c

theorem callProduct_exact {img svc fuel caller q l r cfg a b c}
    (left : graph caller a = some l) (right : graph caller b = some r)
    (config : deref caller c = some cfg) :
    callProduct img svc fuel caller (RelationValidator.queryValue q) a b c =
      workerRun img svc fuel (.product q l r) cfg := by
  simp [callProduct,RelationValidator.queryModel_exact,left,right,config]

theorem callSingle_exact {img svc fuel caller g cfg a c}
    (nfa : graph caller a = some g) (config : deref caller c = some cfg) :
    callSingle img svc fuel caller a c = workerRun img svc fuel (.single g) cfg := by
  simp [callSingle,nfa,config]

/-- New local frame has no alias with caller locals. All references remain
literal argument values and are dereferenced only against caller. -/
def locals (xs : List Val) : Store := fun i => if i = 0 then .released else xs[i-1]?.getD .released

def automataWorld (img : Array String) (svc : Services) (fuel : Nat) (caller : Store) : World :=
  ⟨fun _ => 0,fun _ => none,fun name args s =>
    match name,args with
    | "analysis::search_product",[q,l,r,c] =>
      (callProduct img svc fuel caller q l r c).map (fun (v,j) => (v,s.set workerJournal j))
    | "analysis::search_single",[g,c] =>
      (callSingle img svc fuel caller g c).map (fun (v,j) => (v,s.set workerJournal j))
    | _,_ => none⟩

def invokeChecked (body : ReportHelpers.CheckedBody) (img : Array String) (w : World) (s : Store) :
    Option (Val × Val) := do
  guard (body.check img)
  let code ← compile body.capture.text
  let t ← run w code 2 0 s
  return (t 0,t workerJournal)

def invokeBinaryAutomata (img : Array String) (svc : Services) (fuel : Nat) (caller : Store)
    (receiver q l r c : Val) : Option (Val × Val) := do
  guard (isBackend (deref caller receiver))
  invokeChecked binaryAutomata img (automataWorld img svc fuel caller) (locals [receiver,q,l,r,c])

def invokeEmptyAutomata (img : Array String) (svc : Services) (fuel : Nat) (caller : Store)
    (receiver g c : Val) : Option (Val × Val) := do
  guard (isBackend (deref caller receiver))
  invokeChecked emptyAutomata img (automataWorld img svc fuel caller) (locals [receiver,g,c])

theorem invokeBinaryAutomata_exact {img svc fuel caller receiver q l r c}
    (gate : binaryAutomata.check img = true) (recv : deref caller receiver = some backendValue) :
    invokeBinaryAutomata img svc fuel caller receiver q l r c = callProduct img svc fuel caller q l r c := by
  have compiled := ReportHelpers.CheckedBody.compiled gate
  simp [invokeBinaryAutomata,invokeChecked,gate,guard,compiled,recv,isBackend,backendValue]
  change (run (automataWorld img svc fuel caller) binaryAutomataCode 2 0
    (locals [receiver,q,l,r,c])).bind _ = _
  simp [binaryAutomataCode,RelationDispatch.invoke,RelationDispatch.arg,run,assignAll,
    End.next,Arg.eval,load,locate,walk,sub,put,store,automataWorld,locals,workerJournal]
  cases callProduct img svc fuel caller q l r c with
  | none => rfl
  | some ans => cases ans; rfl

theorem invokeEmptyAutomata_exact {img svc fuel caller receiver g c}
    (gate : emptyAutomata.check img = true) (recv : deref caller receiver = some backendValue) :
    invokeEmptyAutomata img svc fuel caller receiver g c = callSingle img svc fuel caller g c := by
  have compiled := ReportHelpers.CheckedBody.compiled gate
  simp [invokeEmptyAutomata,invokeChecked,gate,guard,compiled,recv,isBackend,backendValue]
  change (run (automataWorld img svc fuel caller) emptyAutomataCode 2 0
    (locals [receiver,g,c])).bind _ = _
  simp [emptyAutomataCode,RelationDispatch.invoke,RelationDispatch.arg,run,assignAll,
    End.next,Arg.eval,load,locate,walk,sub,put,store,automataWorld,locals,workerJournal]
  cases callSingle img svc fuel caller g c with
  | none => rfl
  | some ans => cases ans; rfl

def traitWorld (img : Array String) (svc : Services) (fuel : Nat) (caller : Store) : World :=
  ⟨fun _ => 0,fun _ => none,fun name args s =>
    match name,args with
    | "<Self as RelationBackend>::analyze_binary",[receiver,q,l,r,c] =>
      (invokeBinaryAutomata img svc fuel caller receiver q l r c).map (fun (v,j) => (v,s.set workerJournal j))
    | "<Self as RelationBackend>::analyze_empty",[receiver,g,c] =>
      (invokeEmptyAutomata img svc fuel caller receiver g c).map (fun (v,j) => (v,s.set workerJournal j))
    | _,_ => none⟩

def invokeBinaryTrait (img : Array String) (svc : Services) (fuel : Nat) (caller : Store)
    (receiver q le re l r c : Val) : Option (Val × Val) :=
  invokeChecked binaryTrait img (traitWorld img svc fuel caller) (locals [receiver,q,le,re,l,r,c])

def invokeEmptyTrait (img : Array String) (svc : Services) (fuel : Nat) (caller : Store)
    (receiver e g c : Val) : Option (Val × Val) :=
  invokeChecked emptyTrait img (traitWorld img svc fuel caller) (locals [receiver,e,g,c])

theorem invokeBinaryTrait_exact {img svc fuel caller receiver q le re l r c}
    (gate : binaryTrait.check img = true) :
    invokeBinaryTrait img svc fuel caller receiver q le re l r c =
      invokeBinaryAutomata img svc fuel caller receiver q l r c := by
  have compiled := ReportHelpers.CheckedBody.compiled gate
  simp [invokeBinaryTrait,invokeChecked,gate,guard,compiled]
  change (run (traitWorld img svc fuel caller) binaryTraitCode 2 0
    (locals [receiver,q,le,re,l,r,c])).bind _ = _
  simp [binaryTraitCode,RelationDispatch.invoke,RelationDispatch.arg,run,assignAll,
    End.next,Arg.eval,load,locate,walk,sub,put,store,traitWorld,locals,workerJournal]
  cases invokeBinaryAutomata img svc fuel caller receiver q l r c with
  | none => rfl
  | some ans => cases ans; rfl

theorem invokeEmptyTrait_exact {img svc fuel caller receiver e g c}
    (gate : emptyTrait.check img = true) :
    invokeEmptyTrait img svc fuel caller receiver e g c =
      invokeEmptyAutomata img svc fuel caller receiver g c := by
  have compiled := ReportHelpers.CheckedBody.compiled gate
  simp [invokeEmptyTrait,invokeChecked,gate,guard,compiled]
  change (run (traitWorld img svc fuel caller) emptyTraitCode 2 0
    (locals [receiver,e,g,c])).bind _ = _
  simp [emptyTraitCode,RelationDispatch.invoke,RelationDispatch.arg,run,assignAll,
    End.next,Arg.eval,load,locate,walk,sub,put,store,traitWorld,locals,workerJournal]
  cases invokeEmptyAutomata img svc fuel caller receiver g c with
  | none => rfl
  | some ans => cases ans; rfl

/-- The default forward receiver is selected from the live caller
packet. Only the pinned dyn trait identity and the concrete Automata
owner are admitted. Other dynamic names/operations refuse. -/
def installWorker (base : World) (img : Array String) (svc : Services) (fuel : Nat) : World :=
  {base with call := fun name args s =>
    match name,args with
    | "<dyn RelationBackend as RelationBackend>::analyze_binary_expr",[.dynRef "analysis::RelationBackend" root path,q,le,re,l,r,c] =>
      (invokeBinaryTrait img svc fuel s (.ref root path) q le re l r c).map (fun (v,j) => (v,s.set workerJournal j))
    | "<dyn RelationBackend as RelationBackend>::analyze_empty_expr",[.dynRef "analysis::RelationBackend" root path,e,g,c] =>
      (invokeEmptyTrait img svc fuel s (.ref root path) e g c).map (fun (v,j) => (v,s.set workerJournal j))
    | "<dyn RelationBackend as RelationBackend>::analyze_binary_expr",_ |
      "<dyn RelationBackend as RelationBackend>::analyze_empty_expr",_ => none
    | _,_ => base.call name args s}

theorem binaryDispatch_exact {base img svc fuel caller root path q le re l r c}
    (traitOk : binaryTrait.check img = true) (implOk : binaryAutomata.check img = true)
    (recv : deref caller (.ref root path) = some backendValue) :
    (installWorker base img svc fuel).call "<dyn RelationBackend as RelationBackend>::analyze_binary_expr"
      [.dynRef "analysis::RelationBackend" root path,q,le,re,l,r,c] caller =
      (callProduct img svc fuel caller q l r c).map (fun (v,j) => (v,caller.set workerJournal j)) := by
  simp only [installWorker]
  rw [invokeBinaryTrait_exact traitOk,invokeBinaryAutomata_exact implOk recv]

theorem emptyDispatch_exact {base img svc fuel caller root path e g c}
    (traitOk : emptyTrait.check img = true) (implOk : emptyAutomata.check img = true)
    (recv : deref caller (.ref root path) = some backendValue) :
    (installWorker base img svc fuel).call "<dyn RelationBackend as RelationBackend>::analyze_empty_expr"
      [.dynRef "analysis::RelationBackend" root path,e,g,c] caller =
      (callSingle img svc fuel caller g c).map (fun (v,j) => (v,caller.set workerJournal j)) := by
  simp only [installWorker]
  rw [invokeEmptyTrait_exact traitOk,invokeEmptyAutomata_exact implOk recv]

end RegexRel.OneReader.RelationDispatch
