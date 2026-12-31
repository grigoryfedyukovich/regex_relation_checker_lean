import RegexRel.OneReader.ClosedCliCloneProtocol
import RegexRel.OneReader.ClosedRegistry
import RegexRel.OneReader.ValueCallSites
import RegexRel.OneReader.NoClonesReplay

/-! Execute the accessor's own pinned body on a receiver read from the
Forward CLI. The E3 clone service is a typed protocol. Its Some branch
really requests the payload clone. The actual instruction receives None. -/
namespace RegexRel.OneReader.ClosedCli
open ClosedCallbacks (Protocol Invoke)
open ClosedRegistry (Policy)
open ValueMemory (CallRecord CallbackRequest Frame Memory runCalls)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def selectionMethod : String := "<dyn RelationBackend as RelationBackend>::orientation_selection"

structure SelectionReceiver where
  caller : Store
  operand : Val
  tag : String
  inner : Val
  live : receiver caller operand =
    some (some tag,Cell.backendValue inner (.node "Forward" []) .free none)

namespace SelectionReceiver

def resolve (s : Store) (v : Val) : Option SelectionReceiver :=
  match h : receiver s v with
  | some (some tag,.node "OrientedBackend" [inner,.node "Forward" [],
      .node "RefCell" [.node "Free" [],.node "None" []]]) =>
    some ⟨s,v,tag,inner,h⟩
  | _ => none

theorem resolve_live {s v tag inner}
    (live : receiver s v = some (some tag, Cell.backendValue inner (.node "Forward" []) .free none)) :
    resolve s v = some ⟨s,v,tag,inner,live⟩ := by
  unfold resolve
  split
  · rename_i tag' inner' got
    have same := Option.some.inj (got.symm.trans live)
    obtain ⟨tagEq,valueEq⟩ := Prod.mk.inj same
    cases Option.some.inj tagEq
    have innerEq : inner' = inner := by
      change Val.node "OrientedBackend" [inner',Val.node "Forward" [],
        Val.node "RefCell" [Val.node "Free" [],Val.node "None" []]] =
          Val.node "OrientedBackend" [inner,Val.node "Forward" [],
            Val.node "RefCell" [Val.node "Free" [],Val.node "None" []]] at valueEq
      simpa only [Val.node.injEq,List.cons.injEq,and_self,and_true,true_and] using valueEq
    subst inner'
    rfl
  · have shape : receiver s v = some (some tag, Val.node "OrientedBackend"
        [inner,Val.node "Forward" [],Val.node "RefCell" [Val.node "Free" [],Val.node "None" []]]) := live
    simp_all

def owner (r : SelectionReceiver) : Val :=
  Cell.backendValue r.inner (.node "Forward" []) .free none

def initial (r : SelectionReceiver) : Store := accessorInitial (fun _ => .released) r.inner

def frame (r : SelectionReceiver) (finish : Store → Option (Val × Store)) : Frame :=
  ⟨0,accessorCode,5,0,r.initial,finish⟩

end SelectionReceiver

def accessorPolicy : Policy :=
  ⟨fun n => n == orientationSelectionCloneName,
   fun n => n == Cell.cloneName,
   fun n => [Cell.borrowName,Cell.derefName,"@drop"].contains n⟩

def accessorProtocol (context : Nat) (name : String) (args : List Val) (s : Store) : Protocol :=
  if name = Cell.cloneName then optionSelectionClone context args s else .refuse

theorem accessorProtocol_none {context s root path}
    (noneRead : sub (s root) path = some (.node "None" [])) :
    accessorProtocol context Cell.cloneName [.ref root path] s =
      .returnValue (.node "None" []) s := by
  simp [accessorProtocol,optionSelectionClone_none noneRead]

theorem accessorProtocol_some {context s root path payload}
    (someRead : sub (s root) path = some (.node "Some" [payload])) :
    accessorProtocol context Cell.cloneName [.ref root path] s =
      .request context orientationSelectionCloneName [.ref root (path ++ [0])] s
        (fun copied after => .returnValue (.node "Some" [copied]) after) := by
  simp [accessorProtocol,optionSelectionClone_some someRead]

def accessorWorld (invoke : Nat → Invoke) : World :=
  {Cell.world with call := fun name args s =>
    if accessorPolicy.wrapper name then
      ((accessorProtocol 0 name args s).scope 0 accessorPolicy.child).answer invoke
    else if accessorPolicy.outside name then Cell.service name args s else none}

private def optionOperands (c : CallRecord) : Option (Nat × List Val × Option Val) :=
  if c.name = Cell.cloneName then
    some (c.pc,c.args,match c.args with | [.ref root path] => sub (c.caller root) path | _ => none)
  else none

theorem reached_option_operand {seed inner out calls} {c : CallRecord}
    (ran : runCalls Cell.world accessorCode 5 0 (accessorInitial seed inner) = some (out,calls))
    (mem : c ∈ calls) (name : c.name = Cell.cloneName) :
    c.pc = 2 ∧ c.args = [.ref 4 [1]] ∧ sub (c.caller 4) [1] = some (.node "None" []) := by
  have audited : (runCalls Cell.world accessorCode 5 0 (accessorInitial seed inner)).map
      (fun p => p.2.filterMap optionOperands) = some [(2,[.ref 4 [1]],some (.node "None" []))] := rfl
  rw [ran] at audited
  have appears : (c.pc,c.args,(match c.args with
      | [.ref root path] => sub (c.caller root) path
      | _ => none)) ∈ calls.filterMap optionOperands :=
    List.mem_filterMap.mpr ⟨c,mem,by simp [optionOperands,name]⟩
  have result : calls.filterMap optionOperands = [(2,[.ref 4 [1]],some (.node "None" []))] :=
    Option.some.inj audited
  rw [result,List.mem_singleton] at appears
  obtain ⟨pc,pair⟩ := Prod.mk.inj appears
  obtain ⟨args,read⟩ := Prod.mk.inj pair
  rw [args] at read
  exact ⟨pc,args,read⟩

private theorem accessor_clone_agrees {invoke : Nat → Invoke} {s : Store} {root path}
    (read : sub (s root) path = some (.node "None" [])) :
    (accessorWorld invoke).call Cell.cloneName [.ref root path] s =
      Cell.service Cell.cloneName [.ref root path] s := by
  change ((accessorProtocol 0 Cell.cloneName [.ref root path] s).scope 0
    accessorPolicy.child).answer invoke = _
  rw [accessorProtocol_none read]
  change some (.node "None" [],s) =
    match sub (s root) path with
    | some (.node "None" []) => some (Cell.selection none,s)
    | some (.node "Some" [v]) => some (Cell.selection (some v),s)
    | _ => none
  rw [read]
  rfl

private theorem accessor_calls_exact (r : SelectionReceiver) :
    ∃ out calls, runCalls Cell.world accessorCode 5 0 r.initial = some (out,calls) := by
  have finish := Cell.orientation_selection_exact (fun _ => .released) r.inner (.node "Forward" [])
    .free none (by decide)
  simp only [Cell.runText,accessor_compiled,Option.bind_some] at finish
  obtain ⟨out,ran,_⟩ := Option.map_eq_some_iff.mp finish
  obtain ⟨calls,audited,_⟩ := ValueMemory.runCalls_exists ran
  exact ⟨out,calls,audited⟩

theorem accessorWorld_calls (r : SelectionReceiver) (invoke : Nat → Invoke) :
    runCalls (accessorWorld invoke) accessorCode 5 0 r.initial =
      runCalls Cell.world accessorCode 5 0 r.initial := by
  obtain ⟨out,calls,ran⟩ := accessor_calls_exact r
  rw [ran]
  have agreement : ClosedRegistry.SameOps Cell.world (accessorWorld invoke) := ⟨rfl,rfl⟩
  apply agreement.replayRecords ran
  intro c mem
  have baseline := ValueMemory.runCalls_exact ran c mem
  have named := ValueMemory.runCalls_name_in_code ran mem
  change c.name ∈ [Cell.borrowName,Cell.derefName,Cell.cloneName,"@drop"] at named
  simp only [List.mem_cons,List.not_mem_nil,or_false] at named
  unfold CallRecord.Exact at baseline ⊢
  rcases named with name|name|name|name
  · rw [name] at baseline ⊢
    exact baseline
  · rw [name] at baseline ⊢
    exact baseline
  · obtain ⟨_,args,read⟩ := reached_option_operand ran mem name
    rw [name,args,accessor_clone_agrees read]
    simpa only [name,args,Cell.world] using baseline
  · rw [name] at baseline ⊢
    exact baseline

theorem accessorWorld_return (r : SelectionReceiver) (invoke : Nat → Invoke) :
    (run (accessorWorld invoke) accessorCode 5 0 r.initial).map Cell.observeAccessor =
      some (.node "None" [],r.owner,.released,none) := by
  have base := Cell.orientation_selection_exact (fun _ => .released) r.inner (.node "Forward" [])
    .free none (by decide)
  simp only [Cell.runText,accessor_compiled,Option.bind_some] at base
  have eq := congrArg (Option.map Prod.fst) (accessorWorld_calls r invoke)
  rw [ValueMemory.runCalls_erased,ValueMemory.runCalls_erased] at eq
  rw [eq]
  exact base

/-- The records come from the same checked code and actual operand as
the report attaches to its live selection method. -/
theorem checked_accessorWorld_calls (r : SelectionReceiver) {img : Array String}
    (gate : Cell.selectionCapture.check img = true) (invoke : Nat → Invoke) :
    runCalls (accessorWorld invoke) accessorCode 5 0 r.initial =
      checkedSelectionCalls img r.caller r.operand := by
  rw [checkedSelectionCalls_forward gate r.live,accessorWorld_calls]
  rfl

theorem checked_accessorWorld_result (r : SelectionReceiver) {img : Array String}
    (gate : Cell.selectionCapture.check img = true) (invoke : Nat → Invoke) :
    (run (accessorWorld invoke) accessorCode 5 0 r.initial).map Cell.observeAccessor =
      RelationCli.invokeSelection img r.caller r.operand := by
  rw [accessorWorld_return r invoke,RelationCli.selection_exact gate r.live]
  rfl

theorem reached_selection_option {invoke : Nat → Invoke} {r : SelectionReceiver} {out calls}
    (ran : runCalls (accessorWorld invoke) accessorCode 5 0 r.initial = some (out,calls)) :
    ∃ c ∈ calls, c.name = Cell.cloneName ∧ c.pc = 2 ∧
      accessorProtocol accessor c.name c.args c.caller = .returnValue (.node "None" []) c.caller := by
  rw [accessorWorld_calls (r := r)] at ran
  have pcs : (runCalls Cell.world accessorCode 5 0 r.initial).map
      (fun p => p.2.map (fun c => (c.name,c.pc))) =
      some [(Cell.borrowName,0),(Cell.derefName,1),(Cell.cloneName,2),("@drop",3)] := rfl
  rw [ran] at pcs
  have enumerated : calls.map (fun c => (c.name,c.pc)) =
      [(Cell.borrowName,0),(Cell.derefName,1),(Cell.cloneName,2),("@drop",3)] :=
    Option.some.inj pcs
  have present : (Cell.cloneName,2) ∈ calls.map (fun c => (c.name,c.pc)) := by
    rw [enumerated]
    simp
  obtain ⟨c,mem,eq⟩ := List.mem_map.mp present
  obtain ⟨name,pc⟩ := Prod.mk.inj eq
  obtain ⟨_,args,read⟩ := reached_option_operand ran mem name
  refine ⟨c,mem,name,pc,?_⟩
  rw [name,args,accessorProtocol_none read]

/-- Any receipt at the executed Option call must be the return receipt.
The result comes from the live shared loan in the checked accessor. -/
theorem reached_option_receipt {State Ref : Type} {m : Memory State Ref}
    {invoke : Nat → Invoke} {r : SelectionReceiver} {out calls} {c : CallRecord}
    (ran : runCalls (accessorWorld invoke) accessorCode 5 0 r.initial = some (out,calls))
    (mem : c ∈ calls) (name : c.name = Cell.cloneName) {requests result final}
    (receipt : Protocol.Receipt m (accessorProtocol accessor c.name c.args c.caller)
      requests result final) :
    requests = [] ∧ result = .node "None" [] ∧ final = c.caller := by
  rw [accessorWorld_calls (r := r)] at ran
  obtain ⟨_,args,read⟩ := reached_option_operand ran mem name
  rw [name,args,accessorProtocol_none read] at receipt
  cases receipt
  exact ⟨rfl,rfl,rfl⟩

/-- Option cloning requests the ordinary first-party clone when there is
a payload. This uses the same protocol as the installed Forward arm. -/
theorem present_option_requests_clone {invoke : Nat → Invoke} {s : Store}
    {root path payload copied after}
    (read : sub (s root) path = some (.node "Some" [payload]))
    (called : invoke accessor orientationSelectionCloneName [.ref root (path ++ [0])] s =
      some (copied,after)) :
    (accessorProtocol accessor Cell.cloneName [.ref root path] s).run invoke =
      some (.node "Some" [copied], after,
      [⟨accessor,orientationSelectionCloneName,[.ref root (path ++ [0])],s,copied,after⟩]) := by
  rw [accessorProtocol_some read]
  simp [Protocol.run,called]

end RegexRel.OneReader.ClosedCli
