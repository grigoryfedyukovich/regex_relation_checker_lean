import RegexRel.OneReader.ClosedCliCloneImage
import RegexRel.OneReader.ClosedCallbackProtocol
import RegexRel.OneReader.RelationCliCell

/-! The typed E3 Option clone protocol reads the actual operand of the
checked accessor. A present value suspends on a first-party clone. The
Forward accessor supplies a loan of None and returns immediately. -/

namespace RegexRel.OneReader.ClosedCli
open ClosedCallbacks (Protocol Invoke)
open ValueMemory (CallbackRequest CallRecord runCalls Memory)
open RegexRel.SourceMatch.ProcessPin.Calls (Ref)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def orientationSelectionCloneName : String := "<OrientationSelection as Clone>::clone"

def optionSelectionClone (context : Nat) (args : List Val) (s : Store) : Protocol :=
  match args with
  | [.ref root path] =>
    match sub (s root) path with
    | some (.node "None" []) => .returnValue (.node "None" []) s
    | some (.node "Some" [_]) =>
      .request context orientationSelectionCloneName [.ref root (path ++ [0])] s
        (fun copied after => .returnValue (.node "Some" [copied]) after)
    | _ => .refuse
  | _ => .refuse

theorem optionSelectionClone_none {context s root path}
    (read : sub (s root) path = some (.node "None" [])) :
    optionSelectionClone context [.ref root path] s = .returnValue (.node "None" []) s := by
  simp [optionSelectionClone,read]

theorem optionSelectionClone_some {context s root path value}
    (read : sub (s root) path = some (.node "Some" [value])) :
    optionSelectionClone context [.ref root path] s =
      .request context orientationSelectionCloneName [.ref root (path ++ [0])] s
        (fun copied after => .returnValue (.node "Some" [copied]) after) := by
  simp [optionSelectionClone,read]

private def cloneOperand (c : CallRecord) : Option (List Val × Option Val) :=
  if c.name = Cell.cloneName then
    some (c.args, match c.args with | [.ref root path] => sub (c.caller root) path | _ => none)
  else none

/-- The call packet comes from the actual accessor terminator after both
borrow and dereference. Its option value is still reachable through the
live shared guard in slot 4. -/
theorem accessor_clone_operand {seed inner out calls}
    (ran : runCalls Cell.world accessorCode 5 0 (accessorInitial seed inner) = some (out,calls))
    {c : CallRecord} (inside : c ∈ calls) (named : c.name = Cell.cloneName) :
    c.args = [.ref 4 [1]] ∧ sub (c.caller 4) [1] = some (.node "None" []) := by
  have audited :
      (runCalls Cell.world accessorCode 5 0 (accessorInitial seed inner)).map
        (fun p => p.2.filterMap cloneOperand) = some [([.ref 4 [1]],some (.node "None" []))] := rfl
  rw [ran] at audited
  have final : calls.filterMap cloneOperand = [([.ref 4 [1]],some (.node "None" []))] :=
    Option.some.inj audited
  have occurs : (c.args,match c.args with | [.ref root path] => sub (c.caller root) path | _ => none) ∈
      calls.filterMap cloneOperand :=
    List.mem_filterMap.mpr ⟨c,inside,by simp [cloneOperand,named]⟩
  rw [final,List.mem_singleton] at occurs
  have args : c.args = [.ref 4 [1]] := congrArg Prod.fst occurs
  have read := congrArg Prod.snd occurs
  change (match c.args with | [.ref root path] => sub (c.caller root) path | _ => none) =
    some (.node "None" []) at read
  rw [args] at read
  exact ⟨args,read⟩

theorem accessor_clone_protocol {seed inner out calls}
    (ran : runCalls Cell.world accessorCode 5 0 (accessorInitial seed inner) = some (out,calls))
    {c : CallRecord} (inside : c ∈ calls) (named : c.name = Cell.cloneName) (context : Nat)
    {State Ref : Type} (m : Memory State Ref) {requests result final}
    (receipt : Protocol.Receipt m (optionSelectionClone context c.args c.caller) requests result final) :
    requests = [] ∧ result = .node "None" [] ∧ final = c.caller := by
  obtain ⟨args,read⟩ := accessor_clone_operand ran inside named
  rw [args,optionSelectionClone_none read] at receipt
  cases receipt
  exact ⟨rfl,rfl,rfl⟩

/-- The report's checked accessor uses the same initialized Forward
owner and the same read-only service world as the call audit. -/
theorem selection_audit_reports {img caller recv}
    (gate : Cell.selectionCapture.check img = true)
    (live : ForwardAccessorReceiver caller recv) :
    (selectionAudit img caller recv).map Prod.fst =
      (RelationCli.invokeSelection img caller recv).map Prod.fst := by
  obtain ⟨tag,inner,owner⟩ := live
  rw [selection_audit_forward gate ⟨tag,inner,owner⟩,
    RelationCli.selection_exact gate owner]
  rfl


/-- Read the checked accessor's complete call packets using the exact
same owner, frame and read-only world as the report invokes. -/
def checkedSelectionCalls (img : Array String) (caller : Store) (recv : Val) :
    Option (Store × List CallRecord) := do
  let (some _,owner) ← receiver caller recv | none
  guard (Cell.selectionCapture.check img)
  let code ← compile Cell.selectionCapture.text
  runCalls Cell.world code 5 0 (RelationCli.selectionFrame owner)

theorem checkedSelectionCalls_forward {img caller recv trait inner}
    (gate : Cell.selectionCapture.check img = true)
    (owner : receiver caller recv =
      some (some trait,Cell.backendValue inner (.node "Forward" []) .free none)) :
    checkedSelectionCalls img caller recv =
      runCalls Cell.world accessorCode 5 0 (accessorInitial (fun _ => .released) inner) := by
  rw [checkedSelectionCalls,owner]
  simp only [guard,gate,ite_true,accessor_compiled,Bind.bind,Option.bind_some]
  rfl

theorem checkedSelectionCalls_result {img caller recv trait owner}
    (gate : Cell.selectionCapture.check img = true)
    (bound : receiver caller recv = some (some trait,owner)) :
    (checkedSelectionCalls img caller recv).map (Cell.observeAccessor ∘ Prod.fst) =
      RelationCli.invokeSelection img caller recv := by
  rw [checkedSelectionCalls,RelationCli.invokeSelection,bound]
  change ((do
    guard (Cell.selectionCapture.check img)
    let code ← compile Cell.selectionCapture.text
    runCalls Cell.world code 5 0 (RelationCli.selectionFrame owner)).map
      (Cell.observeAccessor ∘ Prod.fst)) =
    (Cell.runChecked Cell.selectionCapture img 5 (RelationCli.selectionFrame owner)).map Cell.observeAccessor
  simp only [guard,gate,ite_true,accessor_compiled,Pure.pure,Bind.bind,Option.bind_some,
    Cell.runChecked_eq _ _ _ _ gate,Cell.runText,← Option.map_map,ValueMemory.runCalls_erased]

/-- E3 at an actual accessor callback edge identifies its request in the
receipt of the reached call. E4-V supplies the live Forward receiver
projected by the checked accessor frame. -/
def ForwardSelectionReceipts {State RefType : Type} (m : Memory State RefType)
    (pin : Array String) (actual : Ref → Ref → Prop) : Prop :=
  ∀ {target}, actual (.pin accessor) target → refKey target = (true,selectionClone) →
    ∃ (caller : Store) (recv : Val) (out : Store) (calls : List CallRecord) (c : CallRecord)
      (requests : List (CallbackRequest State)) (result : Val) (after : Store),
      ForwardAccessorReceiver caller recv ∧
      checkedSelectionCalls pin caller recv = some (out,calls) ∧
      c ∈ calls ∧ c.name = Cell.cloneName ∧
      Protocol.Receipt m (optionSelectionClone accessor c.args c.caller) requests result after ∧
      ∃ request ∈ requests, request.name = orientationSelectionCloneName

/-- The image census reduces all possible clone ingress to one accessor
callback or an already reached clone. Reading the actual receipt rules
out the accessor callback on the Forward route. -/
theorem forward_clones_unreachable_from_receipts {State RefType : Type} {m : Memory State RefType}
    {pin cli : Array String} {actual : Ref → Ref → Prop}
    (ingressGate : cloneIngressGate pin cli = true)
    (accessorGate : Cell.selectionCapture.check pin = true)
    (resolved : CloneCallSiteConformance pin cli actual)
    (callbacks : ForwardSelectionReceipts m pin actual)
    {root : Nat} {target : Ref} (reached : Reached actual (.cli root) target) :
    ∀ role : CloneRole, refKey target ≠ role.key := by
  refine current_forward_clones_unreachable ingressGate accessorGate resolved ?_ reached
  intro target called selected
  obtain ⟨caller,recv,out,calls,c,requests,result,after,live,audit,inside,named,
    receipt,request,member,_⟩ := callbacks called selected
  obtain ⟨trait,inner,owner⟩ := live
  rw [checkedSelectionCalls_forward accessorGate owner] at audit
  have empty := (accessor_clone_protocol audit inside named accessor m receipt).1
  rw [empty] at member
  exact (List.not_mem_nil member).elim

end RegexRel.OneReader.ClosedCli
