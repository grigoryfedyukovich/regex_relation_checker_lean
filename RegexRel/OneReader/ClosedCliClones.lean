import RegexRel.OneReader.Cell
import RegexRel.OneReader.ValueCallSites
import RegexRel.SourceMatch.ProcessPinCalls

/-! The Forward selection accessor calls the library Option clone with a
live reference to None. Its E3 callback protocol therefore carries no
first-party request. The static incoming sites identify the only way this
route could enter either of the two derived clone bodies. -/

namespace RegexRel.OneReader.ClosedCli
open ValueMemory (CallRecord runCalls)
open RegexRel.SourceMatch.ProcessPin.Calls (Ref Site sites)
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option cbv.maxSteps 2000000

def selectionClone : Nat := 67787
def probeClone : Nat := 66940
def accessor : Nat := 8672

/-- Callback part of the E3 Option::clone contract. A Some payload is cloned
once. The None arm has no payload or callback. -/
def selectionCloneRequests (s : Store) : List Val → Option (List Nat)
  | [loan] => match receiver s loan with
    | some (none,.node "None" []) => some []
    | some (none,.node "Some" [_]) => some [selectionClone]
    | _ => none
  | _ => none

def accessorCode : List Code :=
  [⟨[(⟨5,[]⟩,.ref ⟨1,[.deref,.field 2]⟩)],
      .call ⟨4,[]⟩ Cell.borrowName [.at ⟨5,[]⟩] 1⟩,
   ⟨[(⟨3,[]⟩,.ref ⟨4,[]⟩)],
      .call ⟨2,[]⟩ Cell.derefName [.at ⟨3,[]⟩] 2⟩,
   ⟨[],.call ⟨0,[]⟩ Cell.cloneName [.at ⟨2,[]⟩] 3⟩,
   ⟨[],.drop ⟨4,[]⟩ 4⟩,
   ⟨[],.ret⟩]

private theorem dropFast (pre source : String) :
    drop? pre source =
      if pre.toList.isPrefixOf source.toList then some (String.ofList (source.toList.drop pre.length))
      else none := by
  have condition : source.startsWith pre = pre.toList.isPrefixOf source.toList := by
    apply Bool.eq_iff_iff.mpr
    exact String.startsWith_string_iff.trans List.isPrefixOf_iff_prefix.symm
  have rest : (source.drop pre.length).copy = String.ofList (source.toList.drop pre.length) := by
    rw [← String.toList_copy_drop, String.ofList_toList]
  simp only [drop?, condition, rest]

private theorem cutFast (suf source : String) :
    cut? suf source =
      if suf.toList.isSuffixOf source.toList then
        some (String.ofList (source.toList.take (source.length - suf.length)))
      else none := by
  have condition : source.endsWith suf = suf.toList.isSuffixOf source.toList := by
    apply Bool.eq_iff_iff.mpr
    rw [String.endsWith_eq_endsWith_toSlice, String.Slice.endsWith_string_iff]
    simp
  have rest : (source.dropEnd suf.length).copy =
      String.ofList (source.toList.take (source.length - suf.length)) := by
    rw [← @String.length_toList source, ← String.toList_copy_dropEnd, String.ofList_toList]
  simp only [cut?, condition, rest]

attribute [local cbv_eval] dropFast cutFast
theorem accessor_compiled : compile Cell.selectionCapture.text = some accessorCode := by
  cbv

def accessorInitial (seed : Store) (inner : Val) : Store :=
  (seed.set 10 (Cell.backendValue inner (.node "Forward" []) .free none)).set 1 (.ref 10 [])

def accessorRequests (c : CallRecord) : Option (List Nat) :=
  if c.name == Cell.cloneName then selectionCloneRequests c.caller c.args else some []

def accessorAudit (img : Array String) (seed : Store) (inner : Val) : Option (Val × List Nat) := do
  guard (Cell.selectionCapture.check img)
  let code ← compile Cell.selectionCapture.text
  let (out,calls) ← runCalls Cell.world code 5 0 (accessorInitial seed inner)
  let requested ← calls.mapM accessorRequests
  return (out 0,requested.flatten)

/-- The checked accessor returns None and its actual call records require
no selection clone and no transitive probe clone, for any caller seed or
concrete inner receiver value. -/
theorem accessor_audit_empty {img : Array String} (gate : Cell.selectionCapture.check img = true)
    (seed : Store) (inner : Val) :
    accessorAudit img seed inner = some (.node "None" [],[]) := by
  simp only [accessorAudit,guard,gate,ite_true,accessor_compiled,Bind.bind,Option.bind_some]
  rfl

abbrev BodyKey := Bool × Nat

def refKey : Ref → BodyKey
  | .pin line => (true,line)
  | .cli line => (false,line)

def incoming (target : BodyKey) : List (BodyKey × Nat) :=
  sites.filterMap fun site =>
    if (site.callees.map refKey).contains target then some (refKey site.source,site.pc) else none

theorem selection_ingress : incoming (true,selectionClone) = [((true,accessor),2)] := by
  decide +kernel

theorem probe_ingress : incoming (true,probeClone) = [((true,selectionClone),2),((true,selectionClone),3)] := by
  decide +kernel

theorem incoming_of_callee {site : Site} {callee : Ref}
    (inside : site ∈ sites) (target : callee ∈ site.callees) :
    (refKey site.source,site.pc) ∈ incoming (refKey callee) := by
  apply List.mem_filterMap.mpr
  refine ⟨site,inside,?_⟩
  have occurs : (site.callees.map refKey).contains (refKey callee) = true :=
    List.contains_iff_mem.mpr (List.mem_map_of_mem target)
  simp only [occurs,ite_true]

/-- When a call is actually made to either derived clone, its immediate
caller must be the accessor's Option callback or the selection clone
itself. -/
theorem orientation_clone_ingress {site : Site} {callee : Ref}
    (inside : site ∈ sites) (target : callee ∈ site.callees)
    (isClone : refKey callee = (true,selectionClone) ∨ refKey callee = (true,probeClone)) :
    (refKey site.source = (true,accessor) ∧ site.pc = 2) ∨
      (refKey site.source = (true,selectionClone) ∧ (site.pc = 2 ∨ site.pc = 3)) := by
  have ingress := incoming_of_callee inside target
  rcases isClone with hit|hit
  · left
    simpa [hit,selection_ingress] using ingress
  · right
    simp [hit,probe_ingress] at ingress
    rcases ingress with ⟨src,pc⟩|⟨src,pc⟩
    · exact ⟨src,.inl pc⟩
    · exact ⟨src,.inr pc⟩

/-- An ingress into the first derived clone on an ordinary Forward route
would have to use the accessor's E3 request list, which is empty. A
first ingress into the probe clone would already require that first
derived clone as its caller. -/
theorem no_first_orientation_clone {img : Array String}
    (gate : Cell.selectionCapture.check img = true) (seed : Store) (inner : Val)
    {site : Site} {callee : Ref} {result : Val} {requests : List Nat}
    (inside : site ∈ sites) (target : callee ∈ site.callees)
    (first : refKey site.source ≠ (true,selectionClone))
    (forwardCallback : refKey site.source = (true,accessor) → site.pc = 2 →
      accessorAudit img seed inner = some (result,requests) ∧ callee.line ∈ requests) :
    refKey callee ≠ (true,selectionClone) ∧ refKey callee ≠ (true,probeClone) := by
  apply not_or.mp
  intro clone
  rcases orientation_clone_ingress inside target clone with ⟨source,pc⟩|⟨source,_⟩
  · obtain ⟨audit,requested⟩ := forwardCallback source pc
    rw [accessor_audit_empty gate seed inner] at audit
    have empty := (Prod.mk.inj (Option.some.inj audit)).2
    rw [← empty] at requested
    exact List.not_mem_nil requested
  · exact first source

end RegexRel.OneReader.ClosedCli
