import RegexRel.OneReader.ClosedCliClones

/-! The Forward constructor and accessor execute checked captures. In an
actual call-tree model, the image's ingress census and the library
Option::clone contract connect those executions to nested reachability. -/

namespace RegexRel.OneReader.ClosedCli
open RegexRel.SourceMatch.ProcessPin.Calls (Ref Site sites)

abbrev AccessorResult := Val × List Nat

/-- The live receiver of the ordinary Forward accessor. The loan points
to the constructor's free, None-initialized selection cell. -/
def ForwardAccessorReceiver (caller : Store) (recv : Val) : Prop :=
  ∃ trait inner, receiver caller recv =
    some (some trait, Cell.backendValue inner (.node "Forward" []) .free none)

def selectionAudit (img : Array String) (caller : Store) (recv : Val) : Option AccessorResult := do
  let (some _,.node "OrientedBackend" [inner,.node "Forward" [],
    .node "RefCell" [.node "Free" [],.node "None" []]]) ← receiver caller recv | none
  accessorAudit img (fun _ => .released) inner

theorem selection_audit_forward {img caller recv}
    (checked : Cell.selectionCapture.check img = true)
    (live : ForwardAccessorReceiver caller recv) :
    selectionAudit img caller recv = some (.node "None" [],[]) := by
  obtain ⟨_,inner,read⟩ := live
  rw [selectionAudit,read]
  exact accessor_audit_empty checked _ inner

theorem forward_constructor {img : Array String} (checked : Cell.newCapture.check img = true)
    (seed : Store) (inner : Val) :
    (Cell.runChecked Cell.newCapture img 2 ((seed.set 1 inner).set 2 (.node "Forward" []))).map
        (· 0) = some (Cell.backendValue inner (.node "Forward" []) .free none) := by
  rw [Cell.runChecked_eq _ _ _ _ checked]
  exact Cell.new_exact seed inner (.node "Forward" [])

theorem constructor_selection_no_clone {img : Array String}
    (ctor : Cell.newCapture.check img = true) (accessor : Cell.selectionCapture.check img = true)
    (seed : Store) (inner : Val) (root : Nat) :
    ((Cell.runChecked Cell.newCapture img 2 ((seed.set 1 inner).set 2 (.node "Forward" []))).bind
      (fun out => selectionAudit img (seed.set root (out 0)) (.dynRef "regexrel::RelationBackend" root []))) =
        some (.node "None" [],[]) := by
  have constructed := forward_constructor ctor seed inner
  cases ready : Cell.runChecked Cell.newCapture img 2 ((seed.set 1 inner).set 2 (.node "Forward" [])) with
  | none => simp [ready] at constructed
  | some out =>
    rw [ready] at constructed
    have owner : out 0 = Cell.backendValue inner (.node "Forward" []) .free none :=
      Option.some.inj constructed
    change selectionAudit img (seed.set root (out 0)) (.dynRef "regexrel::RelationBackend" root []) = _
    apply selection_audit_forward accessor
    refine ⟨"regexrel::RelationBackend",inner,?_⟩
    simp [receiver,sub,Store.set,owner]

/-- The relevant part of the checked-image and call-resolution assumptions.
Every actual ingress to either pinned derived clone has a corresponding
site in the process census. Only those two target rows are required. -/
def OrientationCloneIngressConforms (actual : Ref → Ref → Prop) : Prop :=
  ∀ {source target}, actual source target →
    (refKey target = (true,selectionClone) ∨ refKey target = (true,probeClone)) →
      ∃ site ∈ sites, site.source = source ∧ target ∈ site.callees

/-- E3 for the first-party callbacks emitted by the accessor's Option clone.
The supplied E4-V receiver denotes the live ordinary Forward cell. -/
def ForwardOptionCloneCallbacks (img : Array String) (actual : Ref → Ref → Prop) : Prop :=
  ∀ {target}, actual (.pin accessor) target →
    refKey target = (true,selectionClone) →
      ∃ caller recv out requests, ForwardAccessorReceiver caller recv ∧
        selectionAudit img caller recv = some (out,requests) ∧ target.line ∈ requests

inductive Reached (actual : Ref → Ref → Prop) (root : Ref) : Ref → Prop
  | entry : Reached actual root root
  | call {source target : Ref} : Reached actual root source → actual source target → Reached actual root target

/-- Every path of actual calls from a CLI body excludes both derived
orientation clones. The proof uses the pinned clone ingress census and
the live Forward accessor's E3 callback requests at the unique ingress. -/
theorem forward_clones_unreachable {img : Array String} {actual : Ref → Ref → Prop}
    (checked : Cell.selectionCapture.check img = true)
    (ingress : OrientationCloneIngressConforms actual)
    (callbacks : ForwardOptionCloneCallbacks img actual)
    {mainLine : Nat} {target : Ref} (reached : Reached actual (.cli mainLine) target) :
    refKey target ≠ (true,selectionClone) ∧ refKey target ≠ (true,probeClone) := by
  induction reached with
  | entry => simp [refKey]
  | @call source target _ called previous =>
    apply not_or.mp
    intro derived
    obtain ⟨site,membership,root,callee⟩ := ingress called derived
    rcases orientation_clone_ingress membership callee derived with ⟨origin,_⟩|⟨origin,_⟩
    · have fromAccessor : source = .pin accessor := by
        rw [root] at origin
        cases source with
        | pin line => exact congrArg Ref.pin (congrArg Prod.snd origin)
        | cli line => simp [refKey] at origin
      have optionCall : actual (.pin accessor) target := by simpa only [fromAccessor] using called
      have selects : refKey target = (true,selectionClone) := by
        rcases derived with selects|probes
        · exact selects
        · have impossible := incoming_of_callee membership callee
          rw [probes,probe_ingress] at impossible
          have uniqueSource : refKey site.source = (true,selectionClone) := by
            simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at impossible
            rcases impossible with ⟨src,_⟩|⟨src,_⟩ <;> exact src
          rw [uniqueSource] at origin
          have invalid : (true,selectionClone) ≠ (true,accessor) := by decide +kernel
          exact False.elim (invalid origin)
      obtain ⟨caller,recv,result,requests,live,audited,requested⟩ := callbacks optionCall selects
      rw [selection_audit_forward checked live] at audited
      have empty := (Prod.mk.inj (Option.some.inj audited)).2
      rw [← empty] at requested
      exact List.not_mem_nil requested
    · apply previous.1
      rwa [root] at origin

end RegexRel.OneReader.ClosedCli
