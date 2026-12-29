import RegexRel.OneReader.ClosedCallbacks

namespace RegexRel.OneReader.ClosedCallbacks
open ValueMemory (Memory CallbackRequest)

theorem Protocol.Receipt.scope {State Ref : Type} {m : Memory State Ref}
    {program requests out final} {id : Nat} {allowed : String → Bool}
    (receipt : Protocol.Receipt m program requests out final)
    (admitted : ∀ q ∈ requests, q.context = id ∧ allowed q.name = true) :
    Protocol.Receipt m (program.scope id allowed) requests out final := by
  induction receipt with
  | returned => exact .returned _ _
  | @requested q resume rest out final later ih =>
    have current := admitted q (by simp)
    have remainder := ih (fun child inside => admitted child (by simp [inside]))
    have resumed := Protocol.Receipt.requested (request := q) (resume := fun v s => (resume v s).scope id allowed) remainder
    simpa only [Protocol.scope, ite_eq_left current.2, current.1] using resumed

theorem Protocol.run_scope {program : Protocol} {invoke : Nat → Invoke} {id : Nat} {allowed : String → Bool}
    {out final requests}
    (ran : program.run invoke = some (out,final,requests))
    (admitted : ∀ q ∈ requests, q.context = id ∧ allowed q.name = true) :
    (program.scope id allowed).run invoke = some (out,final,requests) := by
  obtain ⟨receipt,answers⟩ := program.run_receipt invoke ran
  have admittedRun := (receipt.scope admitted).run_with (invoke := invoke) answers
  have normalize : requests.map (viewRequest ValueMemory.plain) = requests := by
    clear ran admitted receipt answers admittedRun
    induction requests with
    | nil => rfl
    | cons q rest ih =>
      have one : viewRequest ValueMemory.plain q = q := by cases q; rfl
      simp [one,ih]
  simpa [normalize] using admittedRun

/-- Adding the caller's admission policy preserves a successful wrapper
when the policy admits the checked first-party callback inventory. -/
theorem dispatch_admitted {format id invoke name args s out t requests} {allowed : String → Bool}
    (ran : dispatch format id invoke name args s = some (out,t,requests))
    (allowsChildren : ∀ child, isChildName child = true → allowed child = true) :
    ((program format id name args s).scope id allowed).run (fun _ => invoke) = some (out,t,requests) :=
  Protocol.run_scope ran (fun q inside =>
    let checked := dispatch_requests ran q inside
    ⟨checked.1, allowsChildren q.name checked.2.1⟩)

end RegexRel.OneReader.ClosedCallbacks
