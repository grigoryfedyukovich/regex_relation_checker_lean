import RegexRel.OneReader.ValueCallFrames

/-! Some E3 library calls invoke first-party closures, Hash/Eq or
formatters. A single child Frame cannot represent such a library call.
This extension separates the external protocol's ordered callback
requests (possibly zero or multiple) from the actual checked child
traces that discharge them. E3 supplies library protocol, not callback
answers. The concrete callback protocols remain outside E4-V. -/
namespace RegexRel.OneReader.ValueMemory
set_option maxRecDepth 22000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

structure CallbackRequest (State : Type) where
  context : Nat
  name : String
  args : List Val
  before : State
  result : Val
  after : State

def CallbackRequest.Exact {State Ref : Type} (m : Memory State Ref) (r : CallRegistry State)
    (request : CallbackRequest State) : Prop :=
  (r.world request.context).call request.name request.args (m.view request.before) =
    some (request.result,m.view request.after)

/-- The wrapper protocol identifies the ordered library request/response
sequence, including every callback and its inputs. The fit law can use
only callback answers proved by the recursive trace. -/
structure CallbackRegistry (State : Type) where
  permitted : Nat → String → Bool
  trace : Nat → State → String → List Val → List (CallbackRequest State) → Val → State → Prop

structure CallbackFit {State Ref : Type} (m : Memory State Ref) (r : CallRegistry State)
    (wrappers : CallbackRegistry State) : Prop where
  barrier : ∀ id name, wrappers.permitted id name = true →
    r.firstParty id name = true ∧ r.externalAllowed id name = false
  noDirect : ∀ id name args s, wrappers.permitted id name = true → r.select id name args s = none
  fit : ∀ id name args x requests out y, wrappers.permitted id name = true →
    wrappers.trace id x name args requests out y →
    (∀ request ∈ requests, request.Exact m r) →
    (r.world id).call name args (m.view x) = some (out,m.view y)

variable {State Ref : Type}

def CallbackBound (m : Memory State Ref) (box : BoxAccess m) (r : CallRegistry State)
    (childCalls : Nat → CallTrace State) (request : CallbackRequest State) : Prop :=
  ∃ f start finished,
    r.firstParty request.context request.name = true ∧
    r.select request.context request.name request.args (m.view request.before) = some f ∧
    m.view start = f.initial ∧
    RunTrace m box (r.world f.callee) (childCalls f.callee) f.code f.fuel f.pc start finished ∧
    f.finish (m.view finished) = some (request.result,m.view request.after)

theorem CallbackBound.project {m : Memory State Ref} {box : BoxAccess m} {r : CallRegistry State}
    {childCalls : Nat → CallTrace State} {request}
    (mem : E4V m) (fit : RegistryFit m r)
    (children : ∀ id, CallProjection m (r.world id) (childCalls id))
    (bound : CallbackBound m box r childCalls request) : request.Exact m r := by
  obtain ⟨f,start,finished,first,selected,initial,trace,returned⟩ := bound
  have chose := (fit.frame_call request.context request.name request.args (m.view request.before) f selected).2
  have projected := trace.project mem (children f.callee)
  rw [initial] at projected
  unfold CallbackRequest.Exact
  rw [chose,Frame.invoke,projected]
  exact returned

/-- Depth zero permits external leaves only. At higher depths an actual
call is an external leaf, a direct checked frame, or a library wrapper
whose complete callback list is discharged at smaller depth. -/
def BoundCallsWithCallbacks (m : Memory State Ref) (box : BoxAccess m) (r : CallRegistry State)
    (wrappers : CallbackRegistry State) : Nat → Nat → CallTrace State
  | 0,id => fun x name args out y =>
    r.firstParty id name = false ∧ r.externalAllowed id name = true ∧ r.e3 id x name args out y
  | depth+1,id => fun x name args out y =>
    (r.firstParty id name = false ∧ r.externalAllowed id name = true ∧ r.e3 id x name args out y) ∨
    (∃ f start finished, wrappers.permitted id name = false ∧
      r.select id name args (m.view x) = some f ∧ m.view start = f.initial ∧
      RunTrace m box (r.world f.callee) (BoundCallsWithCallbacks m box r wrappers depth f.callee)
        f.code f.fuel f.pc start finished ∧ f.finish (m.view finished) = some (out,m.view y)) ∨
    (∃ requests, wrappers.permitted id name = true ∧ wrappers.trace id x name args requests out y ∧
      ∀ request ∈ requests, CallbackBound m box r (BoundCallsWithCallbacks m box r wrappers depth) request)

theorem BoundCallsWithCallbacks.project (m : Memory State Ref) (box : BoxAccess m)
    (r : CallRegistry State) (wrappers : CallbackRegistry State)
    (mem : E4V m) (fit : RegistryFit m r) (wf : CallbackFit m r wrappers) (depth id : Nat) :
    CallProjection m (r.world id) (BoundCallsWithCallbacks m box r wrappers depth id) := by
  induction depth generalizing id with
  | zero =>
    intro x name args out y evidence
    obtain ⟨outside,allowed,service⟩ := evidence
    exact fit.external_call id name args x out y outside allowed service
  | succ depth ih =>
    intro x name args out y evidence
    rcases evidence with external|direct|composite
    · obtain ⟨outside,allowed,service⟩ := external
      exact fit.external_call id name args x out y outside allowed service
    · obtain ⟨f,start,finished,notWrapper,selected,initial,trace,returned⟩ := direct
      have chose := (fit.frame_call id name args (m.view x) f selected).2
      have projected := trace.project mem (ih f.callee)
      rw [initial] at projected
      rw [chose,Frame.invoke,projected]
      exact returned
    · obtain ⟨requests,permitted,receipt,checked⟩ := composite
      exact wf.fit id name args x requests out y permitted receipt
        (fun request inside => CallbackBound.project mem fit ih (checked request inside))

theorem BoundCallsWithCallbacks.wrapper_requests {m : Memory State Ref} {box : BoxAccess m}
    {r : CallRegistry State} {wrappers : CallbackRegistry State} {id name args x out y depth}
    (wf : CallbackFit m r wrappers) (permitted : wrappers.permitted id name = true)
    (trace : BoundCallsWithCallbacks m box r wrappers (depth+1) id x name args out y) :
    ∃ requests, wrappers.trace id x name args requests out y ∧
      ∀ request ∈ requests, CallbackBound m box r (BoundCallsWithCallbacks m box r wrappers depth) request := by
  rcases trace with external|direct|composite
  · have first := (wf.barrier id name permitted).1
    have outside := external.1
    rw [first] at outside
    contradiction
  · obtain ⟨_,_,_,notWrapper,_⟩ := direct
    rw [permitted] at notWrapper
    contradiction
  · obtain ⟨requests,_,receipt,checked⟩ := composite
    exact ⟨requests,receipt,checked⟩

theorem BoundCallsWithCallbacks.no_wrapper_at_zero {m : Memory State Ref} {box : BoxAccess m}
    {r : CallRegistry State} {wrappers : CallbackRegistry State} {id name args x out y}
    (wf : CallbackFit m r wrappers) (permitted : wrappers.permitted id name = true) :
    ¬ BoundCallsWithCallbacks m box r wrappers 0 id x name args out y := by
  intro trace
  have first := (wf.barrier id name permitted).1
  have outside := trace.1
  rw [first] at outside
  contradiction

theorem RunTrace.project_with_callbacks {m : Memory State Ref} {box : BoxAccess m}
    {r : CallRegistry State} {wrappers : CallbackRegistry State} {g fuel pc x y depth id}
    (mem : E4V m) (fit : RegistryFit m r) (wf : CallbackFit m r wrappers)
    (trace : RunTrace m box (r.world id) (BoundCallsWithCallbacks m box r wrappers depth id) g fuel pc x y) :
    run (r.world id) g fuel pc (m.view x) = some (m.view y) :=
  trace.project mem (BoundCallsWithCallbacks.project m box r wrappers mem fit wf depth id)

end RegexRel.OneReader.ValueMemory
