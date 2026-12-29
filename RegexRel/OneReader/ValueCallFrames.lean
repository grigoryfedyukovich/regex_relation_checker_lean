import RegexRel.OneReader.ValueAccessRun

/-! Compositional discharge of the call-projection premise. A first-party
call must select a checked frame, enter that frame, execute the complete
callee at a smaller call-depth bound, and return through its actual
projection. It cannot be discharged as an external E3 response.
This is a reusable interface; instantiating every pinned service remains
an explicit proof obligation. -/
namespace RegexRel.OneReader.ValueMemory
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

structure Frame where
  callee : Nat
  code : List Code
  fuel : Nat
  pc : Nat
  initial : Store
  finish : Store → Option (Val × Store)

def Frame.invoke (world : Nat → World) (f : Frame) : Option (Val × Store) :=
  (run (world f.callee) f.code f.fuel f.pc f.initial).bind f.finish

structure CallRegistry (State : Type) where
  world : Nat → World
  firstParty : Nat → String → Bool
  externalAllowed : Nat → String → Bool
  select : Nat → String → List Val → Store → Option Frame
  e3 : Nat → CallTrace State

variable {State Ref : Type} {m : Memory State Ref}

/-- Every selected frame is a theorem about the actual parent dispatch,
not an assumption that its proposed return value is correct. E3 is
only admitted at an explicitly external name not classified first-party. -/
structure RegistryFit (m : Memory State Ref) (r : CallRegistry State) : Prop where
  frame_call : ∀ id name args s f, r.select id name args s = some f →
    r.firstParty id name = true ∧ (r.world id).call name args s = f.invoke r.world
  external_call : ∀ id name args x out y, r.firstParty id name = false →
    r.externalAllowed id name = true → r.e3 id x name args out y →
    (r.world id).call name args (m.view x) = some (out,m.view y)

/-- A per-callee trace consumes one call-depth rank. The base case admits
only explicitly named E3 services. The first-party case binds the exact
live caller arguments to the selected initial callee store and then
binds the actual returned callee store to the caller return. -/
def BoundCalls (m : Memory State Ref) (box : BoxAccess m) (r : CallRegistry State) :
    Nat → Nat → CallTrace State
  | 0,id => fun x name args out y =>
    r.firstParty id name = false ∧ r.externalAllowed id name = true ∧ r.e3 id x name args out y
  | depth+1,id => fun x name args out y =>
    (r.firstParty id name = false ∧ r.externalAllowed id name = true ∧ r.e3 id x name args out y) ∨
    ∃ f start finished, r.select id name args (m.view x) = some f ∧
      m.view start = f.initial ∧
      RunTrace m box (r.world f.callee) (BoundCalls m box r depth f.callee)
        f.code f.fuel f.pc start finished ∧
      f.finish (m.view finished) = some (out,m.view y)

theorem BoundCalls.project (m : Memory State Ref) (box : BoxAccess m) (r : CallRegistry State)
    (mem : E4V m) (fit : RegistryFit m r) (depth id : Nat) :
    CallProjection m (r.world id) (BoundCalls m box r depth id) := by
  induction depth generalizing id with
  | zero =>
    intro x name args out y evidence
    obtain ⟨external,allowed,service⟩ := evidence
    exact fit.external_call id name args x out y external allowed service
  | succ depth ih =>
    intro x name args out y evidence
    rcases evidence with external | ⟨f,start,finished,selected,initial,trace,returned⟩
    · obtain ⟨outside,allowed,service⟩ := external
      exact fit.external_call id name args x out y outside allowed service
    · have chosen := (fit.frame_call id name args (m.view x) f selected).2
      have projected := trace.project mem (ih f.callee)
      rw [initial] at projected
      rw [chosen,Frame.invoke,projected]
      exact returned

theorem BoundCalls.no_first_party_at_zero {m : Memory State Ref} {box : BoxAccess m}
    {r : CallRegistry State} {id name args x out y}
    (first : r.firstParty id name = true) : ¬ BoundCalls m box r 0 id x name args out y := by
  intro bad
  have impossible := bad.1
  rw [first] at impossible
  contradiction

theorem BoundCalls.selected_first_party {m : Memory State Ref} {box : BoxAccess m}
    {r : CallRegistry State} {id name args x out y depth}
    (first : r.firstParty id name = true) (evidence : BoundCalls m box r (depth+1) id x name args out y) :
    ∃ f start finished, r.select id name args (m.view x) = some f ∧
      m.view start = f.initial ∧
      RunTrace m box (r.world f.callee) (BoundCalls m box r depth f.callee)
        f.code f.fuel f.pc start finished ∧
      f.finish (m.view finished) = some (out,m.view y) := by
  rcases evidence with external | native
  · have impossible := external.1
    rw [first] at impossible
    contradiction
  · exact native

theorem RunTrace.project_registry {m : Memory State Ref} {box : BoxAccess m} {r : CallRegistry State}
    {g fuel pc x y depth id} (mem : E4V m) (fit : RegistryFit m r)
    (trace : RunTrace m box (r.world id) (BoundCalls m box r depth id) g fuel pc x y) :
    run (r.world id) g fuel pc (m.view x) = some (m.view y) :=
  trace.project mem (BoundCalls.project m box r mem fit depth id)

end RegexRel.OneReader.ValueMemory
