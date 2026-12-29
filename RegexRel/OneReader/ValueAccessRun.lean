import RegexRel.OneReader.ValueAccessRhs

/-! Generic trace projection for actual control-flow, ordinary accesses,
and explicitly linked calls. The external call relation is not asserted
to be implemented by Rust: each E3 service or recursive first-party call
needs its own witness of the projection. In particular, a drop receives
its old place and old value and must publish the retired store. -/
namespace RegexRel.OneReader.ValueMemory
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

variable {State Ref : Type} {m : Memory State Ref}

abbrev CallTrace (State : Type) := State → String → List Val → Val → State → Prop

def CallProjection (m : Memory State Ref) (w : World) (calls : CallTrace State) : Prop :=
  ∀ x name args out y, calls x name args out y → w.call name args (m.view x) = some (out,m.view y)

def selected (arms : List (Nat × Nat)) (other : Option Nat) (n : Nat) : Option Nat :=
  match arms.find? (·.1 == n) with
  | some pair => some pair.2
  | none => other

/-- Dropping an object/guard is a separate E3 retirement event, not an
ordinary write through a reference assumed live after its destruction. -/
structure Retired (m : Memory State Ref) (x : State) (owner : Nat) (path : List Nat) (y : State) : Prop where
  value : ∃ next, put .released (m.view x owner) path = some next ∧ m.view y = (m.view x).set owner next

theorem Retired.project {x y : State} {owner : Nat} {path : List Nat}
    (retired : Retired m x owner path y) :
    (put .released (m.view x owner) path).map ((m.view x).set owner) = some (m.view y) := by
  obtain ⟨next,putValue,projected⟩ := retired.value
  rw [putValue,projected]; rfl

inductive EndTrace (m : Memory State Ref) (box : BoxAccess m) (w : World) (calls : CallTrace State)
    (x : State) : End → Nat → State → Prop where
  | goto (dst : Nat) : EndTrace m box w calls x (.goto dst) dst x
  | switch {a arms other v n dst} (arg : ArgTrace m box w x a v)
      (tagged : truth v = some n) (branch : selected arms other n = some dst) :
      EndTrace m box w calls x (.switch a arms other) dst x
  | check {want a dst v} (arg : ArgTrace m box w x a v) (checked : truth v = some want.toNat) :
      EndTrace m box w calls x (.check want a dst) dst x
  | call {dest name args dst values out y z}
      (evaluated : ArgsTrace m box w x args values) (called : calls x name values out y)
      (storeOut : Write m box y dest out z) :
      EndTrace m box w calls x (.call dest name args dst) dst z
  | drop {dest dst owner path v y z}
      (resolved : ReferenceTrace m box x dest owner path) (read : Read m box x dest v)
      (called : calls x "@drop" [.ref owner path,v] (.node "()" []) y)
      (released : Retired m y owner path z) :
      EndTrace m box w calls x (.drop dest dst) dst z

theorem EndTrace.project {box : BoxAccess m} {w calls x last dst y} (mem : E4V m)
    (callProject : CallProjection m w calls) (trace : EndTrace m box w calls x last dst y) :
    last.next w (m.view x) = some (dst,m.view y) := by
  cases trace with
  | goto dst => rfl
  | switch arg tagged branch =>
    rename_i a arms other v n
    simp only [End.next,arg.project mem,Bind.bind,Option.bind_some,tagged]
    unfold selected at branch
    cases found : arms.find? (·.1 == n) <;> simp_all
  | check arg checked => simp [End.next,arg.project mem,Bind.bind,checked]
  | call evaluated called storeOut =>
    simp [End.next,evaluated.project mem,callProject _ _ _ _ _ called,storeOut.project mem,Bind.bind]
  | drop resolved read called retired =>
    have got := read.project mem
    have origin := resolved.project
    simp only [load,origin,Option.bind_some] at got
    obtain ⟨value,putValue,projected⟩ := retired.value
    simp [End.next,dropArgs,finishDrop,origin,got,callProject _ _ _ _ _ called,putValue,projected,Bind.bind]

/-- Explicit reached-block native execution trace. Native assignment and
call witnesses account for *all* actual state changes. The branch and
successor PCs are computed as the source MIR dictates. -/
inductive RunTrace (m : Memory State Ref) (box : BoxAccess m) (w : World)
    (calls : CallTrace State) (g : List Code) : Nat → Nat → State → State → Prop where
  | ret {fuel pc x y code}
      (start : m.onRoute x) (finished : m.onRoute y)
      (found : g[pc]? = some code) (ordinary : AssignmentTrace m box w x code.body y)
      (last : code.last = .ret) : RunTrace m box w calls g (fuel+1) pc x y
  | step {fuel pc dst x t y z code}
      (start : m.onRoute x) (assignedRoute : m.onRoute t) (nextRoute : m.onRoute y)
      (found : g[pc]? = some code) (ordinary : AssignmentTrace m box w x code.body t)
      (active : code.last ≠ .ret) (transition : EndTrace m box w calls t code.last dst y)
      (rest : RunTrace m box w calls g fuel dst y z) :
      RunTrace m box w calls g (fuel+1) pc x z

theorem RunTrace.project {box : BoxAccess m} {w calls g fuel pc x y}
    (mem : E4V m) (callProject : CallProjection m w calls)
    (trace : RunTrace m box w calls g fuel pc x y) :
    run w g fuel pc (m.view x) = some (m.view y) := by
  induction trace with
  | ret start finished found ordinary last =>
    simp [run,found,ordinary.project mem,last,Bind.bind]
  | step start assignedRoute nextRoute found ordinary active transition rest ih =>
    simp [run,found,ordinary.project mem,active,transition.project mem callProject,Bind.bind,ih]

theorem RunTrace.entry_exit_route {box : BoxAccess m} {w calls g fuel pc x y}
    (trace : RunTrace m box w calls g fuel pc x y) : m.onRoute x ∧ m.onRoute y := by
  induction trace with
  | ret start finished => exact ⟨start,finished⟩
  | step start _ _ _ _ _ _ _ ih => exact ⟨start,ih.2⟩

/-- None of the actual trace obligations is replaced by E4-V. Its
ownership and move history conditions apply at both ends of each
reached state, with no physical byte allocator proof. -/
theorem RunTrace.memory_endpoints {box : BoxAccess m} {w calls g fuel pc x y}
    (mem : E4V m) (trace : RunTrace m box w calls g fuel pc x y) :
    allowed [] (m.history x) = true ∧ allowed [] (m.history y) = true ∧
    (∀ a b i, m.occupies x a i → m.occupies x b i → a = b) ∧
    (∀ a b i, m.occupies y a i → m.occupies y b i → a = b) := by
  have routes := trace.entry_exit_route
  exact ⟨mem.noReuse x routes.1,mem.noReuse y routes.2,
    fun a b i => mem.separate x a b i routes.1,fun a b i => mem.separate y a b i routes.2⟩

/-- The physical trace can replace the logical proof's exact returned
store without changing the public result. All proof conditions are
visible; this theorem does not manufacture such a native trace. -/
theorem RunTrace.transfer {box : BoxAccess m} {w calls g fuel pc x y} {expected : Store}
    (mem : E4V m) (callProject : CallProjection m w calls)
    (trace : RunTrace m box w calls g fuel pc x y)
    (verified : run w g fuel pc (m.view x) = some expected) :
    m.view y = expected := by
  exact Option.some.inj ((trace.project mem callProject).symm.trans verified)

end RegexRel.OneReader.ValueMemory
