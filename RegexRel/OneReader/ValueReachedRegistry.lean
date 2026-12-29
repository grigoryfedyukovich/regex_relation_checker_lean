import RegexRel.OneReader.ValueCallAudit

/-! A finite invocation-specific registry. The dynamic parser inputs,
graphs and worker contexts can select distinct world IDs; there is no
requirement that a single world serve all dynamic arguments. Only exact
caller packets are selected. A first-party name with no bound frame is
refused rather than falling back to E3. -/
namespace RegexRel.OneReader.ValueMemory
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

structure ReachedBinding where
  parent : Nat
  record : CallRecord
  frame : Frame

def ReachedBinding.Matches (b : ReachedBinding) (id : Nat) (name : String)
    (args : List Val) (s : Store) : Prop :=
  b.parent = id ∧ b.record.name = name ∧ b.record.args = args ∧ b.record.caller = s

/-- Each binding is to an actual successful parent call and actual child
result, not merely to a body with a matching name. -/
def ReachedBinding.Sound (world : Nat → World) (first : Nat → String → Bool)
    (b : ReachedBinding) : Prop :=
  first b.parent b.record.name = true ∧ b.record.Exact (world b.parent) ∧
  b.frame.invoke world = some (b.record.result,b.record.returned)

theorem ReachedBinding.call_eq {world first b} (h : ReachedBinding.Sound world first b) :
    (world b.parent).call b.record.name b.record.args b.record.caller = b.frame.invoke world :=
  h.2.1.trans h.2.2.symm

noncomputable def selectReached (bindings : List ReachedBinding) (id : Nat) (name : String)
    (args : List Val) (s : Store) : Option Frame := by
  classical
  exact if h : ∃ b ∈ bindings, b.Matches id name args s then some h.choose.frame else none

theorem selectReached_sound {bindings id name args s f}
    (selected : selectReached bindings id name args s = some f) :
    ∃ b ∈ bindings, b.Matches id name args s ∧ b.frame = f := by
  classical
  unfold selectReached at selected
  split at selected
  · rename_i h
    exact ⟨h.choose,h.choose_spec.1,h.choose_spec.2,Option.some.inj selected⟩
  · contradiction

theorem selectReached_exists {bindings id name args s}
    (got : ∃ b ∈ bindings, ReachedBinding.Matches b id name args s) :
    (selectReached bindings id name args s).isSome = true := by
  classical
  simp [selectReached,got]

theorem selectReached_bad {bindings id name args s}
    (missing : ¬ ∃ b ∈ bindings, ReachedBinding.Matches b id name args s) :
    selectReached bindings id name args s = none := by
  classical
  simp [selectReached,missing]

variable {State Ref : Type}

noncomputable def reachedRegistry (world : Nat → World) (first external : Nat → String → Bool)
    (service : Nat → CallTrace State) (bindings : List ReachedBinding) : CallRegistry State where
  world := world
  firstParty := first
  externalAllowed := fun id name => !first id name && external id name
  select := selectReached bindings
  e3 := service

theorem reachedRegistry_fit {m : Memory State Ref} (world : Nat → World)
    (first external : Nat → String → Bool) (service : Nat → CallTrace State)
    (bindings : List ReachedBinding)
    (sound : ∀ b ∈ bindings, b.Sound world first)
    (E3 : ∀ id name args x out y, first id name = false → external id name = true →
      service id x name args out y → (world id).call name args (m.view x) = some (out,m.view y)) :
    RegistryFit m (reachedRegistry world first external service bindings) where
  frame_call id name args s f selected := by
    obtain ⟨b,member,matched,frame⟩ := selectReached_sound selected
    obtain ⟨hp,hn,ha,hs⟩ := matched
    subst id; subst name; subst args; subst s; subst f
    have verified := sound b member
    exact ⟨verified.1,ReachedBinding.call_eq verified⟩
  external_call id name args x out y outside allowed called := by
    have permit : external id name = true := (by simpa [reachedRegistry] using allowed : first id name = false ∧ external id name = true).2
    exact E3 id name args x out y outside permit called

theorem reachedRegistry_no_firstParty_external (world : Nat → World)
    (first external : Nat → String → Bool) (service : Nat → CallTrace State)
    (bindings : List ReachedBinding) {id name}
    (firstParty : first id name = true) :
    (reachedRegistry world first external service bindings).externalAllowed id name = false := by
  simp [reachedRegistry,firstParty]

theorem ReachedBinding.sound_of_selected {world first parent record frame}
    (name : first parent record.name = true)
    (exactCall : record.Exact (world parent))
    (selected : (world parent).call record.name record.args record.caller = frame.invoke world) :
    (ReachedBinding.mk parent record frame).Sound world first :=
  ⟨name,exactCall,selected.symm.trans exactCall⟩

/-- The coverage obligation on each actual parent's reached call records.
Names classified first-party must be bound, while other names need the
explicit E3 whitelist. The equality test includes the entire live Store. -/
def ReachedCoverage (first external : Nat → String → Bool) (bindings : List ReachedBinding)
    (id : Nat) (calls : List CallRecord) : Prop :=
  ∀ c ∈ calls,
    (first id c.name = true ∧ ∃ b ∈ bindings, b.Matches id c.name c.args c.caller) ∨
      (first id c.name = false ∧ external id c.name = true)

theorem reachedCoverage_selects {first external bindings id calls} (covered : ReachedCoverage first external bindings id calls)
    {c : CallRecord} (member : c ∈ calls) (native : first id c.name = true) :
    (selectReached bindings id c.name c.args c.caller).isSome = true := by
  rcases covered c member with ⟨_,bound⟩|⟨bad,_⟩
  · exact selectReached_exists bound
  · simp [native] at bad

theorem reachedCoverage_refuses_missing {first external bindings id calls}
    {c : CallRecord} (member : c ∈ calls) (native : first id c.name = true)
    (missing : ¬ ∃ b ∈ bindings, b.Matches id c.name c.args c.caller) :
    ¬ ReachedCoverage first external bindings id calls := by
  intro covered
  have selected := reachedCoverage_selects covered member native
  rw [selectReached_bad missing] at selected
  contradiction

end RegexRel.OneReader.ValueMemory
