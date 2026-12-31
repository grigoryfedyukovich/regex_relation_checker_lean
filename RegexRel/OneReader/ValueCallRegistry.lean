import RegexRel.OneReader.ValueCallFrames

namespace RegexRel.OneReader.ValueMemory
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

def Frame.shift (f : Frame) : Frame := { f with callee := f.callee+1 }

def prependWorld (parent : World) (world : Nat → World) : Nat → World
  | 0 => parent
  | n+1 => world n

theorem Frame.shift_invoke (f : Frame) (parent : World) (world : Nat → World) :
    f.shift.invoke (prependWorld parent world) = f.invoke world := rfl

variable {State Ref : Type}

/-- Add a first-party-only caller over a previously certified registry.
Inherited IDs shift by one. No external rule at the new caller. -/
def CallRegistry.prepend (r : CallRegistry State) (parent : World)
    (first : String → Bool) (select : String → List Val → Store → Option Frame) : CallRegistry State where
  world := prependWorld parent r.world
  firstParty
    | 0 => first
    | n+1 => r.firstParty n
  externalAllowed
    | 0 => fun _ => false
    | n+1 => r.externalAllowed n
  select
    | 0 => fun name args s => (select name args s).map Frame.shift
    | n+1 => fun name args s => (r.select n name args s).map Frame.shift
  e3
    | 0 => fun _ _ _ _ _ => False
    | n+1 => r.e3 n

theorem RegistryFit.prepend {m : Memory State Ref} {r : CallRegistry State}
    (fit : RegistryFit m r) (parent : World) (first : String → Bool)
    (select : String → List Val → Store → Option Frame)
    (bind : ∀ name args s f, select name args s = some f →
      first name = true ∧ parent.call name args s = f.invoke r.world) :
    RegistryFit m (r.prepend parent first select) where
  frame_call id name args s f selected := by
    cases id with
    | zero =>
      change (select name args s).map Frame.shift = some f at selected
      obtain ⟨g,h,eq⟩ := Option.map_eq_some_iff.mp selected
      subst f
      exact bind name args s g h
    | succ n =>
      change (r.select n name args s).map Frame.shift = some f at selected
      obtain ⟨g,h,eq⟩ := Option.map_eq_some_iff.mp selected
      subst f
      exact fit.frame_call n name args s g h
  external_call id name args x out y outside allowed called := by
    cases id with
    | zero => contradiction
    | succ n => exact fit.external_call n name args x out y outside allowed called

end RegexRel.OneReader.ValueMemory
