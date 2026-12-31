import RegexRel.OneReader.ValueCallRegistry

/-! Compose the actual interpreter's service-installation layers. A new
checked first-party case cannot fall back to E3 on bad arguments or a
bad image. Unhandled names use the inherited registry, preserving the
original case split and all inherited qualifications. -/
namespace RegexRel.OneReader.ValueMemory
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

variable {State Ref : Type}

def CallRegistry.overlay (r : CallRegistry State) (baseId : Nat) (parent : World)
    (handles : String → Bool) (selectNew : String → List Val → Store → Option Frame) : CallRegistry State where
  world := prependWorld parent r.world
  firstParty
    | 0 => fun name => handles name || r.firstParty baseId name
    | n+1 => r.firstParty n
  externalAllowed
    | 0 => fun name => !handles name && r.externalAllowed baseId name
    | n+1 => r.externalAllowed n
  select
    | 0 => fun name args s => ((if handles name then selectNew name args s else r.select baseId name args s)).map Frame.shift
    | n+1 => fun name args s => (r.select n name args s).map Frame.shift
  e3
    | 0 => r.e3 baseId
    | n+1 => r.e3 n

theorem RegistryFit.overlay {m : Memory State Ref} {r : CallRegistry State}
    (fit : RegistryFit m r) (baseId : Nat) (parent : World)
    (handles : String → Bool) (selectNew : String → List Val → Store → Option Frame)
    (bind : ∀ name args s f, handles name = true → selectNew name args s = some f →
      parent.call name args s = f.invoke r.world)
    (fallback : ∀ name args s, handles name = false → parent.call name args s = (r.world baseId).call name args s) :
    RegistryFit m (r.overlay baseId parent handles selectNew) where
  frame_call id name args s f selected := by
    cases id with
    | zero =>
      change ((if handles name then selectNew name args s else r.select baseId name args s)).map Frame.shift = some f at selected
      by_cases h : handles name = true
      · simp only [h,ite_true] at selected
        obtain ⟨g,hs,eq⟩ := Option.map_eq_some_iff.mp selected
        subst f
        constructor
        · simp [CallRegistry.overlay,h]
        · exact bind name args s g h hs
      · have outside : handles name = false := Bool.eq_false_iff.mpr h
        simp only [outside,Bool.false_eq_true,ite_false] at selected
        obtain ⟨g,hs,eq⟩ := Option.map_eq_some_iff.mp selected
        subst f
        have inherited := fit.frame_call baseId name args s g hs
        constructor
        · simp [CallRegistry.overlay,outside,inherited.1]
        · change parent.call name args s = g.invoke r.world
          rw [fallback name args s outside]
          exact inherited.2
    | succ n =>
      change (r.select n name args s).map Frame.shift = some f at selected
      obtain ⟨g,h,eq⟩ := Option.map_eq_some_iff.mp selected
      subst f
      exact fit.frame_call n name args s g h
  external_call id name args x out y outside allowed called := by
    cases id with
    | zero =>
      have first : handles name = false ∧ r.firstParty baseId name = false := by
        simpa [CallRegistry.overlay,Bool.or_eq_false_iff] using outside
      have permit : r.externalAllowed baseId name = true := by
        simpa [CallRegistry.overlay,first.1] using allowed
      change parent.call name args (m.view x) = some (out,m.view y)
      rw [fallback name args (m.view x) first.1]
      exact fit.external_call baseId name args x out y first.2 permit called
    | succ n => exact fit.external_call n name args x out y outside allowed called

theorem CallRegistry.overlay_handled {r : CallRegistry State} {baseId parent handles selectNew name}
    (h : handles name = true) :
    (r.overlay baseId parent handles selectNew).firstParty 0 name = true ∧
      (r.overlay baseId parent handles selectNew).externalAllowed 0 name = false := by
  simp [CallRegistry.overlay,h]

end RegexRel.OneReader.ValueMemory
