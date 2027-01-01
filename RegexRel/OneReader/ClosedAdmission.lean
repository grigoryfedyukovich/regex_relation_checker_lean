import RegexRel.OneReader.ClosedCoverage

/-! The same independent control gate used by the edit campaign guards
the public trace theorems. Both units are mandatory for this stronger gate. -/
namespace RegexRel.OneReader.ClosedRegistry.Invocation
open ClosedImage ValueMemory
variable (a : Invocation) (cli candidate : Array String)

def accept := checkedPair a.setup.pin cli a.setup.img candidate && a.checked

theorem library_refuses {loc b} (mem : loc ∈ pinLocations)
    (loaded : ClosedImage.load loc a.setup.pin = some b) (reject : b.accept a.setup.img = false) :
    a.accept cli candidate = false := by
  simp only [accept,checkedPair,refuses mem loaded reject,Bool.false_and]

theorem cli_refuses {loc b} (mem : loc ∈ cliLocations)
    (loaded : ClosedImage.load loc cli = some b) (reject : b.accept candidate = false) :
    a.accept cli candidate = false := by
  simp only [accept,checkedPair,refuses mem loaded reject,Bool.and_false,Bool.false_and]

theorem accepted_physical {State Ref : Type} {m : Memory State Ref} {box : BoxAccess m}
    (mem : E4V m) (gate : a.accept cli candidate = true) {x y : State}
    (start : m.view x = a.top.initial) (trace : a.Trace m box x y) :
    (∃ t, a.evalCore = some t ∧ a.observe (m.view y) = a.observe t ∧
      m.view y = a.command.returned a.seed a.config t) ∧
    allowed [] (m.history y) = true ∧ (∀ b c i, m.occupies y b i → m.occupies y c i → b = c) :=
  a.physical mem (Bool.and_eq_true_iff.mp gate).2 start trace

theorem accepted_plain (gate : a.accept cli candidate = true) :
    (∃ out, a.Trace plain plainBox a.top.initial out) ↔ a.evalCore.isSome = true :=
  a.plain_exists (Bool.and_eq_true_iff.mp gate).2

end RegexRel.OneReader.ClosedRegistry.Invocation
