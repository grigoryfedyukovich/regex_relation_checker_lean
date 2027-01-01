import RegexRel.OneReader.ClosedTransferPlain
import RegexRel.OneReader.ClosedDirectMatchEntry

/-! For a successful reference run, forward realization is sufficient.
The new interpreter is deterministic, so physical projection needs no
reverse assumption on new calls. -/
namespace RegexRel.OneReader.ClosedRegistry
open ValueMemory
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
variable {State Ref : Type} {m : Memory State Ref} {box : BoxAccess m}

namespace Invocation
variable (a : Invocation) (w : World)

theorem agreement (ordinary : a.command.portal.ordinary w)
    (children : a.completeOnChildren w) {t : Store} (success : a.reference w = some t)
    (gate : (a.rooted w).checked = true) :
    (a.rooted w).Trace plain plainBox (a.rooted w).top.initial
      (a.command.returned a.seed a.config t) ∧
    ∀ {State Ref : Type} {m : Memory State Ref} {box : BoxAccess m}, E4V m →
      ∀ {x y : State}, m.view x = (a.rooted w).top.initial →
      (a.rooted w).Trace m box x y →
      m.view y = a.command.returned a.seed a.config t ∧ a.observe (m.view y) = a.observe t ∧
      allowed [] (m.history y) = true ∧ (∀ b c i, m.occupies y b i → m.occupies y c i → b = c) := by
  refine ⟨a.trace_of_reference w gate ordinary children success,?_⟩
  intro S R m box mem x y start trace
  obtain ⟨⟨v,ran,obs,ret⟩,rest⟩ := (a.rooted w).physical mem gate start trace
  have unique := Option.some.inj (ran.symm.trans (a.of_reference w ordinary children success))
  subst v
  exact ⟨ret,obs,rest⟩

def membership (cfg : Setup) (d : Nat) (s : Store) (pat input : String) (config : Val) : Invocation :=
  ⟨cfg,d,MatchCheckedEntry.seed s,config,.membership pat input⟩

variable (cfg : Setup) (d : Nat) (s : Store) (pat input : String) (config : Val)

theorem match_initial :
    (membership cfg d s pat input config).top.initial =
      MatchCheckedEntry.entryFrame (MatchCheckedEntry.seed s) (.str pat) (.str input)
        config (.node "AutomataBackend" []) := rfl

theorem match_coreInitial :
    (membership cfg d s pat input config).core.initial =
      MatchCheckedEntry.coreInitial s (.str pat) (.str input) config := rfl

theorem match_reference :
    (membership cfg d s pat input config).reference w =
      run w MatchRoute.coreCode cfg.fuel 0
        (MatchCheckedEntry.coreInitial s (.str pat) (.str input) config) := rfl

theorem match_agreement (gate : (membership cfg d s pat input config).checked = true)
    (children : (membership cfg d s pat input config).completeOnChildren w)
    {t : Store} (ran : run w MatchRoute.coreCode cfg.fuel 0
      (MatchCheckedEntry.coreInitial s (.str pat) (.str input) config) = some t)
    (mem : E4V m) {x y : State}
    (initial : m.view x = MatchCheckedEntry.entryFrame (MatchCheckedEntry.seed s)
      (.str pat) (.str input) config (.node "AutomataBackend" []))
    (trace : ((membership cfg d s pat input config).rooted w).Trace m box x y) :
    (∃ out, ((membership cfg d s pat input config).rooted w).Trace plain plainBox (m.view x) out ∧
      MatchCheckedEntry.observe out = MatchCheckedEntry.observe t) ∧
    MatchCheckedEntry.observe (m.view y) = MatchCheckedEntry.observe t ∧
    allowed [] (m.history y) = true ∧ (∀ b c i, m.occupies y b i → m.occupies y c i → b = c) := by
  let u := membership cfg d s pat input config
  have result := u.agreement w trivial children (t := t) ran gate
  obtain ⟨ret,_,rest⟩ := result.2 mem initial trace
  rw [initial,ret]
  exact ⟨⟨_,result.1,rfl⟩,rfl,rest⟩

end Invocation
end RegexRel.OneReader.ClosedRegistry
