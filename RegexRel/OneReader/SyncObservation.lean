import RegexRel.OneReader.ClosedTransferPlain
import RegexRel.OneReader.ValueEquality

/-! Compare the whole public observation. There is no sampling of the
caller's other addresses in this decision procedure. A successful
historical execution fixes the expected observation. -/
namespace RegexRel.OneReader.ClosedRegistry
open ValueMemory
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

def Result.same (x y : Result) : Bool :=
  ValueEquality.same x.result y.result && ValueEquality.same x.callerDrops y.callerDrops &&
    ValueEquality.same x.reportDrops y.reportDrops && ValueEquality.same x.worker y.worker &&
    ValueEquality.same x.validationDrops y.validationDrops

@[simp] theorem Result.same_iff {x y : Result} : Result.same x y = true ↔ x = y := by
  cases x
  cases y
  simp [Result.same,and_assoc]

namespace Invocation
variable (a : Invocation) (w : World)

def Agrees {α : Type} (obs : Store → α) (answer : α) : Prop :=
  (∃ out, (a.rooted w).Trace plain plainBox a.top.initial out ∧ obs out = answer) ∧
  ∀ {State Ref : Type} {m : Memory State Ref} {box : BoxAccess m}, E4V m →
    ∀ {x y : State}, m.view x = a.top.initial → (a.rooted w).Trace m box x y →
      obs (m.view y) = answer ∧ allowed [] (m.history y) = true ∧
        (∀ b c i, m.occupies y b i → m.occupies y c i → b = c)

def sameObservation : Bool :=
  match a.reference w, (a.rooted w).evalCore with
  | some old, some fresh => (a.observe fresh).same (a.observe old)
  | _,_ => false

theorem compare_iff {t : Store} (ran : a.reference w = some t) :
    a.sameObservation w = true ↔ ∃ u, (a.rooted w).evalCore = some u ∧ a.observe u = a.observe t := by
  unfold sameObservation
  rw [ran]
  cases fresh : (a.rooted w).evalCore <;> simp

theorem returned_obs (t : Store) :
    a.observe (a.command.returned a.seed a.config t) = a.observe t :=
  a.command.returned_observe _ _ t

theorem checked_iff (gate : a.checked = true) {t : Store} (ran : a.reference w = some t) :
    a.sameObservation w = true ↔ a.Agrees w a.observe (a.observe t) := by
  rw [a.compare_iff w ran]
  constructor
  · rintro ⟨u,fresh,eq⟩
    have returned := (a.returned_obs u).trans eq
    refine ⟨⟨_,((a.rooted w).plain_iff gate _).mpr ⟨u,fresh,rfl⟩,returned⟩,?_⟩
    intro S R m box mem x y start trace
    obtain ⟨⟨v,done,_,ret⟩,rest⟩ := (a.rooted w).physical mem gate start trace
    have unique := Option.some.inj (done.symm.trans fresh)
    subst v
    exact ⟨(congrArg a.observe ret).trans returned,rest⟩
  · rintro ⟨⟨v,tr,eq⟩,_⟩
    obtain ⟨u,fresh,rfl⟩ := ((a.rooted w).plain_iff gate v).mp tr
    exact ⟨u,fresh,(a.returned_obs u).symm.trans eq⟩

theorem project_observation {α : Type} (obs : Store → α)
    (factors : ∀ x y, a.observe x = a.observe y → obs x = obs y)
    {answer : α} (gate : a.checked = true) (ran : (a.reference w).map obs = some answer)
    (check : a.sameObservation w = true) : a.Agrees w obs answer := by
  obtain ⟨old,ok,eq⟩ := Option.map_eq_some_iff.mp ran
  obtain ⟨⟨v,tr,veq⟩,allPhysical⟩ := (a.checked_iff w gate ok).mp check
  refine ⟨⟨v,tr,(factors v old veq).trans eq⟩,?_⟩
  intro S R m box mem x y start trace
  obtain ⟨same,rest⟩ := allPhysical mem start trace
  exact ⟨(factors _ old same).trans eq,rest⟩

end Invocation
end RegexRel.OneReader.ClosedRegistry
