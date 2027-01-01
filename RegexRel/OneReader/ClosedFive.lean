import RegexRel.OneReader.SyncObservation
import RegexRel.OneReader.ClosedOrdinary

/-! Agreement with the five existing checked public interpreters. These
comparisons require forward realization of the reached direct child packets.
The old core need not globally refuse any formatter. -/
namespace RegexRel.OneReader.ClosedRegistry
open ValueMemory RelationDispatch RelationValidatorCaller
set_option maxHeartbeats 9000000
set_option maxRecDepth 30000

def Command.tags (w : World) : Command → Prop
  | .membership .. | .empty .. => True
  | _ => w.tagNumber = RelationFrontend.tagNumber

private theorem relation_boundary {name : String}
    (allowed : (relationCoreFirst name || relationCoreE3 name) = true) :
    relationRoot.child name = true ∨ relationRoot.outside name = true := by
  change (relationRoot.direct name || relationRoot.external name) = true at allowed
  have closed : relationRoot.wrapper name = false := rfl
  cases direct : relationRoot.direct name <;>
    simp [Policy.child,Policy.outside,Policy.first,closed,direct] at allowed ⊢
  exact allowed

namespace Invocation
variable (a : Invocation) (w : World)

theorem reached_boundary (tags : a.command.tags w) {t cs}
    (ran : runCalls w a.command.portal.code a.setup.fuel 0 a.core.initial = some (t,cs))
    {r : CallRecord} (member : r ∈ cs) (correct : r.Exact w) :
    a.command.portal.core.policy.child r.name = true ∨
    a.command.portal.core.policy.outside r.name = true := by
  rcases a with ⟨setup,depth,s,config,u⟩
  cases u with
  | membership p input =>
    exact Portal.boundary (p := .membership) trivial (runCalls_name_in_code ran member) correct
  | empty p =>
    exact relation_boundary (tail_calls empty_safe (Nat.le_refl _) ran r member)
  | overlap l r' =>
    exact relation_boundary (binary_calls tags s "Overlap" l r' config (Or.inl rfl) ran r member)
  | inclusion l r' =>
    exact relation_boundary (binary_calls tags s "Includes" l r' config (Or.inr (Or.inl rfl)) ran r member)
  | equivalence l r' =>
    exact relation_boundary (binary_calls tags s "Equivalent" l r' config (Or.inr (Or.inr rfl)) ran r member)

theorem from_success (tags : a.command.tags w) (children : a.completeOnChildren w)
    {t : Store} (ran : a.reference w = some t) : (a.rooted w).evalCore = some t := by
  change run w a.command.portal.code a.setup.fuel 0 a.core.initial = some t at ran
  obtain ⟨cs,recorded,answers⟩ := runCalls_exists ran
  have ops := a.rooted_ops w
  have back : SameOps w (a.rooted w).evaluator := ⟨ops.1.symm,ops.2.symm⟩
  change run (a.rooted w).evaluator a.command.portal.code a.setup.fuel 0 a.core.initial = some t
  apply back.replay recorded
  intro r member
  have exactOld := answers r member
  rcases a.reached_boundary w tags recorded member exactOld with direct|outside
  · exact children r (by simpa only [reached,recorded,Option.map_some,Option.getD_some] using member) direct
  · unfold CallRecord.Exact
    rw [a.outside_eq w _ _ _ outside]
    exact exactOld

theorem compare_of_complete (tags : a.command.tags w) {t : Store} (ran : a.reference w = some t)
    (children : a.completeOnChildren w) : a.sameObservation w = true :=
  (a.compare_iff w ran).mpr ⟨t,a.from_success w tags children ran,rfl⟩

theorem agree_public {α : Type} (obs : Store → α) (answer : α)
    (preserve : ∀ t, obs (a.command.returned a.seed a.config t) = obs t)
    (gate : a.checked = true) (tags : a.command.tags w) (children : a.completeOnChildren w)
    (ran : (a.reference w).map obs = some answer) : a.Agrees w obs answer := by
  obtain ⟨t,run,eq⟩ := Option.map_eq_some_iff.mp ran
  have success := a.from_success w tags children run
  refine ⟨⟨_,((a.rooted w).plain_iff gate _).mpr ⟨t,success,rfl⟩,(preserve t).trans eq⟩,?_⟩
  intro S R m box mem x y start trace
  obtain ⟨⟨v,done,_,ret⟩,rest⟩ := (a.rooted w).physical mem gate start trace
  have unique := Option.some.inj (done.symm.trans success)
  subst v
  exact ⟨(congrArg obs ret).trans ((preserve t).trans eq),rest⟩

variable (cfg : Setup) (d : Nat) (s : Store) (config : Val)

theorem match_public (p x : String)
    (old : MatchRoute.check cfg.img = true)
    (promoted : Promotions.check cfg.img #[] .matchBackend = true)
    (gate : (membership cfg d s p x config).checked = true)
    (children : (membership cfg d s p x config).completeOnChildren w)
    {answer} (ran : MatchCheckedEntry.runPublic cfg.img w s (.str p) (.str x) config cfg.fuel = some answer) :
    (membership cfg d s p x config).Agrees w MatchCheckedEntry.observe answer := by
  rw [MatchCheckedEntry.runPublic_exact old promoted] at ran
  exact agree_public _ _ _ _ (fun _ => rfl) gate trivial children ran

theorem empty_public (p : String)
    (old : emptyPublicGate cfg.img = true)
    (gate : (Invocation.mk cfg d s config (.empty p)).checked = true)
    (children : (Invocation.mk cfg d s config (.empty p)).completeOnChildren w)
    {answer} (ran : runEmptyPublic cfg.img w s (.str p) config cfg.fuel = some answer) :
    (Invocation.mk cfg d s config (.empty p)).Agrees w RelationDispatch.observe answer := by
  rw [runEmptyPublic_exact old] at ran
  exact agree_public _ _ _ _ (fun _ => rfl) gate trivial children ran

theorem overlap_public (l r : String)
    (old : binaryPublicGate cfg.img = true) (tags : w.tagNumber = RelationFrontend.tagNumber)
    (gate : (Invocation.mk cfg d s config (.overlap l r)).checked = true)
    (children : (Invocation.mk cfg d s config (.overlap l r)).completeOnChildren w)
    {answer} (ran : runBinaryPublic cfg.img w s (.node "Overlap" []) (.str l) (.str r) config cfg.fuel = some answer) :
    (Invocation.mk cfg d s config (.overlap l r)).Agrees w RelationDispatch.observe answer := by
  rw [runBinaryPublic_exact old] at ran
  exact agree_public _ _ _ _ (fun _ => rfl) gate tags children ran

theorem includes_public (l r : String)
    (old : binaryPublicGate cfg.img = true) (tags : w.tagNumber = RelationFrontend.tagNumber)
    (gate : (Invocation.mk cfg d s config (.inclusion l r)).checked = true)
    (children : (Invocation.mk cfg d s config (.inclusion l r)).completeOnChildren w)
    {answer} (ran : runBinaryPublic cfg.img w s (.node "Includes" []) (.str l) (.str r) config cfg.fuel = some answer) :
    (Invocation.mk cfg d s config (.inclusion l r)).Agrees w RelationDispatch.observe answer := by
  rw [runBinaryPublic_exact old] at ran
  exact agree_public _ _ _ _ (fun _ => rfl) gate tags children ran

theorem equivalent_public (l r : String)
    (old : binaryPublicGate cfg.img = true) (tags : w.tagNumber = RelationFrontend.tagNumber)
    (gate : (Invocation.mk cfg d s config (.equivalence l r)).checked = true)
    (children : (Invocation.mk cfg d s config (.equivalence l r)).completeOnChildren w)
    {answer} (ran : runBinaryPublic cfg.img w s (.node "Equivalent" []) (.str l) (.str r) config cfg.fuel = some answer) :
    (Invocation.mk cfg d s config (.equivalence l r)).Agrees w RelationDispatch.observe answer := by
  rw [runBinaryPublic_exact old] at ran
  exact agree_public _ _ _ _ (fun _ => rfl) gate tags children ran

end Invocation
end RegexRel.OneReader.ClosedRegistry
