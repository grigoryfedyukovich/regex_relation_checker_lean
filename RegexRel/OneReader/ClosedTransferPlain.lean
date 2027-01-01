import RegexRel.OneReader.ClosedTransfer

/-! The converse uses the two static censuses. Wrong-query formatting
is refused in the ordinary relation world, as in meteredCore_refused. -/
namespace RegexRel.OneReader.ClosedRegistry
open ValueMemory MatchSizeBuilderCalls RelationDispatch
set_option maxRecDepth 22000
set_option maxHeartbeats 4000000

private theorem sameNames (g : List Code) : callNames g = terminalNames g := by
  induction g with
  | nil => rfl
  | cons b bs ih =>
    unfold callNames terminalNames at *
    simp only [List.filterMap_cons,ih]
    cases b.last <;> rfl

def Portal.ordinary (w : World) : Portal → Prop
  | .membership => True
  | _ => ∀ n vs s, relationCoreRefusedNames.contains n = true → w.call n vs s = none

theorem Portal.boundary {p : Portal} {w : World} {r : CallRecord}
    (ordinary : p.ordinary w) (site : r.name ∈ callNames p.code) (ran : r.Exact w) :
    p.core.policy.child r.name = true ∨ p.core.policy.outside r.name = true := by
  have split (a : Policy) (closed : a.wrapper r.name = false)
      (mem : (a.direct r.name || a.external r.name) = true) :
      a.child r.name = true ∨ a.outside r.name = true := by
    cases direct : a.direct r.name <;>
      simp [Policy.child,Policy.outside,Policy.first,closed,direct] at mem ⊢
    exact mem
  cases p with
  | membership =>
    exact split matchRoot rfl (List.all_eq_true.mp matchCore_census.1 r.name (List.mem_eraseDups.mpr site))
  | binary | empty =>
    apply split relationRoot rfl
    rw [sameNames] at site
    have named : r.name ∈ terminalNames RelationValidatorCaller.binaryCode ++
        terminalNames RelationValidatorCaller.emptyCode := by
      first | exact List.mem_append_left _ site | exact List.mem_append_right _ site
    have mem := List.all_eq_true.mp relationCore_census.1 r.name (List.mem_eraseDups.mpr named)
    rcases Bool.or_eq_true_iff.mp mem with yes|no
    · exact yes
    · change ∀ n vs s, relationCoreRefusedNames.contains n = true → w.call n vs s = none at ordinary
      have missing := ordinary r.name r.args r.caller no
      unfold CallRecord.Exact at ran
      rw [missing] at ran
      contradiction

namespace Invocation
variable (a : Invocation) (w : World)

def completeOnChildren : Prop :=
  ∀ r ∈ a.reached w, a.command.portal.core.policy.child r.name = true → r.Exact (a.rooted w).evaluator

theorem of_reference (ordinary : a.command.portal.ordinary w) (complete : a.completeOnChildren w)
    {t : Store} (ran : a.reference w = some t) : (a.rooted w).evalCore = some t := by
  change run w a.command.portal.code a.setup.fuel 0 a.core.initial = some t at ran
  obtain ⟨cs,recorded,answers⟩ := runCalls_exists ran
  have ops := a.rooted_ops w
  have back : SameOps w (a.rooted w).evaluator := ⟨ops.1.symm,ops.2.symm⟩
  change run (a.rooted w).evaluator a.command.portal.code a.setup.fuel 0 a.core.initial = some t
  apply back.replay recorded
  intro r member
  have exactOld := answers r member
  rcases Portal.boundary ordinary (runCalls_name_in_code recorded member) exactOld with direct|outside
  · exact complete r (by simpa only [reached,recorded,Option.map_some,Option.getD_some] using member) direct
  · unfold CallRecord.Exact
    rw [a.outside_eq w _ _ _ outside]
    exact exactOld

theorem trace_of_reference (gate : (a.rooted w).checked = true) (ordinary : a.command.portal.ordinary w)
    (complete : a.completeOnChildren w) {t : Store} (ran : a.reference w = some t) :
    (a.rooted w).Trace plain plainBox (a.rooted w).top.initial (a.command.returned a.seed a.config t) :=
  ((a.rooted w).plain_iff gate _).mpr ⟨t,a.of_reference w ordinary complete ran,rfl⟩

theorem trace_reference_iff (gate : (a.rooted w).checked = true)
    (ordinary : a.command.portal.ordinary w) (complete : a.completeOnChildren w)
    (sound : a.soundOnChildren w) (out : Store) :
    (a.rooted w).Trace plain plainBox (a.rooted w).top.initial out ↔
      ∃ t, a.reference w = some t ∧ a.command.returned a.seed a.config t = out := by
  rw [(a.rooted w).plain_iff gate]
  constructor
  · rintro ⟨t,ran,eq⟩
    exact ⟨t,a.to_reference w sound ran,eq⟩
  · rintro ⟨t,ran,eq⟩
    exact ⟨t,a.of_reference w ordinary complete ran,eq⟩

end Invocation
end RegexRel.OneReader.ClosedRegistry
