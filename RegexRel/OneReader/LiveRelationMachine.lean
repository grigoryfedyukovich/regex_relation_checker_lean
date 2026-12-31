import RegexRel.OneReader.LiveRelationSelect
import RegexRel.OneReader.ClosedSelected

/-! Install the relation observer on the existing typed selector. Policy,
library wrappers, body selection and public entry jobs come from the
installed machine. Checked private slots record the relation observation
while preserving the selected code and entry point. -/
namespace RegexRel.OneReader.LiveRelation
open ClosedRegistry
open ValueMemory

def callerName : ClosedRegistry.Place → String
  | .emptyCore => "analyze_empty_with_backend"
  | .binaryCore => "analyze_binary_with_backend"
  | .matchCore => "analyze_match_with_backend"
  | .entry _ | .budget _ | .size _ | .leaf _ => ""
  | .direct n | .callback n => n

def machine (cfg : Setup) : ClosedRegistry.Machine ClosedRegistry.Place :=
  let base := cfg.machine
  {base with
    base := fun c =>
      match c with
      | .direct n => LiveRelationJournal.observeWorld n (base.base c)
      | _ => base.base c
    pick := fun c n args s =>
      (base.pick c n args s).bind fun (f,child) =>
        (LiveRelationSelect.prepare cfg.pin cfg.img (callerName c) n args s f).map
          (fun observed => (observed,child))}

theorem unchanged_policy (cfg : Setup) : (machine cfg).policy = cfg.machine.policy := rfl
theorem unchanged_wrappers (cfg : Setup) : (machine cfg).library = cfg.machine.library := rfl

theorem unobserved_pick {cfg : Setup} {c n args s}
    (ordinary : LiveRelationJournal.kind n = none) :
    (machine cfg).pick c n args s = cfg.machine.pick c n args s := by
  change ((cfg.machine.pick c n args s).bind (fun (f,child) =>
    (LiveRelationSelect.prepare cfg.pin cfg.img (callerName c) n args s f).map fun g => (g,child))) =
      cfg.machine.pick c n args s
  cases h : cfg.machine.pick c n args s with
  | none => rfl
  | some pair =>
    cases pair
    simp [LiveRelationSelect.prepare,LiveRelationSelect.available,LiveRelationSelect.parentAllowed,
      LiveRelationSelect.checkReceiver,LiveRelationJournal.observeFrame,ordinary]

theorem unobserved_direct {cfg : Setup} {n : String}
    (ordinary : LiveRelationJournal.kind n = none) :
    (machine cfg).base (.direct n) = cfg.machine.base (.direct n) := by
  simp [machine,LiveRelationJournal.observeWorld,ordinary]

theorem match_names_unobserved :
    MatchSizeBuilderCalls.matchDirectFirstNames.all (fun n => (LiveRelationJournal.kind n).isNone) = true := by
  decide

theorem pick_origin {cfg : Setup} {c n args s g child}
    (got : (machine cfg).pick c n args s = some (g,child)) :
    ∃ f, cfg.machine.pick c n args s = some (f,child) ∧
      LiveRelationSelect.prepare cfg.pin cfg.img (callerName c) n args s f = some g ∧
      g.code = f.code ∧ g.fuel = f.fuel ∧ g.pc = f.pc ∧ g.callee = f.callee := by
  change ((cfg.machine.pick c n args s).bind
    (fun (f,child) => (LiveRelationSelect.prepare cfg.pin cfg.img (callerName c) n args s f).map
      (fun g => (g,child)))) = some (g,child) at got
  obtain ⟨⟨f,target⟩,selected,picked⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨observed,passed,eq⟩ := Option.map_eq_some_iff.mp picked
  cases eq
  exact ⟨f,selected,passed,LiveRelationSelect.selected_shape passed⟩

theorem entry_selection {cfg : Setup} {k n args s} :
    (machine cfg).pick (.entry k) n args s = cfg.machine.pick (.entry k) n args s := by
  change ((cfg.entryPick k n args s).bind (fun (f,child) =>
    (LiveRelationSelect.prepare cfg.pin cfg.img "" n args s f).map fun g => (g,child))) =
      cfg.entryPick k n args s
  cases h : cfg.entryPick k n args s with
  | none => rfl
  | some pair =>
    have hn : n = k.name := (Setup.entryPick_checked h).1
    subst n
    cases k <;> cases pair <;> rfl

theorem machine_complete (cfg : Setup) (depth : Nat) (root : Job ClosedRegistry.Place) :
    let layout := (machine cfg).compile depth root
    CompleteWithCallbacks (layout.registry plain) (layout.wrappers plain) layout.rank :=
  (machine cfg).complete depth root

end RegexRel.OneReader.LiveRelation
