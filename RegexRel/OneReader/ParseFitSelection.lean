import RegexRel.OneReader.ClosedInstall

/-! A successful ordinary body lookup identifies its pinned capture and
typed code. These lemmas use the independent control location. -/
namespace RegexRel.OneReader.ClosedRegistry.ParseFit
open ValueMemory ClosedImage ClosedStack ClosedCallbacks
set_option maxRecDepth 30000
set_option maxHeartbeats 9500000
set_option linter.unusedSimpArgs false

theorem loaded_capture {loc : Location} {pin : Array String} {cap : LinkedBodies.Capture}
    {code : List Code} {b : Body} (read : readCapture loc pin = some cap)
    (typed : typedAuditGate cap pin code = true) (loaded : ClosedImage.load loc pin = some b) :
    b.capture = cap ∧ b.code = code := by
  simp only [ClosedImage.load,Bind.bind,read,Option.bind_some] at loaded
  obtain ⟨ls,layout,more⟩ := Option.bind_eq_some_iff.mp loaded
  obtain ⟨lowered,compiled,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  unfold typedAuditGate at typed
  rw [layout] at typed
  change decide (compileTyped ls.lookup cap.text = some code) = true at typed
  exact ⟨rfl,Option.some.inj (compiled.symm.trans (of_decide_eq_true typed))⟩

theorem body_lookup_capture {n : String} {lineno : Nat} {loc : Location} {pin img : Array String}
    {cap : LinkedBodies.Capture} {code : List Code} {b : Body}
    (first : directBodyStart n = some lineno) (position : ClosedImage.location lineno = some loc)
    (read : readCapture loc pin = some cap) (typed : typedAuditGate cap pin code = true)
    (found : directBody pin img n = some b) : b.capture = cap ∧ b.code = code := by
  simp only [directBody,first,position,Bind.bind,Option.bind_some] at found
  obtain ⟨picked,loaded,accepted⟩ := Option.bind_eq_some_iff.mp found
  split at accepted
  · cases Option.some.inj accepted
    exact loaded_capture read typed loaded
  · contradiction

theorem inhabited_by_image {pin img : Array String} {n : String} {i : Nat}
    (image : imageGate pinLocations pin img = true) (first : directBodyStart n = some i) :
    ∃ b, directBody pin img n = some b :=
  ClosedImage.available image (List.mem_map.mpr ⟨(n,i),directBodyStart_sound first,rfl⟩)

theorem select_checked_code {pin img : Array String} {n : String} {b : Body}
    (found : directBody pin img n = some b) (ordinary : parserCharSwitchAllowed b.capture = false)
    (vs : List Val) (valid : arguments b vs = true) (fuel : Nat) (s : Store) :
    ClosedStack.select pin img fuel n vs s = some (makeFrame b b.code fuel vs s) := by
  have lowered : selectedCode b = some b.code := by simp [selectedCode,ordinary]
  exact ClosedStack.select_present found lowered
    (parserTypedAuditGate_of_ordinary (directBody_checked found).2.2.2) valid fuel s

theorem select_without_observers (cfg : Setup) (parent : String) {n : String} {vs : List Val}
    {s : Store} {f : Frame}
    (plain : isChildName n = false)
    (notScalar : n ≠ scalarCallName)
    (parentOwner : (Place.direct parent).journalOwner = .other)
    (chosen : ClosedStack.select cfg.pin cfg.img cfg.fuel n vs s = some f)
    (space : Sync.available cfg.pin cfg.img n = true)
    {g : Frame} (ready : ClosedRegistry.prepared cfg.pin cfg.img n f = some g) :
    cfg.pick (.direct parent) n vs s = some (g,.direct n) := by
  change cfg.standardPick (.direct parent) n vs s = _
  simp [Setup.standardPick,plain,notScalar,chosen,Sync.prepare,space,ready,parentOwner,Sync.observeFrame]

theorem prepared_identity {pin img : Array String} {n : String} {f : Frame}
    (static : staticOwner n = none) (tree : readsTree n = false) (builder : builderAdaptName n = false) :
    prepared pin img n f = some f := by
  exact prepared_small static tree builder

theorem eval_selected_child {C : Type} (m : Machine C) (d : Nat) (c : C) (n : String)
    (direct : (m.policy c).child n = true) {vs : List Val} {s : Store} {f : Frame}
    {child : C} (chosen : m.pick c n vs s = some (f,child)) :
    (m.eval (d+1) c).call n vs s = f.invoke (fun _ => m.eval d child) := by
  have first := (Bool.and_eq_true_iff.mp direct).1
  have noWrapper := (Bool.not_eq_true' _).mp (Bool.and_eq_true_iff.mp direct).2
  have outside : (m.policy c).outside n = false := by simp [Policy.outside,Policy.first,first]
  simp only [Machine.eval,noWrapper,outside,Bool.false_eq_true,↓reduceIte,
    Machine.invoke,Machine.select,direct,chosen,Option.bind_some]

end RegexRel.OneReader.ClosedRegistry.ParseFit
