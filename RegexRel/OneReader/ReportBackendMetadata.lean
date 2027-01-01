import RegexRel.OneReader.Leaves
import RegexRel.OneReader.ReportAssumptionsNative

/-! For the concrete AutomataBackend receiver of the Match route, run the
pinned name, version, default orientation, default orientation_selection
and default witness_order bodies. The report's rebased Backend token is
admitted only on this route, whose external caller already checked the
actual dynamic trait and concrete backend owner. No metadata result is
supplied to the new interpreter services. -/
namespace RegexRel.OneReader.ReportBackendMetadata
open MatchRelA4BaseReport (Runtime Value invocationRuntime)
open MatchJSON (Settings)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

structure Gates (img : Array String) : Prop where
  name : Leaves.Id.backendName.capture.check img = true
  version : Leaves.Id.backendVersion.capture.check img = true
  orientation : Leaves.Id.orientation.capture.check img = true
  selection : Leaves.Id.selection.capture.check img = true
  witness : Leaves.Id.witnessOrder.capture.check img = true

def gate (img : Array String) : Bool :=
  Leaves.Id.backendName.capture.check img && Leaves.Id.backendVersion.capture.check img &&
  Leaves.Id.orientation.capture.check img && Leaves.Id.selection.capture.check img &&
  Leaves.Id.witnessOrder.capture.check img

theorem gates {img : Array String} (ok : gate img = true) : Gates img := by
  simp only [gate,Bool.and_eq_true,and_assoc] at ok
  exact ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2⟩

/-- Coherence with the old report model, not a premise for the executing
metadata service. Native forward AutomataBackend supplies these values. -/
structure Fits (r : Runtime) (enc : Value → Val) : Prop where
  name : r.name = "in_process_automata"
  version : r.version = "0.1.2"
  orientation : r.orientation = "forward"
  selection : enc r.selection = .node "None" []
  witness : r.witnessOrder = "shortest_codepoint_length_then_lowest_scalar_value"

theorem native_fits (cfg : Settings) (enc : Value → Val)
    (absent : enc .absent = .node "None" []) :
    Fits (invocationRuntime cfg .automata .forward) enc := ⟨rfl,rfl,rfl,absent,rfl⟩

/-- Rebase the already checked concrete receiver in the leaf's own frame.
The leaf body, not the legacy Runtime, computes the result. -/
def leaf (img : Array String) (id : Leaves.Id) : Option Val :=
  Leaves.runChecked id.capture img Leaves.world
    ((BaseReport.scratch.set 10 (.node "AutomataBackend" [])).set 1 (.ref 10 []))

theorem leaf_name {img} (ok : Gates img) : leaf img .backendName = some (.str "in_process_automata") := by
  rw [leaf,Leaves.runChecked_eq _ _ _ _ ok.name,Leaves.backendName_exact]

theorem leaf_version {img} (ok : Gates img) : leaf img .backendVersion = some (.str "0.1.2") := by
  rw [leaf,Leaves.runChecked_eq _ _ _ _ ok.version,Leaves.backendVersion_exact]

theorem leaf_orientation {img} (ok : Gates img) : leaf img .orientation = some (.str "forward") := by
  rw [leaf,Leaves.runChecked_eq _ _ _ _ ok.orientation,Leaves.orientation_exact]

theorem leaf_selection {img} (ok : Gates img) : leaf img .selection = some (.node "None" []) := by
  rw [leaf,Leaves.runChecked_eq _ _ _ _ ok.selection,Leaves.selection_exact]

theorem leaf_witness {img} (ok : Gates img) :
    leaf img .witnessOrder = some (.str "shortest_codepoint_length_then_lowest_scalar_value") := by
  rw [leaf,Leaves.runChecked_eq _ _ _ _ ok.witness,Leaves.witnessOrder_exact]

def semanticsWorld (img : Array String) : World where
  tagNumber _ := 0
  const _ := none
  call
    | "<dyn RelationBackend as RelationBackend>::witness_order", [.node "Backend" []], s =>
      (leaf img .witnessOrder).map (·,s)
    | _,_,_ => none

private theorem world_eq {a b : World} (tags : a.tagNumber = b.tagNumber)
    (constants : a.const = b.const) (calls : a.call = b.call) : a = b := by
  cases a; cases b
  cases tags; cases constants; cases calls
  rfl

theorem semantics_same {img r enc} (gate : Gates img) (fits : Fits r enc) :
    semanticsWorld img = ReportHelpers.semanticsWorld r := by
  refine world_eq (a := semanticsWorld img) (b := ReportHelpers.semanticsWorld r) rfl rfl ?_
  funext name args s
  simp only [semanticsWorld,ReportHelpers.semanticsWorld,leaf_witness gate,fits.witness,Option.map_some]
  rfl

/-- Override only the four checked metadata callees and the semantics
callee which itself calls the fifth checked metadata leaf. All ordinary
E3 contracts, timing updates, and drop operations stay unchanged. -/
def replace (img : Array String) (old : World) : World :=
  {old with call := fun name args s =>
    match name,args with
    | "<dyn RelationBackend as RelationBackend>::name",[.node "Backend" []] =>
        (leaf img .backendName).map (·,s)
    | "<dyn RelationBackend as RelationBackend>::version",[.node "Backend" []] =>
        (leaf img .backendVersion).map (·,s)
    | "<dyn RelationBackend as RelationBackend>::orientation",[.node "Backend" []] =>
        (leaf img .orientation).map (·,s)
    | "<dyn RelationBackend as RelationBackend>::orientation_selection",[.node "Backend" []] =>
        (leaf img .selection).map (·,s)
    | "semantics",[config,.node "Backend" []] => do
        let cfg ← BaseReport.resolveConfig s config
        let value ← ReportHelpers.semanticsBody.invoke img (semanticsWorld img)
          (ReportHelpers.semanticsInput BaseReport.scratch cfg)
        return (value,s)
    | _,_ => old.call name args s}

theorem base_same {img r enc} (gate : Gates img) (fits : Fits r enc) :
    replace img (BaseReport.world img r enc) = BaseReport.world img r enc := by
  refine world_eq (a := replace img (BaseReport.world img r enc)) (b := BaseReport.world img r enc) rfl rfl ?_
  funext name args s
  unfold replace
  dsimp only
  split
  · simp [leaf_name gate,BaseReport.world,fits.name]
  · simp [leaf_version gate,BaseReport.world,fits.version]
  · simp [leaf_orientation gate,BaseReport.world,fits.orientation]
  · simp [leaf_selection gate,BaseReport.world,fits.selection]
  · rw [semantics_same gate fits]
    rfl
  · rfl

theorem unsupported_same {img r enc} (gate : Gates img) (fits : Fits r enc) :
    replace img (UnsupportedReport.world img r enc) = UnsupportedReport.world img r enc := by
  refine world_eq (a := replace img (UnsupportedReport.world img r enc)) (b := UnsupportedReport.world img r enc) rfl rfl ?_
  funext name args s
  unfold replace
  dsimp only
  split
  · simp [leaf_name gate,UnsupportedReport.world,BaseReport.world,fits.name]
  · simp [leaf_version gate,UnsupportedReport.world,BaseReport.world,fits.version]
  · simp [leaf_orientation gate,UnsupportedReport.world,BaseReport.world,fits.orientation]
  · simp [leaf_selection gate,UnsupportedReport.world,BaseReport.world,fits.selection]
  · rw [semantics_same gate fits]
    rfl
  · rfl

end RegexRel.OneReader.ReportBackendMetadata
