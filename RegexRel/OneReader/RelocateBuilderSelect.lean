import RegexRel.OneReader.RelocateSelect
import RegexRel.OneReader.RelocateBuilderFrame
import RegexRel.OneReader.BuilderRecRepeatLowered

/-! Image and selection checks for the actual construction path. The
observed evaluator and ordinary evaluator select the same nonjournal
builder frame. ABI preparation is restricted to its checked private slots. -/
namespace RegexRel.OneReader.Relocate
open ValueMemory ClosedImage ClosedStack ClosedRegistry ClosedCallbacks
open ClosedRegistry.ParseFit (eval_selected_child)
set_option maxRecDepth 22000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

inductive BuilderBody
  | entry | build | «repeat» | empty | state | epsilon | transition | stateDefault

def BuilderBody.name : BuilderBody → String
  | .entry => "Nfa::from_expr"
  | .build => "nfa::Builder::build"
  | .repeat => "nfa::Builder::repeat"
  | .empty => "nfa::Builder::empty"
  | .state => "nfa::Builder::state"
  | .epsilon => "nfa::Builder::epsilon"
  | .transition => "nfa::Builder::transition"
  | .stateDefault => "<State as Default>::default"

def BuilderBody.code : BuilderBody → List Code
  | .entry => BuilderEntry.code
  | .build => BuilderBuildCapture.buildCode
  | .repeat => BuilderRecRepeatCapture.repeatCode
  | .empty => BuilderLeavesCode.builderEmptyCode
  | .state => BuilderLeavesCode.builderStateCode
  | .epsilon => BuilderLeavesCode.builderEpsilonCode
  | .transition => BuilderLeavesCode.builderTransitionCode
  | .stateDefault => BuilderLeavesCode.stateDefaultCode

def BuilderBody.arity : BuilderBody → Nat
  | .stateDefault => 0
  | .entry | .empty | .state => 1
  | .build => 2
  | .epsilon => 3
  | .transition | .repeat => 4

def BuilderBody.guard : BuilderBody → Body → Bool
  | .entry | .build | .repeat => fun b => b.locals.all (fun l => decide (l.1 < treeSlot))
  | .epsilon | .transition => unitReturn
  | _ => fun _ => true

def BuilderBody.gate (pin img : Array String) (id : BuilderBody) : Bool :=
  codeGate pin img id.name id.code id.arity &&
    (directBody pin img id.name).any id.guard

def BuilderBody.prepare : BuilderBody → Store → Option Store
  | .entry, s => do
      let v ← readRef s (s 1)
      return (s.set treeSlot (pinTree [] v)).set 1 (.ref treeSlot [])
  | .build, s | .repeat, s => do
      let v ← readRef s (s 2)
      return (s.set treeSlot (scopeTree treeSlot v)).set 2 (.ref treeSlot [])
  | .epsilon, s | .transition, s => some (s.set 0 (.node "()" []))
  | _, s => some s

theorem BuilderBody.prepare_frame (id : BuilderBody) {pin img : Array String} {b : Body} {f : Frame}
    (loaded : directBody pin img id.name = some b) (guarded : id.guard b = true) :
    prepared pin img id.name f = (id.prepare f.initial).map (fun start => { f with initial := start }) := by
  have off : staticOwner id.name = none := by cases id <;> rfl
  simp only [prepared,withStatic,off,Option.bind_some]
  cases id <;> simp only [BuilderBody.name,BuilderBody.guard,treeSlot] at loaded guarded
  all_goals
    simp [withTree,withBuilderView,withBuilderTree,withBuilderUnit,anchorTreeName,readsPinnedTree,readsTree,builderTreeName,builderUnitName,
      BuilderBody.name,BuilderBody.prepare,loaded,guarded,treeSlot,_root_.guard,Bind.bind,Pure.pure]
  all_goals
    try cases readRef f.initial (f.initial 2) <;> rfl
  case entry =>
    split
    · rfl
    · rename_i contrary
      exact (contrary guarded).elim

inductive BuilderCaller : ClosedRegistry.Place → Prop
  | membership : BuilderCaller .matchCore
  | empty : BuilderCaller .emptyCore
  | binary : BuilderCaller .binaryCore
  | ordinary (parent : String) (off : Ordinary parent) : BuilderCaller (.direct parent)

theorem BuilderBody.no_child (id : BuilderBody) : isChildName id.name = false := by cases id <;> decide
theorem BuilderBody.quiet (id : BuilderBody) : LiveRelationJournal.kind id.name = none := by cases id <;> rfl

theorem BuilderBody.no_instrument (id : BuilderBody) {caller : ClosedRegistry.Place} (allowed : BuilderCaller caller)
    (args : List Val) (s : Store) (f : Frame) : Sync.observeFrame caller.journalOwner id.name args s f = f := by
  cases allowed with
  | membership | empty | binary => cases id <;> rfl
  | ordinary parent off => change (ClosedRegistry.Place.direct parent).journalOwner = .other at off; simp [off,Sync.observeFrame]

theorem BuilderBody.standard (id : BuilderBody) (m : Setup) {caller : ClosedRegistry.Place} (allowed : BuilderCaller caller)
    (args : List Val) (s : Store) : m.pick caller id.name args s = m.standardPick caller id.name args s := by
  cases allowed <;> cases id <;> rfl

theorem BuilderBody.tail (id : BuilderBody) {k : Nat} (room : 200 < k) (args : List Val) (s start : Store)
    (prepared : id.prepare (enter k args s) = some start) (q : Nat) :
    start (q+k) = push k (s q) := by
  have tail := enter_tail k args s q
  have far0 : q+k ≠ 0 := by omega
  have nonzero : k ≠ 0 := by omega
  have far1 : q+k ≠ 1 := by omega
  have far2 : q+k ≠ 2 := by omega
  have far198 : q+k ≠ treeSlot := by simp [treeSlot]; omega
  cases id <;> simp only [BuilderBody.prepare,Bind.bind,Option.bind_eq_some_iff] at prepared
  all_goals
    first
    | (obtain ⟨_,_,eq⟩ := prepared; cases Option.some.inj eq; simpa [Store.set,far0,far1,far2,far198,nonzero] using tail)
    | (cases Option.some.inj prepared; simpa [Store.set,far0,nonzero] using tail)

theorem BuilderBody.eval_on (live : Bool) (m : Setup) {caller : ClosedRegistry.Place} (allowed : BuilderCaller caller)
    (id : BuilderBody) (direct : caller.policy.child id.name = true)
    (image : id.gate m.pin m.img = true) :
    ∃ k, 200 < k ∧ ∀ (d : Nat) (vs : List Val) (s start : Store), vs.length = id.arity →
      id.prepare (enter k vs s) = some start →
      ((engine live m).eval (d+1) caller).call id.name vs s =
        (run ((engine live m).eval d (.direct id.name)) id.code m.fuel 0 start).bind (finish k) := by
  obtain ⟨gate,view⟩ := Bool.and_eq_true_iff.mp image
  obtain ⟨b,loaded,choose⟩ := codeGate_select gate
  have guarded : id.guard b = true := by simpa [loaded] using view
  refine ⟨width b,cast_private b,?_⟩
  intro d vs s start args prepared
  let f := makeFrame b id.code m.fuel vs s
  have prep : ClosedRegistry.prepared m.pin m.img id.name f = some {f with initial := start} := by
    rw [id.prepare_frame loaded guarded]
    exact congrArg (Option.map fun t => { f with initial := t }) prepared
  have slot : Sync.available m.pin m.img id.name = true := by cases id <;> rfl
  have chosen : (engine live m).pick caller id.name vs s = some ({f with initial := start},.direct id.name) := by
    rw [engine_pick live m caller id.quiet]
    change m.pick caller id.name vs s = _
    rw [id.standard m allowed]
    unfold Setup.standardPick
    have off : id.name ≠ scalarCallName := by cases id <;> decide
    simp [off,id.no_child,choose _ _ _ args,Sync.prepare,slot,f,prep,id.no_instrument allowed]
  exact eval_selected_child (engine live m) d caller id.name direct chosen

def BuilderBody.deadRegion : BuilderBody → Nat → Bool
  | .state => (· == 0)
  | .build => (· != 38)
  | .repeat => (· != 32)
  | _ => fun _ => true

def BuilderBody.dormant : BuilderBody → Bool
  | .build | .repeat | .empty | .state => true
  | _ => false

theorem BuilderBody.low (id : BuilderBody) : low id.code = true := by cases id <;> decide

theorem BuilderBody.dead (id : BuilderBody) (yes : id.dormant = true) :
    deadAudit 0 id.deadRegion id.code = true := by cases id <;> (try contradiction) <;> decide

theorem BuilderBody.dead_entry (id : BuilderBody) : id.deadRegion 0 = true := by cases id <;> rfl

def builderGate (pin img : Array String) : Bool :=
  ([.entry,.build,.repeat,.empty,.state,.epsilon,.transition,.stateDefault] : List BuilderBody).all
    (BuilderBody.gate pin img)

theorem builderGate_at {pin img : Array String} (image : builderGate pin img = true) (id : BuilderBody) :
    id.gate pin img = true := List.all_eq_true.mp image id (by cases id <;> simp)

end RegexRel.OneReader.Relocate
