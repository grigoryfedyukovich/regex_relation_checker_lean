import RegexRel.OneReader.CharsetViews
import RegexRel.OneReader.Union
import RegexRel.OneReader.ClosedDirectCharset
import Batteries.Tactic.OpenPrivate

/-! Checked set operations retain each original executable world,
logical slice input, loop budget, and retirement check. -/
namespace RegexRel.OneReader.CharsetViews
open LinkedBodies (Capture)
open ValueMemory (Frame directFrameAllowed typedAuditGate)
open private CharsetViews.Kind.capture CharsetViews.entry CharsetViews.world CharsetViews.fromRef
  CharsetViews.decodeAlphabet CharsetViews.base from RegexRel.OneReader.CharsetViews
open private AlphabetUniverse.world from RegexRel.OneReader.AlphabetUniverse
open private Union.rawGate Union.width from RegexRel.OneReader.Union
open private PushMerged.enter from RegexRel.OneReader.PushMerged
open private ScalarIntervals.promoted ScalarIntervals.idle ScalarIntervals.wrapperText
  ScalarIntervals.wrapperWorld ScalarIntervals.scalarWorld from RegexRel.OneReader.ScalarIntervals
set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

inductive DirectSetRole where
  | view (fuel : Nat)
  | union
  | intersect (ctor : List Code)
  | subtract
  | normalize
  | scalar (mode : Alphabet)
  | merged
  | interval

def DirectSetRole.world (img : Array String) : DirectSetRole → World
  | .view fuel => CharsetViews.world img fuel
  | .union => Union.world img
  | .intersect ctor => Intersection.world ctor
  | .subtract => Subtraction.world
  | .normalize => AlphabetUniverse.world
  | .scalar mode => ScalarIntervals.scalarWorld mode
  | .merged => PushMerged.world
  | .interval => EscapeLiteral.ConstructorWorld.inert

structure DirectSet where
  capture : Capture
  frame : Frame
  role : DirectSetRole

def DirectSet.invoke (img : Array String) (p : DirectSet) : Option (Val × Store) :=
  p.frame.invoke (fun _ => p.role.world img)

def DirectSet.checked (img : Array String) (name : String) (p : DirectSet) : Bool :=
  directFrameAllowed name p.capture && typedAuditGate p.capture img p.frame.code && (p.frame.pc == 0)

def selectView (k : Kind) (img : Array String) (index fuel : Nat) (seed caller : Store)
    (xs : List Interval) (mode : Alphabet) : Option DirectSet := do
  guard (check k img)
  let code ← compile (CharsetViews.Kind.capture k).text
  return ⟨CharsetViews.Kind.capture k,⟨index,code,6,0,CharsetViews.entry seed xs mode,fun t => do
    let (out,.released,_,none) := observe k t | none
    return (out,caller)⟩,.view fuel⟩

theorem selectView_call (k : Kind) (img : Array String) (index fuel : Nat) (seed caller : Store)
    (xs : List Interval) (mode : Alphabet) :
    (do
      let (out,.released,_,none) ← runChecked k img seed xs mode fuel | none
      return (out,caller)) = (selectView k img index fuel seed caller xs mode).bind (DirectSet.invoke img) := by
  cases gate : check k img <;>
    simp [runChecked,selectView,gate,guard,Bind.bind,Option.bind_assoc,DirectSet.invoke,DirectSetRole.world,Frame.invoke]

def selectUnion (img : Array String) (index : Nat) (seed caller : Store) (xs ys : List Interval) : Option DirectSet := do
  guard (Union.rawGate img)
  let g ← compileTyped Union.width Union.capture.text
  return ⟨Union.capture,⟨index,g,Union.fuel xs ys,0,Union.frame seed xs ys,fun t => some (t 0,caller)⟩,.union⟩

theorem selectUnion_call (img : Array String) (index : Nat) (seed caller : Store) (xs ys : List Interval) :
    (Union.runChecked img seed xs ys).map (·,caller) =
      (selectUnion img index seed caller xs ys).bind (DirectSet.invoke img) := by
  cases gate : Union.rawGate img <;>
    simp [Union.runChecked,selectUnion,gate,guard,Bind.bind,Option.bind_assoc,Option.map_eq_bind,
      DirectSet.invoke,DirectSetRole.world,Frame.invoke]

def selectSubtract (img : Array String) (index : Nat) (seed caller : Store) (xs ys : List Interval) : Option DirectSet := do
  guard (Subtraction.capture.check img)
  let g ← compile Subtraction.capture.text
  return ⟨Subtraction.capture,⟨index,g,Subtraction.fuel xs ys,0,Subtraction.frame seed xs ys,
    fun t => some (t 0,caller)⟩,.subtract⟩

theorem selectSubtract_call (img : Array String) (index : Nat) (seed caller : Store) (xs ys : List Interval) :
    (Subtraction.runChecked img seed xs ys).map (·,caller) =
      (selectSubtract img index seed caller xs ys).bind (DirectSet.invoke img) := by
  cases gate : Subtraction.capture.check img <;>
    simp [Subtraction.runChecked,selectSubtract,gate,guard,Bind.bind,Option.bind_assoc,Option.map_eq_bind,
      DirectSet.invoke,DirectSetRole.world,Frame.invoke]

def selectIntersect (img : Array String) (index fuel : Nat) (seed caller : Store) (xs ys : List Interval) :
    Option DirectSet := do
  guard (Intersection.check img)
  let ctor ← compile Intersection.newText
  let code ← compile Intersection.mainText
  return ⟨Intersection.mainCapture,⟨index,code,fuel,0,Intersection.frame seed xs ys,
    fun t => some (t 0,caller)⟩,.intersect ctor⟩

theorem selectIntersect_call (img : Array String) (index fuel : Nat) (seed caller : Store) (xs ys : List Interval) :
    (Intersection.runChecked img seed xs ys fuel).map (·,caller) =
      (selectIntersect img index fuel seed caller xs ys).bind (DirectSet.invoke img) := by
  simp [Intersection.runChecked,selectIntersect,Bind.bind,Option.bind_assoc,Option.map_eq_bind,
    DirectSet.invoke,DirectSetRole.world,Frame.invoke]

def selectNormalize (img : Array String) (index : Nat) (s : Store) (v : Val) : Option DirectSet := do
  guard (AlphabetUniverse.check img)
  let code ← compile AlphabetUniverse.normalizeCapture.text
  return ⟨AlphabetUniverse.normalizeCapture,⟨index,code,32,0,s.set 1 v,fun t => do
    let .released := t 10 | none
    return (t 0,s)⟩,.normalize⟩

theorem selectNormalize_call (img : Array String) (index : Nat) (s : Store) (v : Val) :
    (do let (out,.released) ← AlphabetUniverse.normalize img s v | none
        return (out,s)) = (selectNormalize img index s v).bind (DirectSet.invoke img) := by
  cases gate : AlphabetUniverse.check img <;>
    simp [AlphabetUniverse.normalize,selectNormalize,gate,guard,Bind.bind,Option.bind_assoc,
      DirectSet.invoke,DirectSetRole.world,Frame.invoke]
  congr 1
  funext _
  congr 1
  funext t
  cases t 10 <;> rfl

def selectScalar (img : Array String) (index : Nat) (s : Store) (mode : Alphabet) : Option DirectSet := do
  guard (ScalarIntervals.check img)
  let body ← compile (ScalarIntervals.promoted mode).text
  let p ← run ScalarIntervals.idle body 1 0 s
  let .ref addr path := p 0 | none
  let data ← sub (p addr) path
  let live := s.set (ScalarIntervals.root mode) data
  let cast ← compile (ScalarIntervals.wrapperText mode)
  let slice ← run (ScalarIntervals.wrapperWorld mode) cast 1 0 live
  let .ref chosen [] := slice 0 | none
  guard (chosen = ScalarIntervals.root mode)
  let select ← compile ScalarIntervals.scalarCapture.text
  return ⟨ScalarIntervals.scalarCapture,⟨index,select,3,0,live.set 1 (ScalarIntervals.tag mode),
    fun t => some (t 0,live)⟩,.scalar mode⟩

theorem selectScalar_call (img : Array String) (index : Nat) (s : Store) (mode : Alphabet) :
    ScalarIntervals.invoke img s mode = (selectScalar img index s mode).bind (DirectSet.invoke img) := by
  by_cases gate : ScalarIntervals.check img = true
  · simp [ScalarIntervals.invoke,selectScalar,gate,guard,Bind.bind,Option.bind_assoc]
    congr 1
    funext body
    congr 1
    funext p
    cases h : p 0 <;> try rfl
    next addr path =>
      simp only [h,Option.bind_assoc]
      congr 1
      funext data
      congr 1
      funext cast
      congr 1
      funext slice
      cases got : slice 0 <;> try rfl
      next chosen path =>
        cases path with
        | nil =>
          by_cases same : chosen = ScalarIntervals.root mode
          · simp [got,same,guard,DirectSet.invoke,DirectSetRole.world,Frame.invoke,Option.bind_assoc]
          · simp [got,same,guard]
        | cons x xs => rfl
  · simp [ScalarIntervals.invoke,selectScalar,gate,guard]


def selectMerged (img : Array String) (index : Nat) (s : Store) (target incoming : Val) :
    Option DirectSet := do
  guard (PushMerged.capture.check img)
  let .ref root path := target | none
  let buffer ← sub (s root) path
  let code ← compile PushMerged.capture.text
  return ⟨PushMerged.capture,⟨index,code,8,0,PushMerged.enter s buffer incoming,fun t => do
      let out ← put (t 20) (s root) path
      return (t 0,s.set root out)⟩,.merged⟩

theorem selectMerged_call (img : Array String) (index : Nat) (s : Store) (target incoming : Val) :
    PushMerged.invoke img s target incoming = (selectMerged img index s target incoming).bind (DirectSet.invoke img) := by
  cases gate : PushMerged.capture.check img <;>
    simp [PushMerged.invoke,selectMerged,gate,guard,Bind.bind,Option.bind_assoc,
      DirectSet.invoke,DirectSetRole.world,Frame.invoke]
  split <;> simp_all [Option.bind_assoc,DirectSet.invoke,DirectSetRole.world,Frame.invoke]


def selectIntersectionInterval (img : Array String) (index : Nat) (s : Store) (lo hi : Nat)
    (ctor : List Code) : Option DirectSet := do
  guard (Intersection.newCapture.check img)
  guard (decide (compile Intersection.newCapture.text = some ctor))
  return ⟨Intersection.newCapture,⟨index,ctor,2,0,(s.set 1 (.nat lo)).set 2 (.nat hi),
    fun t => some (t 0,s)⟩,.interval⟩

def DirectSetRole.select (img : Array String) (role : DirectSetRole) (index : Nat)
    (name : String) (args : List Val) (s : Store) : Option DirectSet :=
  match role,name,args with
  | .view _,"Alphabet::scalar_intervals",[mode] => do
    selectScalar img index s (← CharsetViews.decodeAlphabet mode)
  | .view _,"CharSet::from_u32_intervals",[v] => selectNormalize img index s v
  | .view _,"CharSet::subtract",[l,r] => do
    selectSubtract img index CharsetViews.base s (← CharsetViews.fromRef s l) (← CharsetViews.fromRef s r)
  | .view fuel,"CharSet::intersect",[l,r] => do
    selectIntersect img index fuel CharsetViews.base s (← CharsetViews.fromRef s l) (← CharsetViews.fromRef s r)
  | .intersect ctor,"Interval::new",[.nat lo,.nat hi] => selectIntersectionInterval img index s lo hi ctor
  | .union,"CharSet::push_merged",[r,incoming] => selectMerged img index s r incoming
  | _,_,_ => none

theorem selectIntersectionInterval_sound {img index s lo hi ctor p}
    (selected : selectIntersectionInterval img index s lo hi ctor = some p) :
    ((Intersection.world ctor).call "Interval::new" [.nat lo,.nat hi] s) = p.invoke img := by
  unfold selectIntersectionInterval at selected
  simp only [Bind.bind] at selected
  obtain ⟨_,_,selected⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨_,_,selected⟩ := Option.bind_eq_some_iff.mp selected
  cases selected
  change (Intersection.construct ctor s lo hi).map (·,s) = _
  simp [Intersection.construct,DirectSet.invoke,DirectSetRole.world,EscapeLiteral.ConstructorWorld.inert,
    Frame.invoke,Option.map_eq_bind,Option.bind_assoc,Function.comp_def]

end RegexRel.OneReader.CharsetViews
