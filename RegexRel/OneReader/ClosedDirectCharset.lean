import RegexRel.OneReader.EscapeLiteralConstructors
import RegexRel.OneReader.ValuePinnedFrameGate
import Batteries.Tactic.OpenPrivate

/-! The constructor frame retains the allocation slot check of its
original return adapter. Normalization retains the retired iterator
check and runs its own captured body and sort-key wrapper. -/
namespace RegexRel.OneReader.EscapeLiteral.ConstructorWorld
open EscapeLiteralCode
open LinkedBodies (Capture)
open ValueMemory (Frame directFrameAllowed typedAuditGate)
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

inductive DirectRole where
  | leaf
  | boxed (n : Nat)
  | digits
  | normalize

def DirectRole.world (img : Array String) : DirectRole → World
  | .leaf => inert
  | .boxed n => boxWorld img n
  | .digits => digitWorld img
  | .normalize => normalWorld

structure DirectCharset where
  capture : Capture
  frame : Frame
  role : DirectRole

def DirectCharset.invoke (img : Array String) (p : DirectCharset) : Option (Val × Store) :=
  p.frame.invoke (fun _ => p.role.world img)

def DirectCharset.checked (img : Array String) (name : String) (p : DirectCharset) : Bool :=
  directFrameAllowed name p.capture && typedAuditGate p.capture img p.frame.code && (p.frame.pc == 0)

def selectInterval (img : Array String) (index : Nat) (s : Store) (a b : Nat) : Option DirectCharset := do
  guard (intervalNewCheck img)
  let g ← intervalNewRead
  return ⟨intervalNewCapture,⟨index,g,3,0,intervalFrame a b,fun t => some (t 0,s)⟩,.leaf⟩

def selectNormalize (img : Array String) (index : Nat) (s : Store) (v : Val) : Option DirectCharset := do
  guard (AlphabetUniverse.check img)
  let g ← compile AlphabetUniverse.normalizeCapture.text
  return ⟨AlphabetUniverse.normalizeCapture,⟨index,g,64,0,normalizeFrame v,fun t => do
    let .released := t 10 | none
    return (t 0,s)⟩,.normalize⟩

private def selectBoxed (_img : Array String) (index : Nat) (s entered : Store)
    (capture : Capture) (code : Option (List Code)) (enabled : Bool) (n fuel : Nat) : Option DirectCharset := do
  guard enabled
  let g ← code
  return ⟨capture,⟨index,g,fuel,0,entered,fun t => do
    let .released := t slot | none
    return (t 0,s)⟩,.boxed n⟩

def selectSingleton (img : Array String) (index : Nat) (s : Store) (c : Char) : Option DirectCharset :=
  selectBoxed img index s (blank.set 1 (.char c)) singletonCapture singletonRead
    (singletonCheck img && oneGate img) 1 6

def selectFromInterval (img : Array String) (index : Nat) (s : Store) (lo hi : Char) : Option DirectCharset :=
  selectBoxed img index s ((blank.set 1 (.char lo)).set 2 (.char hi)) fromIntervalCapture fromIntervalRead
    (fromIntervalCheck img && oneGate img && AlphabetUniverse.check img) 1 7

def selectWord (img : Array String) (index : Nat) (s : Store) : Option DirectCharset :=
  selectBoxed img index s blank asciiWordCapture asciiWordRead
    (asciiWordCheck img && oneGate img && AlphabetUniverse.check img) 4 10

def selectSpace (img : Array String) (index : Nat) (s : Store) : Option DirectCharset :=
  selectBoxed img index s blank asciiSpaceCapture asciiSpaceRead
    (asciiSpaceCheck img && oneGate img && AlphabetUniverse.check img) 2 8

def selectDigits (img : Array String) (index : Nat) (s : Store) : Option DirectCharset := do
  guard (asciiDigitsCheck img && fromIntervalCheck img && oneGate img && AlphabetUniverse.check img)
  let g ← asciiDigitsRead
  return ⟨asciiDigitsCapture,⟨index,g,2,0,blank,fun t => some (t 0,s)⟩,.digits⟩

def selectShorthand (img : Array String) (index : Nat) (name : String) (args : List Val) (s : Store) :
    Option DirectCharset :=
  match name,args with
  | "CharSet::singleton",[.char c] => selectSingleton img index s c
  | "CharSet::from_interval",[.char lo,.char hi] => selectFromInterval img index s lo hi
  | "CharSet::ascii_digits",[] => selectDigits img index s
  | "CharSet::ascii_word",[] => selectWord img index s
  | "CharSet::ascii_space",[] => selectSpace img index s
  | _,_ => none

def DirectRole.select (img : Array String) (role : DirectRole) (index : Nat)
    (name : String) (args : List Val) (s : Store) : Option DirectCharset :=
  match role,name,args with
  | .boxed _,"Interval::new",[.nat a,.nat b] => selectInterval img index s a b
  | .boxed _,"CharSet::from_u32_intervals",[v] => selectNormalize img index s v
  | .digits,"CharSet::from_interval",[.char lo,.char hi] => selectFromInterval img index s lo hi
  | _,_,_ => none

theorem selectInterval_call (img : Array String) (index n : Nat) (s : Store) (a b : Nat) :
    (boxWorld img n).call "Interval::new" [.nat a,.nat b] s =
      (selectInterval img index s a b).bind (DirectCharset.invoke img) := by
  simp [boxWorld,runInterval,selectInterval,DirectCharset.invoke,DirectRole.world,Frame.invoke,
    Bind.bind,Option.bind_assoc]

theorem selectNormalize_call (img : Array String) (index n : Nat) (s : Store) (v : Val) :
    (boxWorld img n).call "CharSet::from_u32_intervals" [v] s =
      (selectNormalize img index s v).bind (DirectCharset.invoke img) := by
  simp [boxWorld,runNormalize,selectNormalize,DirectCharset.invoke,DirectRole.world,Frame.invoke,
    Bind.bind,Option.bind_assoc]
  congr 1
  funext _
  congr 1
  funext _
  congr 1
  funext t
  cases t 10 <;> rfl

private theorem selectBoxed_call (img : Array String) (index : Nat) (s entered : Store)
    (capture : Capture) (code : Option (List Code)) (enabled : Bool) (n fuel : Nat) :
    (do
      guard enabled
      let g ← code
      let t ← run (boxWorld img n) g fuel 0 entered
      let .released := t slot | none
      return (t 0,s)) = (selectBoxed img index s entered capture code enabled n fuel).bind (DirectCharset.invoke img) := by
  simp [selectBoxed,DirectCharset.invoke,DirectRole.world,Frame.invoke,Bind.bind,Option.bind_assoc]

theorem selectSingleton_call (img : Array String) (index : Nat) (s : Store) (c : Char) :
    (runSingleton img c).map (·,s) = (selectSingleton img index s c).bind (DirectCharset.invoke img) := by
  rw [selectSingleton,← selectBoxed_call]
  simp [runSingleton,Bind.bind,Option.map_eq_bind,Option.bind_assoc,Function.comp_def]
  congr 1
  funext _
  congr 1
  funext _
  congr 1
  funext t
  cases t slot <;> rfl

theorem selectFromInterval_call (img : Array String) (index : Nat) (s : Store) (lo hi : Char) :
    (runFromInterval img lo hi).map (·,s) = (selectFromInterval img index s lo hi).bind (DirectCharset.invoke img) := by
  rw [selectFromInterval,← selectBoxed_call]
  simp [runFromInterval,Bind.bind,Option.map_eq_bind,Option.bind_assoc,Function.comp_def]
  congr 1
  funext _
  congr 1
  funext _
  congr 1
  funext t
  cases t slot <;> rfl

theorem selectDigits_call (img : Array String) (index : Nat) (s : Store) :
    (runDigits img).map (·,s) = (selectDigits img index s).bind (DirectCharset.invoke img) := by
  simp [runDigits,selectDigits,DirectCharset.invoke,DirectRole.world,Frame.invoke,
    Bind.bind,Option.map_eq_bind,Option.bind_assoc,Function.comp_def]

theorem selectWord_call (img : Array String) (index : Nat) (s : Store) :
    (runWord img).map (·,s) = (selectWord img index s).bind (DirectCharset.invoke img) := by
  rw [selectWord,← selectBoxed_call]
  simp [runWord,Bind.bind,Option.map_eq_bind,Option.bind_assoc,Function.comp_def]
  congr 1
  funext _
  congr 1
  funext _
  congr 1
  funext t
  cases t slot <;> rfl

theorem selectSpace_call (img : Array String) (index : Nat) (s : Store) :
    (runSpace img).map (·,s) = (selectSpace img index s).bind (DirectCharset.invoke img) := by
  rw [selectSpace,← selectBoxed_call]
  simp [runSpace,Bind.bind,Option.map_eq_bind,Option.bind_assoc,Function.comp_def]
  congr 1
  funext _
  congr 1
  funext _
  congr 1
  funext t
  cases t slot <;> rfl

end RegexRel.OneReader.EscapeLiteral.ConstructorWorld
