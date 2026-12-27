module

public import RegexRel.SourceMatch.Trust.MirFrame14

/-! Typed local execution of the three blocks of Interval::new. The
numeric operands have a u32 representation, rather than unbounded inputs.
The switch consumes the boolean it actually computed; the return consumes
the constructed value from _0. The panic exit is distinct from an invalid
local execution. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirInterval14

open MirFrame14

abbrev U32 := Fin (2^32)

def scalarWord (s : Scalar) : U32 :=
  ⟨s.val,by have h := s.property.1; omega⟩

inductive Value where
  | word (w : U32)
  | scalar (c : Scalar)
  | boolean (b : Bool)
  | interval (lo hi : U32)

def copyable : Value → Bool
  | .word _ | .scalar _ | .boolean _ | .interval _ _ => true

def readWord (f : Frame Value) (op : Operand) : Option (U32 × Frame Value) := do
  let (.word w,g) ← fetch copyable f op | none
  return (w,g)

def readBool (f : Frame Value) (op : Operand) : Option (Bool × Frame Value) := do
  let (.boolean b,g) ← fetch copyable f op | none
  return (b,g)

def readScalar (f : Frame Value) (op : Operand) : Option (Scalar × Frame Value) := do
  let (.scalar c,g) ← fetch copyable f op | none
  return (c,g)

inductive Instr where
  | le (dest : Nat) (left right : Operand)
  | interval (dest : Nat) (left right : Operand)
  | castChar (dest : Nat) (source : Operand)
  deriving DecidableEq, Repr

def Instr.exec (i : Instr) (f : Frame Value) : Option (Frame Value) :=
  match i with
  | .le k a b => do
    let (x,g) ← readWord f a
    let (y,h) ← readWord g b
    init h k (.boolean (decide (x.val ≤ y.val)))
  | .interval k a b => do
    let (x,g) ← readWord f a
    let (y,h) ← readWord g b
    init h k (.interval x y)
  | .castChar k src => do
    let (c,g) ← readScalar f src
    init g k (.word (scalarWord c))

def instructions (f : Frame Value) : List Instr → Option (Frame Value)
  | [] => some f
  | i::is => (i.exec f).bind (fun g => instructions g is)

inductive Terminator where
  | switchBool (source : Operand) (onZero onNonzero : Nat)
  | panic
  | ret
  deriving DecidableEq, Repr

inductive Exit where
  | returned (v : Value)
  | panicked

inductive Transfer where
  | next (pc : Nat)
  | halt (exit : Exit)

def Terminator.exec (t : Terminator) (f : Frame Value) : Option (Transfer × Frame Value) :=
  match t with
  | .switchBool op j k => do
    let (b,g) ← readBool f op
    return (.next (if b then k else j),g)
  | .panic => some (.halt .panicked,f)
  | .ret => do
    let (v,g) ← fetch copyable f (.move 0)
    return (.halt (.returned v),g)

structure BB where
  ops : List Instr
  term : Terminator
  deriving DecidableEq, Repr

def BB.step (b : BB) (f : Frame Value) : Option (Transfer × Frame Value) :=
  (instructions f b.ops).bind b.term.exec

def run (code : List BB) : Nat → Nat → Frame Value → Option (Exit × Frame Value × List Nat)
  | 0,_,_ => none
  | fuel+1,pc,f => do
    let b ← code[pc]?
    let (transfer,g) ← b.step f
    match transfer with
    | .halt e => some (e,g,[pc])
    | .next label => do
      let (e,h,trace) ← run code fuel label g
      return (e,h,pc::trace)

def code : List BB :=
  [⟨[.le 3 (.copy 1) (.copy 2)],.switchBool (.move 3) 1 2⟩,
   ⟨[],.panic⟩,
   ⟨[.interval 0 (.copy 1) (.copy 2)],.ret⟩]

def entry (lo hi : U32) : Frame Value :=
  args [.word lo,.word hi]

def cleared (lo hi : U32) : Frame Value :=
  put (entry lo hi) 3 none

def successFrame (lo hi : U32) : Frame Value :=
  put (cleared lo hi) 0 none

/-- End-to-end evaluation from parameter locals to actual return or panic,
including the visited block labels and the consumed temporary locals. -/
theorem complete (lo hi : U32) :
    run code 2 0 (entry lo hi) =
      if lo.val ≤ hi.val then some (.returned (.interval lo hi),successFrame lo hi,[0,2])
      else some (.panicked,cleared lo hi,[0,1]) := by
  by_cases ordered : lo.val ≤ hi.val
  · simp [run,code,BB.step,instructions,Instr.exec,Terminator.exec,readWord,readBool,
      fetch,copyable,init,entry,args,install,put,ordered,successFrame,cleared,empty]
    funext j
    simp [put]
    by_cases h : j = 0 <;> by_cases h3 : j = 3 <;> simp [h,h3]
  · simp [run,code,BB.step,instructions,Instr.exec,Terminator.exec,readWord,readBool,
      fetch,copyable,init,entry,args,install,put,ordered,cleared,empty]
    funext j
    simp [put]
    by_cases h3 : j = 3 <;> simp [h3]

def result (f : Frame Value) : Option Value := do
  let (v,_,_) ← run code 2 0 f
  match v with
  | .returned ret => some ret
  | .panicked => none

theorem return_exact (lo hi : U32) : result (entry lo hi) =
    if lo.val ≤ hi.val then some (.interval lo hi) else none := by
  rw [result,complete]
  by_cases ordered : lo.val ≤ hi.val <;> simp [ordered]

theorem returned_locals (lo hi : U32) :
    successFrame lo hi 0 = none ∧ successFrame lo hi 3 = none ∧
    successFrame lo hi 1 = some (.word lo) ∧ successFrame lo hi 2 = some (.word hi) := by
  simp [successFrame,cleared,entry,args,install,put,empty]

/-- The actual from_interval call site first casts the two char arguments,
then transfers the two u32 temporaries with moves into Interval::new.
This region ends at the call return (bb2); allocation and the subsequent
normalization caller are not yet part of this execution. -/
def charEntry (lo hi : Scalar) : Frame Value := args [.scalar lo,.scalar hi]

def charCasts (f : Frame Value) : Option (Frame Value) :=
  instructions f [.castChar 6 (.copy 1),.castChar 7 (.copy 2)]

def childCall (f : Frame Value) : Option (Frame Value) :=
  call copyable result f [.move 6,.move 7] 5

def fromCall (f : Frame Value) : Option (Frame Value) :=
  (charCasts f).bind childCall

def callFrame (lo hi : Scalar) : Frame Value :=
  put (put (put (charEntry lo hi) 6 none) 7 none) 5
    (some (.interval (scalarWord lo) (scalarWord hi)))

theorem child_call_exact (lo hi : Scalar) :
    fromCall (charEntry lo hi) =
      if lo.val ≤ hi.val then some (callFrame lo hi) else none := by
  have h : result (args [.word (scalarWord lo),.word (scalarWord hi)]) =
      if lo.val ≤ hi.val then some (.interval (scalarWord lo) (scalarWord hi)) else none :=
    return_exact (scalarWord lo) (scalarWord hi)
  change result (put (put empty 1 (some (.word (scalarWord lo)))) 2 (some (.word (scalarWord hi)))) = _ at h
  by_cases ordered : lo.val ≤ hi.val
  · simp [fromCall,charCasts,childCall,instructions,Instr.exec,readScalar,fetch,copyable,
      init,charEntry,args,install,put,empty,call,collect,ordered,h,callFrame]
    funext j
    simp [put]
    by_cases h5 : j = 5 <;> by_cases h6 : j = 6 <;> by_cases h7 : j = 7 <;> simp [h5,h6,h7]
  · simp [fromCall,charCasts,childCall,instructions,Instr.exec,readScalar,fetch,copyable,
      init,charEntry,args,install,put,empty,call,collect,ordered,h]

theorem caller_locals (lo hi : Scalar) :
    callFrame lo hi 1 = some (.scalar lo) ∧ callFrame lo hi 2 = some (.scalar hi) ∧
    callFrame lo hi 5 = some (.interval (scalarWord lo) (scalarWord hi)) ∧
    callFrame lo hi 6 = none ∧ callFrame lo hi 7 = none ∧ callFrame lo hi 0 = none := by
  simp [callFrame,charEntry,args,install,put,empty]

end RegexRel.SourceMatch.Trust.MirInterval14
