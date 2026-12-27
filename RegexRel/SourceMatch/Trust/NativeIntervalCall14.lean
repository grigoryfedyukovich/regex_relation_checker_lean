module

public import RegexRel.SourceMatch.Trust.NativeFrame14
public import RegexRel.SourceMatch.Trust.MirSourceParserCall14
public import RegexRel.SourceMatch.Trust.MirIntervalAdmission14

/-! Execute the checked Interval::new body and its from_interval call site
using typed, bounded stack slots. Slot indices are relative to each frame.
The panic path keeps the caller's return destination uninitialized. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeIntervalCall14

open MirInterval14 (Value U32 scalarWord Instr Terminator)
open MirFrame14 (Operand)
open NativeFrame14 (Cell Stack Region fetch init collect enter splice localCells
  argumentCells setCell view)

inductive Outcome where
  | returned
  | panicked
  deriving DecidableEq, Repr

def word (capacity : Nat) (r : Region) (s : Stack Value) (op : Operand) :
    Option (U32 × Stack Value) := do
  let (.word w,t) ← fetch capacity r MirInterval14.copyable s op | none
  return (w,t)

def stepInstr (capacity : Nat) (r : Region) (s : Stack Value) :
    Instr → Option (Stack Value)
  | .castChar k op => do
    let (.scalar c,t) ← fetch capacity r MirInterval14.copyable s op | none
    init capacity r t k (.word (scalarWord c))
  | .le k a b => do
    let (x,t) ← word capacity r s a
    let (y,u) ← word capacity r t b
    init capacity r u k (.boolean (decide (x.val ≤ y.val)))
  | .interval k a b => do
    let (x,t) ← word capacity r s a
    let (y,u) ← word capacity r t b
    init capacity r u k (.interval x y)

def instructions (capacity : Nat) (r : Region) (s : Stack Value) :
    List Instr → Option (Stack Value)
  | [] => some s
  | i :: is => (stepInstr capacity r s i).bind (fun t => instructions capacity r t is)

def castCode : List Instr := [.castChar 6 (.copy 1), .castChar 7 (.copy 2)]

/-- A normal return exposes slot zero to the transfer, which owns its move. -/
def run (r : Region) (capacity : Nat) : Nat → Nat → Stack Value →
    Option (Outcome × Stack Value × List Nat)
  | 0,_,_ => none
  | fuel+1,pc,s => do
    let block ← MirInterval14.code[pc]?
    let t ← instructions capacity r s block.ops
    match block.term with
    | .ret => return (.returned,t,[pc])
    | .panic => return (.panicked,t,[pc])
    | .switchBool op onZero onNonzero => do
      let (.boolean b,u) ← fetch capacity r MirInterval14.copyable t op | none
      let (status,v,trace) ← run r capacity fuel (if b then onNonzero else onZero) u
      return (status,v,pc::trace)

def fromInterval (capacity : Nat) (caller callee : Region) (s : Stack Value) :
    Option (Outcome × Stack Value × List Nat) := do
  if caller.within capacity ∧ callee.within capacity ∧ caller.separate callee ∧
      8 ≤ caller.slots ∧ 5 ≤ callee.slots then
    let casts ← instructions capacity caller s castCode
    let (vs,movedArgs) ← collect capacity caller MirInterval14.copyable casts [.move 6,.move 7]
    let entry ← enter callee movedArgs vs
    let (status,body,trace) ← run callee capacity 2 0 entry
    match status with
    | .panicked => return (.panicked,body,trace)
    | .returned => do
      let (ret,movedRet) ← fetch capacity callee MirInterval14.copyable body (.move 0)
      let done ← init capacity caller movedRet 5 ret
      return (.returned,done,trace)
  else none

structure Ready (capacity : Nat) (caller callee : Region) (s : Stack Value)
    (lo hi : Scalar) : Prop where
  callerBound : caller.within capacity
  calleeBound : callee.within capacity
  separate : caller.separate callee
  callerSlots : 8 ≤ caller.slots
  calleeSlots : 5 ≤ callee.slots
  first : s (caller.base+1) = .initialized (.scalar lo)
  second : s (caller.base+2) = .initialized (.scalar hi)
  dest : s (caller.base+5) = .vacant
  castLo : s (caller.base+6) = .vacant
  castHi : s (caller.base+7) = .vacant
  fresh : ∀ k, k < callee.slots → s (callee.base+k) = .vacant

def castState (caller : Region) (s : Stack Value) (lo hi : Scalar) : Stack Value :=
  setCell (setCell s (caller.base+6) (.initialized (.word (scalarWord lo))))
    (caller.base+7) (.initialized (.word (scalarWord hi)))

def movedState (caller : Region) (s : Stack Value) : Stack Value :=
  setCell (setCell s (caller.base+6) .moved) (caller.base+7) .moved

def entryState (caller callee : Region) (s : Stack Value) (lo hi : Scalar) : Stack Value :=
  splice callee (movedState caller s) (argumentCells [.word (scalarWord lo),.word (scalarWord hi)])

def panicState (caller callee : Region) (s : Stack Value) (lo hi : Scalar) : Stack Value :=
  setCell (entryState caller callee s lo hi) (callee.base+3) .moved

def returnState (caller callee : Region) (s : Stack Value) (lo hi : Scalar) : Stack Value :=
  setCell (setCell (panicState caller callee s lo hi) callee.base .moved)
    (caller.base+5) (.initialized (.interval (scalarWord lo) (scalarWord hi)))

private theorem callerOutside {caller callee : Region} {k : Nat}
    (sep : caller.separate callee) (inside : k < caller.slots) :
    ¬ callee.contains (caller.base+k) :=
  NativeFrame14.separate_excludes sep (NativeFrame14.address_contains inside)

private theorem disjoint {caller callee : Region} {i j : Nat}
    (sep : caller.separate callee) (left : i < caller.slots) (right : j < callee.slots) :
    caller.base+i ≠ callee.base+j := by
  intro same
  exact callerOutside sep left (same ▸ NativeFrame14.address_contains right)

theorem cast_exact {capacity caller callee s lo hi} (h : Ready capacity caller callee s lo hi) :
    instructions capacity caller s castCode = some (castState caller s lo hi) := by
  have l1 := NativeFrame14.locate_of_within h.callerBound (show 1 < caller.slots by have := h.callerSlots; omega)
  have l2 := NativeFrame14.locate_of_within h.callerBound (show 2 < caller.slots by have := h.callerSlots; omega)
  have l6 := NativeFrame14.locate_of_within h.callerBound (show 6 < caller.slots by have := h.callerSlots; omega)
  have l7 := NativeFrame14.locate_of_within h.callerBound (show 7 < caller.slots by have := h.callerSlots; omega)
  simp [castCode,instructions,stepInstr,fetch,init,l1,l2,l6,l7,h.first,h.second,
    h.castLo,h.castHi,Cell.value,MirInterval14.copyable,castState,setCell]

theorem moves_exact {capacity caller callee s lo hi} (h : Ready capacity caller callee s lo hi) :
    collect capacity caller MirInterval14.copyable (castState caller s lo hi) [.move 6,.move 7] =
      some ([.word (scalarWord lo),.word (scalarWord hi)],movedState caller s) := by
  have l6 := NativeFrame14.locate_of_within h.callerBound (show 6 < caller.slots by have := h.callerSlots; omega)
  have l7 := NativeFrame14.locate_of_within h.callerBound (show 7 < caller.slots by have := h.callerSlots; omega)
  simp [collect,fetch,l6,l7,castState,movedState,setCell,Cell.value]
  funext j
  by_cases six : j = caller.base+6 <;> by_cases seven : j = caller.base+7 <;>
    simp [setCell,six,seven]

theorem entry_exact {capacity caller callee s lo hi} (h : Ready capacity caller callee s lo hi) :
    enter callee (movedState caller s) [.word (scalarWord lo),.word (scalarWord hi)] =
      some (entryState caller callee s lo hi) := by
  have fresh (k : Nat) (bound : k < callee.slots) :
      movedState caller s (callee.base+k) = .vacant := by
    have left6 := disjoint h.separate (show 6 < caller.slots by have := h.callerSlots; omega) bound
    have left7 := disjoint h.separate (show 7 < caller.slots by have := h.callerSlots; omega) bound
    simp [movedState,setCell,Ne.symm left6,Ne.symm left7,h.fresh k bound]
  have all : (List.range callee.slots).all
      (fun k => (movedState caller s (callee.base+k)).isVacant) = true :=
    List.all_eq_true.mpr (fun k hk => by simp [fresh k (List.mem_range.mp hk),Cell.isVacant])
  simp [enter,entryState,all,show 2 < callee.slots by have := h.calleeSlots; omega]

theorem body_exact {capacity caller callee s lo hi} (h : Ready capacity caller callee s lo hi) :
    run callee capacity 2 0 (entryState caller callee s lo hi) =
      if lo.val ≤ hi.val then
        some (.returned,setCell (panicState caller callee s lo hi) callee.base
          (.initialized (.interval (scalarWord lo) (scalarWord hi))),[0,2])
      else some (.panicked,panicState caller callee s lo hi,[0,1]) := by
  have e0 : entryState caller callee s lo hi callee.base = .vacant := by
    simpa [entryState,argumentCells] using
      (NativeFrame14.splice_inside (s := movedState caller s)
        (locals := argumentCells [.word (scalarWord lo),.word (scalarWord hi)])
        (show 0 < callee.slots by have := h.calleeSlots; omega))
  have e1 : entryState caller callee s lo hi (callee.base+1) =
      .initialized (.word (scalarWord lo)) := by
    simpa [entryState,argumentCells] using
      (NativeFrame14.splice_inside (s := movedState caller s)
        (locals := argumentCells [.word (scalarWord lo),.word (scalarWord hi)])
        (show 1 < callee.slots by have := h.calleeSlots; omega))
  have e2 : entryState caller callee s lo hi (callee.base+2) =
      .initialized (.word (scalarWord hi)) := by
    simpa [entryState,argumentCells] using
      (NativeFrame14.splice_inside (s := movedState caller s)
        (locals := argumentCells [.word (scalarWord lo),.word (scalarWord hi)])
        (show 2 < callee.slots by have := h.calleeSlots; omega))
  have e3 : entryState caller callee s lo hi (callee.base+3) = .vacant := by
    simpa [entryState,argumentCells] using
      (NativeFrame14.splice_inside (s := movedState caller s)
        (locals := argumentCells [.word (scalarWord lo),.word (scalarWord hi)])
        (show 3 < callee.slots by have := h.calleeSlots; omega))
  have l0 := NativeFrame14.locate_of_within h.calleeBound (show 0 < callee.slots by have := h.calleeSlots; omega)
  have l1 := NativeFrame14.locate_of_within h.calleeBound (show 1 < callee.slots by have := h.calleeSlots; omega)
  have l2 := NativeFrame14.locate_of_within h.calleeBound (show 2 < callee.slots by have := h.calleeSlots; omega)
  have l3 := NativeFrame14.locate_of_within h.calleeBound (show 3 < callee.slots by have := h.calleeSlots; omega)
  have sameOrder : scalarWord lo ≤ scalarWord hi ↔ lo.val ≤ hi.val := Iff.rfl
  by_cases ordered : lo.val ≤ hi.val <;>
    simp [run,MirInterval14.code,instructions,stepInstr,word,fetch,init,l0,l1,l2,l3,
      e0,e1,e2,e3,setCell,Cell.value,MirInterval14.copyable,sameOrder,ordered,panicState]
  all_goals
    funext j
    by_cases zero : j = callee.base <;> by_cases three : j = callee.base+3 <;>
      simp [setCell,zero,three]

theorem fromInterval_exact {capacity caller callee s lo hi} (h : Ready capacity caller callee s lo hi) :
    fromInterval capacity caller callee s =
      if lo.val ≤ hi.val then some (.returned,returnState caller callee s lo hi,[0,2])
      else some (.panicked,panicState caller callee s lo hi,[0,1]) := by
  have l0 := NativeFrame14.locate_of_within h.calleeBound (show 0 < callee.slots by have := h.calleeSlots; omega)
  have l5 := NativeFrame14.locate_of_within h.callerBound (show 5 < caller.slots by have := h.callerSlots; omega)
  have sep0 : caller.base+5 ≠ callee.base := by
    simpa using disjoint h.separate (show 5 < caller.slots by have := h.callerSlots; omega)
      (show 0 < callee.slots by have := h.calleeSlots; omega)
  have sep3 := disjoint h.separate (show 5 < caller.slots by have := h.callerSlots; omega)
    (show 3 < callee.slots by have := h.calleeSlots; omega)
  have outside := callerOutside h.separate (show 5 < caller.slots by have := h.callerSlots; omega)
  have vacant : panicState caller callee s lo hi (caller.base+5) = .vacant := by
    simp [panicState,setCell,sep3,entryState,NativeFrame14.splice_outside outside,movedState,h.dest]
  by_cases ordered : lo.val ≤ hi.val
  · simp [fromInterval,h.callerSlots,h.calleeSlots,h.callerBound,h.calleeBound,h.separate,cast_exact h,moves_exact h,entry_exact h,
      body_exact h,ordered,fetch,init,l0,l5,Cell.value,setCell,sep0,vacant,returnState]
    funext j
    by_cases zero : j = callee.base <;> by_cases five : j = caller.base+5 <;>
      simp [setCell,zero,five]
  · simp [fromInterval,h.callerSlots,h.calleeSlots,h.callerBound,h.calleeBound,h.separate,cast_exact h,moves_exact h,entry_exact h,
      body_exact h,ordered]

theorem preserved {capacity caller callee s lo hi} (h : Ready capacity caller callee s lo hi)
    {addr : Nat} (outside : ¬ callee.contains addr) (other : addr ≠ caller.base+5)
    (six : addr ≠ caller.base+6) (seven : addr ≠ caller.base+7) :
    panicState caller callee s lo hi addr = s addr ∧
      returnState caller callee s lo hi addr = s addr := by
  have zero : addr ≠ callee.base := by
    intro same
    subst addr
    apply outside
    simpa using NativeFrame14.address_contains (r := callee)
      (show 0 < callee.slots by have := h.calleeSlots; omega)
  have three : addr ≠ callee.base+3 := by
    intro same
    subst addr
    exact outside (NativeFrame14.address_contains (show 3 < callee.slots by have := h.calleeSlots; omega))
  simp [returnState,panicState,entryState,NativeFrame14.splice_outside outside,
    movedState,setCell,other,six,seven,zero,three]

theorem physical_slots {capacity caller callee s lo hi} (h : Ready capacity caller callee s lo hi) :
    panicState caller callee s lo hi (caller.base+5) = .vacant ∧
    panicState caller callee s lo hi (caller.base+6) = .moved ∧
    panicState caller callee s lo hi (caller.base+7) = .moved ∧
    returnState caller callee s lo hi (caller.base+5) =
      .initialized (.interval (scalarWord lo) (scalarWord hi)) ∧
    returnState caller callee s lo hi (caller.base+6) = .moved ∧
    returnState caller callee s lo hi (caller.base+7) = .moved ∧
    returnState caller callee s lo hi callee.base = .moved := by
  have h0 : 0 < callee.slots := by have := h.calleeSlots; omega
  have h3 : 3 < callee.slots := by have := h.calleeSlots; omega
  have h5 : 5 < caller.slots := by have := h.callerSlots; omega
  have h6 : 6 < caller.slots := by have := h.callerSlots; omega
  have h7 : 7 < caller.slots := by have := h.callerSlots; omega
  have sep0 (k : Nat) (inside : k < caller.slots) : caller.base+k ≠ callee.base := by
    simpa using disjoint h.separate inside h0
  simp [returnState,panicState,entryState,movedState,setCell,
    NativeFrame14.splice_outside (callerOutside h.separate h5),
    NativeFrame14.splice_outside (callerOutside h.separate h6),
    NativeFrame14.splice_outside (callerOutside h.separate h7),
    h.dest,disjoint h.separate h5 h3,disjoint h.separate h6 h3,disjoint h.separate h7 h3,
    sep0 6 h6,sep0 7 h7,Ne.symm (sep0 5 h5)]

theorem projection {capacity caller callee s lo hi} (h : Ready capacity caller callee s lo hi)
    (initial : view caller s = MirInterval14.charEntry lo hi) :
    view caller (castState caller s lo hi) = MirSourceParserCall14.intervalFrame lo hi ∧
    view caller (returnState caller callee s lo hi) = MirInterval14.callFrame lo hi := by
  have h5 : 5 < caller.slots := by have := h.callerSlots; omega
  have h6 : 6 < caller.slots := by have := h.callerSlots; omega
  have h7 : 7 < caller.slots := by have := h.callerSlots; omega
  have h0 : 0 < callee.slots := by have := h.calleeSlots; omega
  have h3 : 3 < callee.slots := by have := h.calleeSlots; omega
  have other : view caller (setCell (panicState caller callee s lo hi) callee.base .moved) =
      view caller (movedState caller s) := by
    funext j
    by_cases inside : j < caller.slots
    · have nzero : caller.base+j ≠ callee.base := by simpa using disjoint h.separate inside h0
      simp [view,inside,setCell,nzero,panicState,entryState,disjoint h.separate inside h3,
        NativeFrame14.splice_outside (callerOutside h.separate inside)]
    · simp [view,inside]
  refine ⟨?_,?_⟩
  · simp [castState,NativeFrame14.view_setCell h6,NativeFrame14.view_setCell h7,
      initial,Cell.value,MirSourceParserCall14.intervalFrame]
  · simp [returnState,NativeFrame14.view_setCell h5,other,movedState,
      NativeFrame14.view_setCell h6,NativeFrame14.view_setCell h7,initial,Cell.value,
      MirInterval14.callFrame]

theorem normal_projection {capacity caller callee s lo hi} (h : Ready capacity caller callee s lo hi)
    (initial : view caller s = MirInterval14.charEntry lo hi) (ordered : lo.val ≤ hi.val) :
    MirSourceCall14.PureCall MirInterval14.copyable MirSourceParserCall14.IntervalReturn
      (view caller (castState caller s lo hi)) [.move 6,.move 7] 5
      (view caller (returnState caller callee s lo hi)) ∧
    MirInterval14.fromCall (view caller s) = some (view caller (returnState caller callee s lo hi)) := by
  obtain ⟨cast,ret⟩ := projection h initial
  rw [cast,ret,initial]
  exact ⟨MirSourceParserCall14.interval_call lo hi ordered,
    MirSourceParserCall14.interval_executable lo hi ordered⟩

theorem panic_projection {capacity caller callee s lo hi} (h : Ready capacity caller callee s lo hi)
    (initial : view caller s = MirInterval14.charEntry lo hi) (unordered : ¬ lo.val ≤ hi.val) :
    fromInterval capacity caller callee s = some (.panicked,panicState caller callee s lo hi,[0,1]) ∧
    MirInterval14.fromCall (view caller s) = none := by
  simp [fromInterval_exact h,initial,MirInterval14.child_call_exact,unordered]

/-- Both pinned source regions and both checked control paths are bound by the
    admission image. The stack prerequisites contain only layout and entry cells. -/
theorem pinned_execution {rows} (image : MirIntervalAdmission14.Image rows)
    {capacity caller callee s lo hi} (h : Ready capacity caller callee s lo hi) :
    image.ctor.codeAt rows = image.ctor.program ∧
    image.ctor.blocks.map MirIntervalAdmission14.blockShape = MirIntervalAdmission14.rendered ∧
    image.parent.codeAt rows = image.parent.program ∧
    image.parent.blocks[1]?.map MirIntervalAdmission14.blockShape =
      some (castCode.map MirIntervalAdmission14.renderInstr,
        "_5 = Interval::new(move _6, move _7) -> [return: bb2, unwind unreachable];") ∧
    fromInterval capacity caller callee s =
      if lo.val ≤ hi.val then some (.returned,returnState caller callee s lo hi,[0,2])
      else some (.panicked,panicState caller callee s lo hi,[0,1]) := by
  exact ⟨image.code_exact.1,image.code_exact.2,image.caller_exact.1,
    image.caller_exact.2,fromInterval_exact h⟩

end RegexRel.SourceMatch.Trust.NativeIntervalCall14
