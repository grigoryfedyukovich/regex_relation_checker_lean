module

public import RegexRel.SourceMatch.Trust.NativeUseBorrow14
public import RegexRel.SourceMatch.Trust.Advance

/-! The CharSet call in the inner iterator of Nfa::step. The transition
reference identifies the inline vector header and the following target
word in this byte layout. The checked MIR fixes the projections and call
edges. The byte layout and the already-established graph storage are the
entry conditions for this caller proof. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseAdvance14

open NativeDomainOwners14 (State releaseLocal)
open NativeLoan14 (Place Pointer borrow)
open NativeUseBorrow14 (Scoped Restored)
open NativeClassEntry14 (Owned)
open NativeHeapGuard14 (Valid)
open NativeSuffix14 (Fence)
open NativeFrame14 (Stack Cell Region setCell)
open NativeMemberQuery14 (query count)
open RustNfaArena (Transition)
open RustNfaClosure (Worklist)

def stride : Nat := 32

def target (s : State) (addr : Nat) : Option Nat :=
  (MirIntervalBytes14.readBytes s.bytes (addr + 24) 8).bind VecHeader14.decodeWord

def label (s : State) (addr : Nat) : Option Place :=
  (s.owners.atAddress addr).map (NativeLoan14.place addr)

structure At (s : State) (ps : List Place) (addr : Nat) (p : Place) (edge : Transition) : Prop where
  address : p.address = addr
  tracked : p ∈ ps
  owner : Owned s.owners p
  bytes : s.read p = some edge.label.val
  normalized : RustIntervals.Normalized edge.label.val
  targetWord : target s addr = some edge.target

theorem At.label (edgeAt : At s ps addr p edge) : label s addr = some p := by
  obtain ⟨a,located,_⟩ := edgeAt.owner
  obtain ⟨found,place⟩ := NativeLoan14.locate_sound located
  rw [← edgeAt.address]
  simp [NativeUseAdvance14.label,found,place]

theorem At.later (edgeAt : At s ps addr p edge) (restored : Restored s t ps limit) :
    At t ps addr p edge :=
  ⟨edgeAt.address,edgeAt.tracked,restored.unborrowed _ edgeAt.owner,
    (restored.reads _).trans edgeAt.bytes, edgeAt.normalized, by simpa [target,restored.bytes] using edgeAt.targetWord⟩

inductive Value where
  | scalar (scalar : Scalar)
  | yielded (value : Option Nat)
  | transition (address : Nat)
  | shared (pointer : Pointer)
  | bit (value : Bool)
  deriving DecidableEq

def region (base : Nat) : Region := ⟨base,37⟩

def copyable : Value → Bool
  | .shared _ => false
  | _ => true

def init (base cap : Nat) (frame : Stack Value) (k : Nat) (v : Value) : Option (Stack Value) :=
  NativeFrame14.init cap (region base) frame k v

def fetch (base cap : Nat) (frame : Stack Value) (op : MirFrame14.Operand) :
    Option (Value × Stack Value) :=
  NativeFrame14.fetch cap (region base) copyable frame op

def put (base : Nat) (frame : Stack Value) (k : Nat) (cell : Cell Value) : Stack Value :=
  setCell frame (base+k) cell

/-- bb12–13 yields a reference to the next transition record. Each reference
    is computed from the slice base and current index. -/
structure Cursor where
  base : Nat
  index : Nat
  remaining : Nat
  deriving DecidableEq, Repr

def Cursor.next (it : Cursor) : Option Nat × Cursor :=
  if it.remaining = 0 then (none,it)
  else (some (it.base + stride*it.index),⟨it.base,it.index+1,it.remaining-1⟩)

def enter (base : Nat) (frame : Stack Value) (yielded : Option Nat) : Stack Value :=
  put base frame 20 (.initialized (.yielded yielded))

structure FrameReady (base cap : Nat) (frame : Stack Value) (scalar : Scalar) : Prop where
  room : base + 37 ≤ cap
  charArg : frame (base+3) = .initialized (.scalar scalar)
  transitionSlot : (frame (base+23)).value = none
  loanSlot : (frame (base+25)).value = none
  boolSlot : (frame (base+24)).value = none

structure CallReturn where
  frame : Stack Value
  state : State
  block : Nat

/-- Execute the field projection, move _25 and copy _3 into the physical
    service. The loan ends before the caller branches on _24. -/
def call (base cap : Nat) (s : State) (frame : Stack Value) : Option CallReturn := do
  let (.yielded (some addr),frame) ← fetch base cap frame (.copy 20) | none
  let frame ← init base cap frame 23 (.transition addr)
  let (.transition addr,frame) ← fetch base cap frame (.copy 23) | none
  let p ← label s addr
  let (ptr,m) ← borrow s.owners p.address p .shared
  let frame ← init base cap frame 25 (.shared ptr)
  let (.shared arg,frame) ← fetch base cap frame (.move 25) | none
  let (.scalar c,frame) ← fetch base cap frame (.copy 3) | none
  let (bit,checked) ← query ⟨s.bytes,m⟩ arg c
  let released ← releaseLocal checked arg
  let frame ← init base cap frame 24 (.bit bit)
  return ⟨frame,released,15⟩

def installed (base : Nat) (frame : Stack Value) (addr : Nat) (hit : Bool) : Stack Value :=
  put base (put base (put base frame 23 (.initialized (.transition addr))) 25 .moved)
    24 (.initialized (.bit hit))

theorem FrameReady.enter (ready : FrameReady base cap f c) (item : Option Nat) :
    FrameReady base cap (enter base f item) c := by
  exact ⟨ready.room, by simpa [NativeUseAdvance14.enter,put,setCell] using ready.charArg,
    by simpa [NativeUseAdvance14.enter,put,setCell] using ready.transitionSlot,
    by simpa [NativeUseAdvance14.enter,put,setCell] using ready.loanSlot,
    by simpa [NativeUseAdvance14.enter,put,setCell] using ready.boolSlot⟩

theorem locate_small {base cap k : Nat} (room : base + 37 ≤ cap) (inside : k < 37) :
    (region base).locate cap k = some (base+k) :=
  NativeFrame14.locate_of_within room inside

theorem init_exact {base cap f k v} (room : base + 37 ≤ cap) (inside : k < 37)
    (openSlot : (f (base+k)).value = none) :
    init base cap f k v = some (put base f k (.initialized v)) := by
  simp [init,NativeFrame14.init,locate_small room inside,openSlot,put]

theorem fetch_copy {base cap f k v} (room : base + 37 ≤ cap) (inside : k < 37)
    (value : f (base+k) = .initialized v) (allowed : copyable v = true) :
    fetch base cap f (.copy k) = some (v,f) := by
  simp [fetch,NativeFrame14.fetch,locate_small room inside,value,Cell.value,allowed]

theorem fetch_move {base cap f k v} (room : base + 37 ≤ cap) (inside : k < 37)
    (value : f (base+k) = .initialized v) :
    fetch base cap f (.move k) = some (v,put base f k .moved) := by
  simp [fetch,NativeFrame14.fetch,locate_small room inside,value,Cell.value,put]

theorem overwrite (base : Nat) (f : Stack Value) (k : Nat) (before after : Cell Value) :
    put base (put base f k before) k after = put base f k after := by
  funext j
  by_cases h : j = base+k <;> simp [put,setCell,h]

theorem call_path {s checked t : State} {base cap addr : Nat}
    {p : Place} {f : Stack Value} {c : Scalar} {ptr : Pointer} {m : NativeNormalize14.Memory}
    {hit : Bool}
    (ready : FrameReady base cap f c)
    (yielded : f (base+20) = .initialized (.yielded (some addr)))
    (selected : label s addr = some p)
    (borrowed : borrow s.owners p.address p .shared = some (ptr,m))
    (queried : query ⟨s.bytes,m⟩ ptr c = some (hit,checked))
    (released : releaseLocal checked ptr = some t) :
    call base cap s f = some ⟨installed base f addr hit,t,15⟩ := by
  let projected := put base f 23 (.initialized (.transition addr))
  let withLoan := put base projected 25 (.initialized (.shared ptr))
  let moved := put base projected 25 .moved
  have destination : (projected (base+25)).value = none := by
    simpa [projected,put,setCell] using ready.loanSlot
  have outgoing : (moved (base+24)).value = none := by
    simpa [moved,projected,put,setCell] using ready.boolSlot
  have scalar : moved (base+3) = .initialized (.scalar c) := by
    simpa [moved,projected,put,setCell] using ready.charArg
  have readLoan : withLoan (base+25) = .initialized (.shared ptr) := by simp [withLoan,put,setCell]
  have entered := fetch_copy ready.room (k := 20) (by decide) yielded rfl
  have setTransition := init_exact (v := .transition addr) ready.room (k := 23) (by decide) ready.transitionSlot
  have readTransition : projected (base+23) = .initialized (.transition addr) := by
    simp [projected,put,setCell]
  have copyTransition := fetch_copy ready.room (k := 23) (by decide) readTransition rfl
  have setBorrow := init_exact (v := .shared ptr) ready.room (k := 25) (by decide) destination
  have moveBorrow := fetch_move ready.room (k := 25) (by decide) readLoan
  have moveFrame : put base withLoan 25 .moved = moved := by simp [withLoan,moved,overwrite]
  rw [moveFrame] at moveBorrow
  have copyChar := fetch_copy ready.room (k := 3) (by decide) scalar rfl
  have setResult := init_exact (v := .bit hit)
    ready.room (k := 24) (by decide) outgoing
  simp (config := { zetaDelta := true }) [call,entered,setTransition,copyTransition,selected,borrowed,
    setBorrow,moveBorrow,copyChar,queried,released,setResult,installed]

theorem call_exact {s : State} {ps : List Place} {limit base cap addr : Nat}
    {p : Place} {edge : Transition} {f : Stack Value} {c : Scalar}
    (heap : Valid s.bytes s.owners ps) (fence : Fence s.bytes s.owners ps limit)
    (edgeAt : At s ps addr p edge) (ready : FrameReady base cap f c)
    (yielded : f (base+20) = .initialized (.yielded (some addr))) :
    ∃ ptr m checked t,
      borrow s.owners p.address p .shared = some (ptr,m) ∧
      query ⟨s.bytes,m⟩ ptr c = some (RustNfaStep.labelMatches c edge, checked) ∧
      releaseLocal checked ptr = some t ∧
      call base cap s f = some ⟨installed base f addr (RustNfaStep.labelMatches c edge),t,15⟩ ∧
      Scoped s t ps limit p ptr (count edge.label.val c) := by
  obtain ⟨ptr,m,checked,t,borrowed,queried,released,post⟩ :=
    NativeUseBorrow14.query_exact heap fence edgeAt.tracked edgeAt.owner edgeAt.bytes
      edgeAt.normalized c
  exact ⟨ptr,m,checked,t,borrowed,queried,released,
    call_path ready yielded edgeAt.label borrowed queried released,post⟩

structure Return where
  frame : Stack Value
  state : State
  branch : Nat
  work : Worklist

/-- The bb15 switch moves _24. Only its hit successor reads the same
    transition's target. The bb17 switch controls the mark and push. -/
def resume (plan : AdvancePlan) (base cap slots : Nat) (out : CallReturn) (work : Worklist) :
    Option Return := do
  guard (out.block == 15)
  let (.bit hit,frame) ← fetch base cap out.frame (.move 24) | none
  let branch := plan.label.select hit
  if branch = 12 then return ⟨frame,out.state,branch,work⟩
  else
    guard (branch == 16)
    let (.transition addr,frame) ← fetch base cap frame (.copy 23) | none
    let id ← target out.state addr
    let seen ← work.marks[id]?
    if plan.seen.select seen = 12 then return ⟨frame,out.state,branch,work⟩
    else
      guard (plan.seen.select seen == 18)
      guard (work.pending.length < slots)
      return ⟨frame,out.state,branch,⟨work.marks.set id true,id :: work.pending⟩⟩

def visit (plan : AdvancePlan) (base cap slots : Nat) (s : State) (f : Stack Value) (work : Worklist) :
    Option Return :=
  (call base cap s f).bind (fun out => resume plan base cap slots out work)

def expected (slots : Nat) (c : Scalar) (edge : Transition) (work : Worklist) : Option Worklist :=
  if RustNfaStep.labelMatches c edge then RustNfaClosure.mark slots edge.target work else some work

def consumed (base : Nat) (f : Stack Value) (addr : Nat) : Stack Value :=
  put base (put base (put base f 23 (.initialized (.transition addr))) 25 .moved) 24 .moved

theorem resume_exact {base cap slots f t addr id hit work}
    (room : base + 37 ≤ cap) (loaded : target t addr = some id) :
    resume pinnedAdvance base cap slots ⟨installed base f addr hit,t,15⟩ work =
      (if hit then RustNfaClosure.mark slots id work else some work).map
        (fun next => ⟨consumed base f addr,t,if hit then 16 else 12,next⟩) := by
  have readBool : installed base f addr hit (base+24) = .initialized (.bit hit) := by
    simp [installed,put,setCell]
  have moveBool := fetch_move room (k := 24) (by decide) readBool
  have result : put base (installed base f addr hit) 24 .moved = consumed base f addr := by
    simp [installed,consumed,overwrite]
  rw [result] at moveBool
  have readRef : consumed base f addr (base+23) = .initialized (.transition addr) := by
    simp [consumed,put,setCell]
  have copyRef := fetch_copy room (k := 23) (by decide) readRef rfl
  cases hit
  · simp [resume,moveBool,pinnedAdvance,BoolEdges.select]
  · cases checked : work.marks[id]? with
    | none =>
      simp [resume,moveBool,copyRef,pinnedAdvance,BoolEdges.select,loaded,
        RustNfaClosure.mark,checked]
    | some seen =>
      cases seen <;> by_cases enough : work.pending.length < slots <;>
        simp [resume,moveBool,copyRef,pinnedAdvance,BoolEdges.select,loaded,
          RustNfaClosure.mark,checked,enough,guard]

theorem visit_exact {rows : List String} (cert : AdvanceCertificate rows)
    {s : State} {ps : List Place} {limit base cap slots addr : Nat}
    {p : Place} {edge : Transition} {f : Stack Value} {c : Scalar}
    (heap : Valid s.bytes s.owners ps) (fence : Fence s.bytes s.owners ps limit)
    (edgeAt : At s ps addr p edge) (ready : FrameReady base cap f c) (work : Worklist)
    (yielded : f (base+20) = .initialized (.yielded (some addr))) :
    ∃ ptr m checked t,
      borrow s.owners p.address p .shared = some (ptr,m) ∧
      query ⟨s.bytes,m⟩ ptr c = some (RustNfaStep.labelMatches c edge,checked) ∧
      releaseLocal checked ptr = some t ∧ Scoped s t ps limit p ptr (count edge.label.val c) ∧
      visit cert.plan base cap slots s f work = (expected slots c edge work).map
        (fun next => ⟨consumed base f addr,t,if RustNfaStep.labelMatches c edge then 16 else 12,next⟩) := by
  obtain ⟨ptr,m,checked,t,borrowed,queried,released,ran,post⟩ :=
    call_exact heap fence edgeAt ready yielded
  have targetWord := (edgeAt.later post.restored).targetWord
  exact ⟨ptr,m,checked,t,borrowed,queried,released,post,
    by simp [visit,ran,cert.plan_eq,resume_exact ready.room targetWord,expected]⟩

end RegexRel.SourceMatch.Trust.NativeUseAdvance14
