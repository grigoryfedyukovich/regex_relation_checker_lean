module

public import RegexRel.SourceMatch.Trust.NativeUseScan14

/-! Bind the inner scan to the Nfa::step outer subset iterator. Each state
index selects its transition slice from the same heap. The existing closure
service consumes the collected targets at the decoded bb9 call. The model
reads both Vec headers at the supplied state and field offsets. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseStep14

open NativeDomainOwners14 (State)
open NativeUseAdvance14 (Cursor FrameReady Return Value)
open NativeUseScan14 (RowAt scan)
open NativeUseBorrow14 (Restored)
open NativeHeapGuard14 (Valid)
open NativeSuffix14 (Fence)
open NativeLoan14 (Place)
open NativeFrame14 (Stack)
open RustNfaArena (Nfa readState)
open RustNfaClosure (Worklist)

structure NfaView where
  stateHeader : Nat
  stateStride : Nat
  transitionOffset : Nat

def stateHeader (view : NfaView) (s : State) : Option VecHeader14.Header :=
  VecHeader14.read s.bytes view.stateHeader

def readRow (view : NfaView) (s : State) (id : Nat) : Option Cursor := do
  let states ← stateHeader view s
  guard (id < states.len)
  let addr := states.data + view.stateStride*id + view.transitionOffset
  let transitions ← VecHeader14.read s.bytes addr
  return ⟨transitions.data,0,transitions.len⟩

structure GraphAt (s : State) (ps : List Place) (view : NfaView) (g : Nfa) : Prop where
  header : ∃ h, stateHeader view s = some h ∧ h.len = g.states.length
  row : ∀ i state, readState g.states i = some state →
    ∃ start, readRow view s i = some ⟨start,0,state.transitions.length⟩ ∧
      RowAt s ps start 0 state.transitions

theorem GraphAt.later {s t : State} {ps : List Place} {limit : Nat} {view : NfaView} {g : Nfa}
    (graph : GraphAt s ps view g) (post : Restored s t ps limit) :
    GraphAt t ps view g := by
  refine ⟨?_,?_⟩
  · simpa [stateHeader,post.bytes] using graph.header
  · intro i state selected
    obtain ⟨start,loaded,row⟩ := graph.row i state selected
    exact ⟨start,by simpa [readRow,stateHeader,post.bytes] using loaded,row.later post⟩

theorem GraphAt.miss {s : State} {ps : List Place} {view : NfaView} {g : Nfa} {i : Nat}
    (graph : GraphAt s ps view g) (absent : readState g.states i = none) :
    readRow view s i = none := by
  change g.states[i]? = none at absent
  obtain ⟨header,loaded,length⟩ := graph.header
  have hi : ¬ i < header.len := by
    intro within
    rw [length] at within
    have got := List.getElem?_eq_getElem within
    rw [absent] at got
    contradiction
  simp [readRow,loaded,hi,guard]

def collect (plan : AdvancePlan) (base cap slots : Nat) (view : NfaView) :
    List Nat → State → Stack Value → Worklist → Option Return
  | [], s, f, work =>
    if plan.outer.absent = 9 then some ⟨f,s,9,work⟩ else none
  | i::is, s, f, work => do
    guard (plan.outer.present == 8)
    let row ← readRow view s i
    let out ← scan plan base cap slots row.base row.remaining row.index s f work
    if out.branch = 5 then collect plan base cap slots view is out.state out.frame out.work else none

theorem collect_exact {rows} (cert : AdvanceCertificate rows)
    {s : State} {ps : List Place} {limit base cap slots : Nat}
    {g : Nfa} {view : NfaView} {f : Stack Value} {c : Scalar}
    (heap : Valid s.bytes s.owners ps) (fence : Fence s.bytes s.owners ps limit)
    (graph : GraphAt s ps view g) (ready : FrameReady base cap f c)
    (ids : List Nat) (work : Worklist) :
    ∃ t last,
      collect cert.plan base cap slots view ids s f work =
        (RustNfaStep.collectRows g slots c ids work).map (fun next => ⟨last,t,9,next⟩) ∧
      Restored s t ps limit ∧ FrameReady base cap last c := by
  induction ids generalizing s f work with
  | nil =>
    exact ⟨s,f,by simp [collect,cert.plan_eq,pinnedAdvance,RustNfaStep.collectRows],
      Restored.refl heap fence,ready⟩
  | cons i ids ih =>
    cases selected : readState g.states i with
    | none =>
      exact ⟨s,f,by simp [collect,RustNfaStep.collectRows,cert.plan_eq,pinnedAdvance,
        graph.miss selected,selected,guard],Restored.refl heap fence,ready⟩
    | some state =>
      obtain ⟨start,loaded,row⟩ := graph.row i state selected
      obtain ⟨t,last,ran,post,readyNext⟩ :=
        NativeUseScan14.scan_exact cert (slots := slots) heap fence row ready work
      have collectStep :
          collect cert.plan base cap slots view (i::ids) s f work =
            (scan cert.plan base cap slots start state.transitions.length 0 s f work).bind
              (fun out => if out.branch = 5 then collect cert.plan base cap slots view ids out.state
                out.frame out.work else none) := by
        simp [collect,cert.plan_eq,pinnedAdvance,guard,loaded]
      rw [collectStep,ran,RustNfaStep.collectRows,selected]
      cases advanced : RustNfaStep.collectRow slots c state.transitions work with
      | none =>
        exact ⟨t,last,by simp [advanced],post,readyNext⟩
      | some next =>
        obtain ⟨u,final,done,restored,readyLast⟩ :=
          ih post.heap post.fence (graph.later post) readyNext next
        exact ⟨u,final,by simpa [advanced] using done,post.trans restored,readyLast⟩

structure Returned where
  frame : Stack Value
  state : State
  states : List Nat
  block : Nat

/-- The bb9-to-bb20 handoff consumes the owned seed vector. bb20 drops
    the temporary marks; bb21 returns the closure's result. -/
def step (plan : AdvancePlan) (base cap slots : Nat) (view : NfaView)
    (g : Nfa) (ids : List Nat) (s : State) (f : Stack Value) : Option Returned := do
  let h ← stateHeader view s
  let out ← collect plan base cap slots view ids s f (RustNfaClosure.initial h.len)
  guard (out.branch == 9)
  let states ← Epsilon.close g slots out.work.pending.reverse
  return ⟨out.frame,out.state,states,21⟩

theorem step_exact {bytes manifest} (im : NativeUseScan14.Image bytes manifest)
    {s : State} {ps : List Place} {limit base cap slots : Nat}
    {g : Nfa} {view : NfaView} {f : Stack Value} {c : Scalar}
    (heap : Valid s.bytes s.owners ps) (fence : Fence s.bytes s.owners ps limit)
    (graph : GraphAt s ps view g) (ready : FrameReady base cap f c) (ids : List Nat) :
    ∃ t last,
      step im.advance.plan base cap slots view g ids s f =
        (RustNfaStep.step g slots ids c).map (fun next => ⟨last,t,next,21⟩) ∧
      Restored s t ps limit ∧ FrameReady base cap last c := by
  obtain ⟨header,loaded,count⟩ := graph.header
  obtain ⟨t,last,ran,post,frame⟩ :=
    collect_exact im.advance heap fence graph ready ids (RustNfaClosure.initial header.len)
  refine ⟨t,last,?_,post,frame⟩
  simp only [step,loaded,Bind.bind,Option.bind_some]
  rw [ran]
  unfold RustNfaStep.step RustNfaStep.targets
  rw [count]
  cases taken : RustNfaStep.collectRows g slots c ids (RustNfaClosure.initial g.states.length) with
  | none => rfl
  | some marked =>
    simp [guard,Epsilon.close_eq]
    cases RustNfaSubset.closureSubset g slots marked.pending.reverse <;> rfl

end RegexRel.SourceMatch.Trust.NativeUseStep14
