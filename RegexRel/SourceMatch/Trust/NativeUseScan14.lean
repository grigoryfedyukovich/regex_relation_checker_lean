module

public import RegexRel.SourceMatch.Trust.NativeUseAdvance14
public import RegexRel.SourceMatch.Fix04.Emission

/-! Run the captured inner iterator across all transitions of the selected
NFA state. In particular, a miss on one label leaves later labels available
on the same heap, and a repeated target does not cause a duplicate push. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseScan14

open NativeUseAdvance14 (At Cursor FrameReady Return Value consumed enter expected stride visit)
open NativeUseBorrow14 (Restored)
open NativeDomainOwners14 (State)
open NativeLoan14 (Place)
open NativeFrame14 (Stack Cell setCell)
open NativeHeapGuard14 (Valid)
open NativeSuffix14 (Fence)
open RustNfaArena (Transition)
open RustNfaClosure (Worklist)

structure Image (bytes : ByteArray) (manifest : String) where
  raw : Fix04.Emission.Certificate .library bytes manifest
  advance : AdvanceCertificate (raw.image.splitOn "\n")
  member : MirLookupAdmission14.Image (raw.image.splitOn "\n")

def load (bytes : ByteArray) (manifest : String) : Option (Image bytes manifest) := do
  let raw ← Fix04.Emission.load .library bytes manifest
  let rows := raw.image.splitOn "\n"
  let advance ← certifyAdvance rows
  let member ← MirLookupAdmission14.load rows
  return ⟨raw,advance,member⟩

theorem wrong_bytes {bytes : ByteArray} (manifest : String)
    (changed : bytes.size ≠ (Fix04.Emission.identity .library).1 ∨
      PublicPin.Digest.sha256 bytes ≠ (Fix04.Emission.identity .library).2) :
    load bytes manifest = none := by
  simp [load,Fix04.Emission.reject_changed changed]

theorem capture (im : Image bytes manifest) :
    PublicPin.Bound PublicPin.pin51507 (im.raw.image.splitOn "\n") ∧
    MirCursorAdmission14.BoundTemplate (im.raw.image.splitOn "\n") MirLookupAdmission14.lookup ∧
    MirCursorAdmission14.BoundTemplate (im.raw.image.splitOn "\n") MirLookupAdmission14.callback :=
  ⟨im.advance.body, im.member.bound _ (by simp [MirLookupAdmission14.templates]),
    im.member.bound _ (by simp [MirLookupAdmission14.templates])⟩

inductive RowAt (s : State) (places : List Place) (graphBase : Nat) : Nat → List Transition → Prop
  | nil (i : Nat) : RowAt s places graphBase i []
  | cons {i : Nat} {edge : Transition} {edges : List Transition} {p : Place} :
      At s places (graphBase + stride*i) p edge →
      RowAt s places graphBase (i+1) edges → RowAt s places graphBase i (edge::edges)

theorem RowAt.later {s t : State} {places graphBase index edges limit}
    (row : RowAt s places graphBase index edges) (post : Restored s t places limit) :
    RowAt t places graphBase index edges := by
  induction row with
  | nil i => exact .nil i
  | cons edge rest ih => exact .cons (edge.later post) ih

def reenter (base : Nat) (frame : Stack Value) : Stack Value :=
  NativeUseAdvance14.put base frame 23 .vacant

theorem reusable {f : Stack Value} {c : Scalar} {base cap addr : Nat}
    (ready : FrameReady base cap f c) :
    FrameReady base cap (reenter base (consumed base (enter base f (some addr)) addr)) c := by
  refine ⟨ready.room,?_,?_,?_,?_⟩
  · simpa [reenter,consumed,enter,NativeUseAdvance14.put,setCell] using ready.charArg
  · simp [reenter,NativeUseAdvance14.put,setCell,Cell.value]
  · simp [reenter,consumed,NativeUseAdvance14.put,setCell,Cell.value]
  · simp [reenter,consumed,NativeUseAdvance14.put,setCell,Cell.value]

def scan (plan : AdvancePlan) (base cap slots graphBase : Nat) :
    (n i : Nat) → State → Stack Value → Worklist → Option Return
  | 0, i, s, f, work =>
    let (item,_) := Cursor.next ⟨graphBase,i,0⟩
    if plan.inner.absent = 5 then some ⟨enter base f item,s,5,work⟩ else none
  | n+1, i, s, f, work => do
    let (item,it) := Cursor.next ⟨graphBase,i,n+1⟩
    guard (plan.inner.present == 14)
    let advanced ← visit plan base cap slots s (enter base f item) work
    scan plan base cap slots graphBase n it.index advanced.state (reenter base advanced.frame) advanced.work

theorem collect_cons (slots : Nat) (c : Scalar) (edge : Transition)
    (edges : List Transition) (work : Worklist) :
    RustNfaStep.collectRow slots c (edge::edges) work =
      (expected slots c edge work).bind (RustNfaStep.collectRow slots c edges) := by
  cases hit : RustNfaStep.labelMatches c edge <;> simp [RustNfaStep.collectRow,expected,hit]

theorem scan_exact {rows} (cert : AdvanceCertificate rows)
    {s : State} {ps : List Place} {limit base cap slots graphBase i : Nat}
    {edges : List Transition} {f : Stack Value} {c : Scalar}
    (heap : Valid s.bytes s.owners ps) (fence : Fence s.bytes s.owners ps limit)
    (row : RowAt s ps graphBase i edges) (ready : FrameReady base cap f c) (work : Worklist) :
    ∃ t last,
      scan cert.plan base cap slots graphBase edges.length i s f work =
        (RustNfaStep.collectRow slots c edges work).map (fun next => ⟨last,t,5,next⟩) ∧
      Restored s t ps limit ∧ FrameReady base cap last c := by
  induction edges generalizing i s f work with
  | nil =>
    refine ⟨s,enter base f none,?_,Restored.refl heap fence,ready.enter none⟩
    simp [scan,cert.plan_eq,Cursor.next,pinnedAdvance,RustNfaStep.collectRow]
  | cons edge edges ih =>
    cases row with
    | cons edgeAt rest =>
      let addr := graphBase + stride*i
      let entered := enter base f (some addr)
      have yielded : entered (base+20) = .initialized (.yielded (some addr)) := by
        simp [entered,enter,NativeUseAdvance14.put,setCell]
      obtain ⟨_,_,_,t,_,_,_,post,ran⟩ :=
        NativeUseAdvance14.visit_exact cert (slots := slots) heap fence edgeAt (ready.enter (some addr)) work yielded
      have nextFrame := reusable (addr := addr) ready
      have scanStep :
          scan cert.plan base cap slots graphBase (edges.length+1) i s f work =
            (visit cert.plan base cap slots s entered work).bind
              (fun advanced => scan cert.plan base cap slots graphBase edges.length (i+1)
                advanced.state (reenter base advanced.frame) advanced.work) := by
        simp [scan,cert.plan_eq,Cursor.next,pinnedAdvance,entered,addr,guard]
      rw [List.length_cons,scanStep,ran,collect_cons]
      cases next : expected slots c edge work with
      | none =>
        exact ⟨t,reenter base (consumed base entered addr),by simp,post.restored,nextFrame⟩
      | some w =>
        obtain ⟨out,last,final,restored,ready⟩ := ih post.restored.heap post.restored.fence
          (rest.later post.restored) nextFrame w
        exact ⟨out,last,by simpa [next] using final,post.restored.trans restored,ready⟩

theorem checked_scan {bytes manifest} (im : Image bytes manifest)
    {s : State} {ps : List Place} {limit base cap slots graphBase i : Nat}
    {edges : List Transition} {f : Stack Value} {c : Scalar}
    (heap : Valid s.bytes s.owners ps) (fence : Fence s.bytes s.owners ps limit)
    (row : RowAt s ps graphBase i edges) (ready : FrameReady base cap f c) (work : Worklist) :
    ((scan im.advance.plan base cap slots graphBase edges.length i s f work).map Return.work =
      RustNfaStep.collectRow slots c edges work) ∧
    (∀ out, scan im.advance.plan base cap slots graphBase edges.length i s f work = some out →
      out.branch = 5 ∧ Restored s out.state ps limit ∧ FrameReady base cap out.frame c) := by
  obtain ⟨t,last,ran,post,frame⟩ := scan_exact im.advance heap fence row ready work
  constructor
  · rw [ran]; cases RustNfaStep.collectRow slots c edges work <;> rfl
  · intro out result
    rw [ran] at result
    obtain ⟨next,_,rfl⟩ := Option.map_eq_some_iff.mp result
    exact ⟨rfl,post,frame⟩

end RegexRel.SourceMatch.Trust.NativeUseScan14
