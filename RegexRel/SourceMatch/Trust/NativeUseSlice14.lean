module

public import RegexRel.SourceMatch.Trust.NativeUseBorrow14
public import RegexRel.SourceMatch.Trust.MirCharsetAccessCall14

/-! alphabet_boundaries borrows the slice from the actual _12 receiver.
The returned region's data pointer and initialized length drive the bb12
iterator. It reads each pair of endpoints and checks the u32 increment.
The caller keeps the slice loan live for all iterations and releases it
when the inner iterator finishes. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSlice14

open NativeDomainOwners14 (State)
open NativeLoan14 (Pointer Place)
open NativeMember14 (Slice closeSlice intervals loadField resumed)
open NativeMemberQuery14 (Ready Done child)
open MirNormalization14 (WordInterval project)
open MirIntervalBytes14 (Heap readInterval)
open MirFrame14 (Frame fetch init put)

structure Span where
  slice : Slice
  data : Nat
  length : Nat

/-- CharSet::intervals returns an accessor slice. This descriptor is made
    from the actual registered region and initialized Vec length. -/
def getSpan (s : State) (p : Pointer) : Option (Span × State) := do
  let (slice,locked) ← intervals s.bytes s.owners p.place.address p
  let (r,xs) ← loadField s.bytes locked p.place.address slice
  return (⟨slice,r.data,xs.length⟩,⟨s.bytes,locked⟩)

def getItem (s : State) (span : Span) (i : Nat) : Option WordInterval := do
  let region ← NativeLoan14.read s.owners span.slice.child.place.address span.slice.child
  if span.data = region.data ∧ i < span.length then
    readInterval s.bytes (span.data+8*i)
  else none

def endpoints (s : State) (span : Span) : (n i : Nat) → Option (List Nat)
  | 0, _ => some []
  | n+1, i => do
    let x ← getItem s span i
    let last := x.hi.val+1
    if last < 2^32 then
      let more ← endpoints s span n (i+1)
      return x.lo.val :: last :: more
    else none

def words (xs : List WordInterval) : List Nat :=
  xs.flatMap fun x => [x.lo.val,x.hi.val+1]

theorem endpoints_exact {s : State} {span : Span} {xs : List WordInterval} {i : Nat}
    (read : ∀ j x, xs[j]? = some x → getItem s span (i+j) = some x)
    (safe : ∀ x ∈ xs, x.hi.val + 1 < 2^32) :
    endpoints s span xs.length i = some (words xs) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    have head : getItem s span i = some x := by simpa only [Nat.add_zero] using read 0 x rfl
    have tail : ∀ j y, xs[j]? = some y → getItem s span (i+1+j) = some y := by
      intro j y found
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using read (j+1) y found
    have rest := ih tail (fun y member => safe y (by simp [member]))
    have high := safe x (by simp)
    simp [endpoints,words,head,rest]
    omega

inductive Value where
  | receiver (p : Pointer)
  | result (span : Span)

def copyable : Value → Bool
  | .receiver p => decide (p.loan.kind = .shared)
  | .result _ => false

structure Returned where
  frame : Frame Value
  span : Span
  locked : State
  state : State
  endpoints : List Nat
  block : Nat

def run (s : State) (f : Frame Value) : Option Returned := do
  let (.receiver ptr,f) ← fetch copyable f (.copy 12) | none
  let (span,locked) ← getSpan s ptr
  let f ← init f 11 (.result span)
  let (.result slice,f) ← fetch copyable f (.move 11) | none
  let rows ← endpoints locked slice slice.length 0
  let m ← closeSlice locked.owners ptr.place.address slice.slice
  return ⟨f,slice,locked,⟨s.bytes,m⟩,rows,4⟩

theorem run_path {s locked : State} {p : Pointer} {f : Frame Value}
    {span : Span} {values : List Nat} {m : NativeMember14.Memory}
    (receiver : f 12 = some (.receiver p)) (vacant : f 11 = none)
    (shared : p.loan.kind = .shared)
    (exposed : getSpan s p = some (span,locked))
    (collected : endpoints locked span span.length 0 = some values)
    (close : closeSlice locked.owners p.place.address span.slice = some m) :
    run s f = some ⟨put (put f 11 (some (.result span))) 11 none,span,locked,
      ⟨s.bytes,m⟩,values,4⟩ := by
  simp [run,fetch,copyable,receiver,shared,exposed,init,vacant,collected,close]

theorem run_exact {s : State} {ps : List Place} {limit : Nat} {p : Pointer} {rows : List Interval}
    (ready : Ready s ps limit p rows) {f : Frame Value}
    (receiver : f 12 = some (.receiver p)) (vacant : f 11 = none)
    (bound : ∀ x ∈ rows, x.hi + 1 < 2^32) :
    ∃ out xs,
      run s f = some out ∧ out.block = 4 ∧ out.frame 11 = none ∧
      out.frame 12 = some (.receiver p) ∧ out.endpoints = words xs ∧
      xs.map project = rows ∧ out.span.length = xs.length ∧
      (∀ i x, xs[i]? = some x → getItem out.locked out.span i = some x) ∧
      NativeLoan14.read out.locked.owners p.place.address p = none ∧
      Ready out.state ps limit p rows ∧ Done s out.state p 1 := by
  obtain ⟨a,located,found,identity,_,r,payload⟩ := ready.active.locate
  have projected := ready.read
  cases read : NativeSharedState14.readShared s.bytes s.owners p with
  | none => rw [read] at projected; contradiction
  | some xs =>
    rw [read,Option.map_some] at projected
    have decoded : NativeSet14.read s.bytes r (NativeMember14.view p) = some xs := by
      simpa [NativeSharedState14.readShared,ready.active.1,NativeLoan14.read,located,payload,
        NativeMember14.view,NativeNormalize14.view] using read
    let b := NativeLoan14.issue p.place.address a .shared
    let slice : Slice := ⟨b⟩
    let span : Span := ⟨slice,r.data,xs.length⟩
    let locked := NativeLoan14.store s.owners p.place.address (some (NativeLoan14.push a .shared))
    let t : State := ⟨s.bytes,resumed s.owners p.place.address a 1⟩
    have childPlace : b.place = p.place := identity
    have liveChild : NativeLoan14.read locked b.place.address b = some r := by
      simp [locked,b,NativeLoan14.read,NativeLoan14.locateLoan,NativeLoan14.locate,
        NativeLoan14.issue,NativeLoan14.push,payload,NativeLoan14.place]
    obtain ⟨got,_,released⟩ := NativeMember14.intervals_exact located payload decoded
    have exposed : getSpan s p = some (span,⟨s.bytes,locked⟩) := by
      have loaded : loadField s.bytes locked p.place.address slice = some (r,xs) := by
        have h : NativeLoan14.read locked p.place.address slice.child = some r := liveChild
        have kind : slice.child.loan.kind = .shared := rfl
        have view : NativeMember14.view slice.child = NativeMember14.view p := by
          change NativeMember14.view b = NativeMember14.view p
          simp [NativeMember14.view,childPlace]
        simp [loadField,kind,h,view,decoded]
      simp [getSpan,got,loaded,span,slice,locked,b]
    have items (i : Nat) (x : WordInterval) (hit : xs[i]? = some x) :
        getItem ⟨s.bytes,locked⟩ span i = some x := by
      have hi : i < xs.length := by
        by_contra beyond
        have absent := List.getElem?_eq_none (Nat.not_lt.mp beyond)
        rw [hit] at absent
        contradiction
      simp [getItem,span,slice,liveChild,hi,NativeSet14.item decoded hit]
    have collected := endpoints_exact (i := 0) (fun i x hit => by simpa using items i x hit)
      (fun x within => bound (project x) (by rw [← Option.some.inj projected]; exact List.mem_map_of_mem within))
    have kept (q : Pointer) (shared : NativeFrameGuard14.LiveShared s.owners q) :
        NativeFrameGuard14.LiveShared t.owners q ∧
        NativeSharedState14.readShared t.bytes t.owners q =
          NativeSharedState14.readShared s.bytes s.owners q := by
      have later := NativeMemberHistory14.parent found 1 shared
      refine ⟨later,?_⟩
      rw [NativeSharedState14.readShared_eq later,NativeSharedState14.readShared_eq shared]
      simp only [NativeNormalize14.read,t,NativeMemberHistory14.regions found]
    obtain ⟨parent,afterRead⟩ := kept p ready.active
    have valid := ready.heap.registry.2 _ _ found
    have inactive : NativeLoan14.read locked p.place.address p = none :=
      (NativeMember14.lifecycle s.bytes located payload valid).1
    have retired := NativeMemberHistory14.expired ready.heap.registry found 1 0 (by decide)
    have exactDone : Done s t p 1 :=
      ⟨rfl,rfl,NativeMemberHistory14.future found 1,
        ⟨a,found,NativeLoan14.store_here _ _ _,fun j h => by
          have zero : j = 0 := by omega
          subst j
          simpa [child,identity] using retired⟩,
        fun _ away => NativeLoan14.store_elsewhere _ _ _ _ away,kept⟩
    have exactReady : Ready t ps limit p rows :=
      ⟨NativeMemberHistory14.heap ready.heap found 1,NativeMemberHistory14.fence ready.fence found 1,
        ready.member,parent,by rw [afterRead]; exact ready.read,ready.normalized⟩
    refine ⟨⟨put (put f 11 (some (.result span))) 11 none,span,⟨s.bytes,locked⟩,t,words xs,4⟩,
      xs,?_,rfl,by simp,by simp [put,receiver],rfl,Option.some.inj projected,rfl,
      items,inactive,exactReady,exactDone⟩
    have close : closeSlice locked p.place.address slice = some t.owners := released
    exact run_path receiver vacant ready.active.1 exposed collected close

theorem checked_call {rows} (im : MirCharsetAccessCall14.Image rows)
    {s : State} {ps : List Place} {limit : Nat} {p : Pointer} {xs : List Interval}
    (ready : Ready s ps limit p xs) {f : Frame Value}
    (receiver : f 12 = some (.receiver p)) (vacant : f 11 = none)
    (bound : ∀ x ∈ xs, x.hi + 1 < 2^32) :
    PublicPin.Bound im.boundaries rows ∧ MirCharsetAccessCall14.boundariesShape im.boundaries = true ∧
    MirCursorAdmission14.BoundTemplate rows MirCharsetAccessCall14.intervalsTemplate ∧
    ∃ out words, run s f = some out ∧ out.block = 4 ∧ out.endpoints = NativeUseSlice14.words words ∧
      words.map project = xs ∧ Ready out.state ps limit p xs ∧ Done s out.state p 1 := by
  obtain ⟨out,words,ran,next,_,_,result,projection,_,_,_,readyAfter,done⟩ :=
    run_exact ready receiver vacant bound
  exact ⟨im.boundariesBound,im.boundariesChecked,im.bound _ (by simp [MirCharsetAccessCall14.templates]),
    out,words,ran,next,result,projection,readyAfter,done⟩

end RegexRel.SourceMatch.Trust.NativeUseSlice14
