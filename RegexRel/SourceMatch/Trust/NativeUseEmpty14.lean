module

public import RegexRel.SourceMatch.Trust.NativeUseBorrow14
public import RegexRel.SourceMatch.Trust.MirCharsetAccessCall14

/-! Builder::transition projects the owner in _4 and creates _6. The
physical is_empty call contributes its actual Vec field borrow and returns
the result into _5. The local step ends at bb2 or bb4 with _4 readable again. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseEmpty14

open NativeDomainOwners14 (State releaseLocal)
open NativeLoan14 (Place Pointer borrow)
open NativeClassEntry14 (Owned)
open NativeHeapGuard14 (Valid)
open NativeSuffix14 (Fence)
open NativeMember14 (isEmpty resumed)
open NativeHistory14 (Expired Future)
open NativeMemberUse14 (Closed)
open MirFrame14 (Frame init fetch put)

inductive Value where
  | owner (p : Place)
  | shared (p : Pointer)
  | bit (b : Bool)
  deriving DecidableEq

def copyable : Value → Bool
  | .owner _ => false
  | _ => true

structure Returned where
  state : State
  frame : Frame Value
  block : Nat

def call (s : State) (f : Frame Value) : Option Returned := do
  let .owner p ← f 4 | none
  let (ptr,m) ← borrow s.owners p.address p .shared
  let f ← init f 6 (.shared ptr)
  let (.shared arg,f) ← fetch copyable f (.move 6) | none
  let (bit,after) ← isEmpty s.bytes m arg.place.address arg
  let closed ← releaseLocal ⟨s.bytes,after⟩ arg
  let f ← init f 5 (.bit bit)
  return ⟨closed,f,1⟩

def branch (out : Returned) : Option Returned := do
  guard (out.block == 1)
  let (.bit empty,f) ← fetch copyable out.frame (.move 5) | none
  return ⟨out.state,f,if empty then 4 else 2⟩

def run (s : State) (f : Frame Value) : Option Returned := (call s f).bind branch

def returned (f : Frame Value) (b : Bool) : Frame Value :=
  put (put (put f 6 none) 5 (some (.bit b))) 5 none

theorem run_path {s t : State} {f : Frame Value} {p : Place} {ptr : Pointer}
    {m m' : NativeNormalize14.Memory} {empty : Bool}
    (received : f 4 = some (.owner p)) (scratch : f 5 = none ∧ f 6 = none)
    (opened : borrow s.owners p.address p .shared = some (ptr,m))
    (actual : isEmpty s.bytes m ptr.place.address ptr = some (empty,m'))
    (released : releaseLocal ⟨s.bytes,m'⟩ ptr = some t) :
    run s f = some ⟨t,returned f empty,if empty then 4 else 2⟩ := by
  simp [run,call,received,opened,init,scratch,fetch,put,actual,released,branch,returned,guard]
  funext j
  by_cases same : j = 6 <;> simp [put,same]

theorem run_exact {s : State} {ps : List Place} {limit : Nat} {p : Place} {rows : List Interval}
    (heap : Valid s.bytes s.owners ps) (fence : Fence s.bytes s.owners ps limit)
    (tracked : p ∈ ps) (own : Owned s.owners p) (read : s.read p = some rows)
    (norm : RustIntervals.Normalized rows) {f : Frame Value}
    (received : f 4 = some (.owner p)) (scratch : f 5 = none ∧ f 6 = none) :
    ∃ ptr m after t child,
      borrow s.owners p.address p .shared = some (ptr,m) ∧
      isEmpty s.bytes m ptr.place.address ptr = some (rows.isEmpty,after.owners) ∧
      releaseLocal after ptr = some t ∧
      run s f = some ⟨t,returned f rows.isEmpty,if rows.isEmpty then 4 else 2⟩ ∧
      (returned f rows.isEmpty) 4 = some (.owner p) ∧
      (returned f rows.isEmpty) 5 = none ∧ (returned f rows.isEmpty) 6 = none ∧
      t.read p = some rows ∧ Owned t.owners p ∧
      Closed after t ps limit ptr ∧ Expired t.owners child ∧ Future s.owners t.owners := by
  obtain ⟨ptr,m,opened,place,ready,single,_,_⟩ :=
    NativeUseBorrow14.open_exact heap fence tracked own read norm
  obtain ⟨a,located,found,id,_,r,payload⟩ := ready.active.locate
  have mapped := ready.read
  change (NativeSharedState14.readShared s.bytes m ptr).map (List.map MirNormalization14.project) =
      some rows at mapped
  cases decoded : NativeSharedState14.readShared s.bytes m ptr with
  | none => simp [decoded] at mapped
  | some xs =>
    rw [decoded,Option.map_some] at mapped
    have vals : NativeSet14.read s.bytes r (NativeMember14.view ptr) = some xs := by
      simpa [NativeSharedState14.readShared,ready.active.1,NativeLoan14.read,located,payload,
        NativeMember14.view,NativeNormalize14.view] using decoded
    let after : State := ⟨s.bytes,resumed m ptr.place.address a 1⟩
    have actual := NativeMember14.isEmpty_exact located payload vals
    have bit : xs.isEmpty = rows.isEmpty := by rw [← Option.some.inj mapped, List.isEmpty_map]
    rw [bit] at actual
    have kept (q : Pointer) (shared : NativeFrameGuard14.LiveShared m q) :
        NativeFrameGuard14.LiveShared after.owners q ∧
        NativeSharedState14.readShared after.bytes after.owners q =
          NativeSharedState14.readShared s.bytes m q := by
      have later := NativeMemberHistory14.parent found 1 shared
      refine ⟨later,?_⟩
      rw [NativeSharedState14.readShared_eq later,NativeSharedState14.readShared_eq shared]
      simp only [NativeNormalize14.read,after,NativeMemberHistory14.regions found]
    obtain ⟨parent,same⟩ := kept ptr ready.active
    have finalReady : NativeMemberQuery14.Ready after ps limit ptr rows :=
      ⟨NativeMemberHistory14.heap ready.heap found 1,NativeMemberHistory14.fence ready.fence found 1,
        ready.member,parent,by rw [same]; exact ready.read,ready.normalized⟩
    have retired := NativeMemberHistory14.expired ready.heap.registry found 1 0 (by decide)
    have done : NativeMemberQuery14.Done ⟨s.bytes,m⟩ after ptr 1 :=
      ⟨rfl,rfl,NativeMemberHistory14.future found 1,
        ⟨a,found,NativeLoan14.store_here _ _ _,fun i hi => by
          have only : i = 0 := by omega
          subst i
          simpa [NativeMemberQuery14.child,id] using retired⟩,
        fun _ away => NativeLoan14.store_elsewhere _ _ _ _ away,kept⟩
    obtain ⟨t,released,closed⟩ := NativeMemberUse14.close finalReady
      (NativeMemberUse14.still_single single done)
    have previousReads := (NativeDomainOwners14.borrow_owner opened).2 p
    have unchanged : t.read p = some rows := by
      rw [closed.reads p]
      have regions := NativeMemberHistory14.regions found 1 p
      simpa [after,State.read,State.slot,regions,previousReads] using read
    refine ⟨ptr,m,after,t,_,opened,actual,released,?_,?_,by simp [returned],
      by simp [returned,put],unchanged,place ▸ closed.owned,closed,
      retired.later closed.future,(NativeHistory14.borrowed opened).trans (done.future.trans closed.future)⟩
    · exact run_path received scratch opened actual released
    · simp [returned,put,received]

theorem checked_switch {rows} (im : MirCharsetAccessCall14.Image rows)
    {s : State} {ps : List Place} {limit : Nat} {p : Place} {xs : List Interval}
    (heap : Valid s.bytes s.owners ps) (fence : Fence s.bytes s.owners ps limit)
    (tracked : p ∈ ps) (own : Owned s.owners p) (read : s.read p = some xs)
    (norm : RustIntervals.Normalized xs) {f : Frame Value}
    (received : f 4 = some (.owner p)) (scratch : f 5 = none ∧ f 6 = none) :
    PublicPin.Bound PublicPin.pin52233 rows ∧ MirCharsetAccessCall14.transitionShape PublicPin.pin52233 = true ∧
    MirCursorAdmission14.BoundTemplate rows MirCharsetAccessCall14.isEmptyTemplate ∧
    ∃ out, run s f = some out ∧ out.block = (if xs.isEmpty then 4 else 2) ∧
      out.frame 4 = some (.owner p) ∧ out.state.read p = some xs ∧ Owned out.state.owners p ∧
      Valid out.state.bytes out.state.owners ps ∧ Fence out.state.bytes out.state.owners ps limit := by
  obtain ⟨_,_,_,t,_,_,_,_,ran,localOwner,_,_,readBack,owned,post,_,_⟩ :=
    run_exact heap fence tracked own read norm received scratch
  exact ⟨im.transitionBound,im.transitionChecked,im.bound _ (by simp [MirCharsetAccessCall14.templates]),
    ⟨t,returned f xs.isEmpty,if xs.isEmpty then 4 else 2⟩,ran,rfl,localOwner,readBack,owned,
    post.heap,post.fence⟩

end RegexRel.SourceMatch.Trust.NativeUseEmpty14
