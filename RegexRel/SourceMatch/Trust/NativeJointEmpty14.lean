module

public import RegexRel.SourceMatch.Trust.NativeJointScoped14

/-! Use the real Vec-field access before the branch. Both exits
recover a live label for later membership testing on this heap. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointEmpty14

open NativeDomainOwners14 (State releaseLocal)
open NativeLoan14 (Place Pointer borrow)
open NativeClassEntry14 (Owned)
open NativeMember14 (isEmpty resumed)
open NativeUseEmpty14 (run Value returned)
open NativeMemberQuery14 (Ready Done)
open NativeJointScoped14 (Back closing)
open NativeParserStore14 (Arena)
open MirFrame14 (Frame)

theorem checked {s : State} {ps limit ptr rows} (ready : Ready s ps limit ptr rows) :
    ∃ after : State, isEmpty s.bytes s.owners ptr.place.address ptr =
      some (rows.isEmpty,after.owners) ∧ Ready after ps limit ptr rows ∧ Done s after ptr 1 := by
  obtain ⟨a,located,found,id,_,r,payload⟩ := ready.active.locate
  have mapped := ready.read
  change (NativeSharedState14.readShared s.bytes s.owners ptr).map (List.map MirNormalization14.project) =
      some rows at mapped
  cases decoded : NativeSharedState14.readShared s.bytes s.owners ptr with
  | none => simp [decoded] at mapped
  | some xs =>
    rw [decoded,Option.map_some] at mapped
    have vals : NativeSet14.read s.bytes r (NativeMember14.view ptr) = some xs := by
      simpa [NativeSharedState14.readShared,ready.active.1,NativeLoan14.read,located,payload,
        NativeMember14.view,NativeNormalize14.view] using decoded
    let after : State := ⟨s.bytes,resumed s.owners ptr.place.address a 1⟩
    have actual := NativeMember14.isEmpty_exact located payload vals
    have bit : xs.isEmpty = rows.isEmpty := by rw [← Option.some.inj mapped, List.isEmpty_map]
    rw [bit] at actual
    have kept (q : Pointer) (shared : NativeFrameGuard14.LiveShared s.owners q) :
        NativeFrameGuard14.LiveShared after.owners q ∧
        NativeSharedState14.readShared after.bytes after.owners q =
          NativeSharedState14.readShared s.bytes s.owners q := by
      have later := NativeMemberHistory14.parent found 1 shared
      refine ⟨later,?_⟩
      rw [NativeSharedState14.readShared_eq later,NativeSharedState14.readShared_eq shared]
      simp only [NativeNormalize14.read,after,NativeMemberHistory14.regions found]
    obtain ⟨parent,same⟩ := kept ptr ready.active
    have finalReady : NativeMemberQuery14.Ready after ps limit ptr rows :=
      ⟨NativeMemberHistory14.heap ready.heap found 1,NativeMemberHistory14.fence ready.fence found 1,
        ready.member,parent,by rw [same]; exact ready.read,ready.normalized⟩
    have retired := NativeMemberHistory14.expired ready.heap.registry found 1 0 (by decide)
    have done : NativeMemberQuery14.Done s after ptr 1 :=
      ⟨rfl,rfl,NativeMemberHistory14.future found 1,
        ⟨a,found,NativeLoan14.store_here _ _ _,fun i hi => by
          have only : i = 0 := by omega
          subst i
          simpa [NativeMemberQuery14.child,id] using retired⟩,
        fun _ away => NativeLoan14.store_elsewhere _ _ _ _ away,kept⟩
    exact ⟨after,actual,finalReady,done⟩

theorem switched {a : Arena} {p : Place} {rows : List Interval} {f : Frame Value}
    (v : a.Valid) (tracked : p ∈ a.kept) (own : Owned a.u.owners p)
    (read : a.u.read p = some rows) (norm : RustIntervals.Normalized rows)
    (received : f 4 = some (.owner p)) (scratch : f 5 = none ∧ f 6 = none) :
    ∃ t, run a.u f = some ⟨t,returned f rows.isEmpty,if rows.isEmpty then 4 else 2⟩ ∧
      Back a t p ∧ t.read p = some rows ∧ Owned t.owners p ∧
      (returned f rows.isEmpty) 4 = some (.owner p) := by
  obtain ⟨ptr,m,issued,place,ready,single,_,other⟩ :=
    NativeUseBorrow14.open_exact v.heap v.fence tracked own read norm
  obtain ⟨q,actual,next,effect⟩ := checked ready
  obtain ⟨t,released,closed⟩ := NativeMemberUse14.close next
    (NativeMemberUse14.still_single single effect)
  have back := closing v issued effect released other closed.frame closed.heap closed.fence
  have exit : releaseLocal ⟨a.u.bytes,q.owners⟩ ptr = some t := by
    rw [← show q.bytes = a.u.bytes from effect.bytes]
    exact released
  refine ⟨t,NativeUseEmpty14.run_path received scratch issued actual exit,back,?_,
    place ▸ closed.owned,?_⟩
  · simpa [State.read,State.slot,back.regions,back.bytes] using read
  · simp [returned,MirFrame14.put,received]

end RegexRel.SourceMatch.Trust.NativeJointEmpty14
