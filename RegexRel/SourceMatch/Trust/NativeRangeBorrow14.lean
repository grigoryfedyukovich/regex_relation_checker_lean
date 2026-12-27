module

public import RegexRel.SourceMatch.Trust.NativeBorrowAcross14
public import RegexRel.SourceMatch.Trust.NativeRangeOwner14

/-! The parser issues _89 before from_interval. The borrow is transported
through both allocations, the checked footprint guard, the vector
normalizer, and retirement of the moved scratch owner. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeRangeBorrow14

open NativeRangeOwner14 (StoragePair Outcome build run)
open NativeDomainOwners14 (State reserve reserve_spec)
open NativeLoan14 (Allocation Place Pointer borrow push)
open NativeBorrowAcross14 (patch reserve_patch_live reserve_vacant apartFrom_patch_push
  sortLoop_store_other borrow_slot borrow_transfer)

theorem build_patch {s : State} {address : Nat} {a : Allocation NativeSet14.Region}
    (present : s.owners.atAddress address = some a) (layout : StoragePair)
    (kept : List Place) (stack : NativeFrame14.Stack MirInterval14.Value) :
    build (patch s address (some (push a .shared))) layout kept stack =
      (build s layout kept stack).map
        (fun (after,p) => (patch after address (some (push a .shared)),p)) := by
  have counter : (patch s address (some (push a .shared))).owners.nextId = s.owners.nextId := rfl
  simp only [build,counter]
  split
  · simp only [reserve_patch_live s layout.scratch present .shared]
    cases resSrc : reserve s layout.scratch with
    | none => rfl
    | some first =>
      obtain ⟨src,one⟩ := first
      have old : s.owners.atAddress address ≠ none := by simp [present]
      have oneSlot := ((reserve_spec resSrc).2.2.2.2 address old).trans present
      have srcAway : address ≠ src.address := by
        have eq := congrArg Place.address (reserve_spec resSrc).2.1
        intro hit
        exact old ((hit.trans eq) ▸ reserve_vacant resSrc)
      simp only [Option.map_some,Bind.bind,Option.bind_some]
      rw [reserve_patch_live one layout.dest oneSlot .shared]
      cases resDst : reserve one layout.dest with
      | none => rfl
      | some second =>
        obtain ⟨dst,two⟩ := second
        have oneOld : one.owners.atAddress address ≠ none := by simp [oneSlot]
        have twoSlot := ((reserve_spec resDst).2.2.2.2 address oneOld).trans oneSlot
        have dstAway : address ≠ dst.address := by
          have eq := congrArg Place.address (reserve_spec resDst).2.1
          intro hit
          exact oneOld ((hit.trans eq) ▸ reserve_vacant resDst)
        simp only [Option.map_some,Option.bind_some,apartFrom_patch_push two twoSlot .shared]
        split
        · simp only [Option.map_bind, Function.comp_apply]
          congr 1
          funext packed
          congr 1
          funext array
          change (NativeSortLoop14.run array
            (NativeLoan14.store two.owners address (some (push a .shared))) src dst).bind _ = _
          rw [sortLoop_store_other srcAway dstAway]
          simp only [Option.bind_map, Function.comp_apply]
          rfl
        · rfl
  · rfl

theorem run_patch {s : State} {address : Nat} {a : Allocation NativeSet14.Region}
    (present : s.owners.atAddress address = some a) (layout : StoragePair)
    (kept : List Place) (lo hi : Scalar) :
    run (patch s address (some (push a .shared))) layout kept lo hi =
      (run s layout kept lo hi).map (fun
        | .returned after p => .returned (patch after address (some (push a .shared))) p
        | .panicked stack trace => .panicked stack trace) := by
  simp only [run,Bind.bind,Option.map_bind,Function.comp_apply]
  congr 1
  funext ⟨status,stack,trace⟩
  cases status
  · simp only [build_patch present,Option.bind_map,Option.map_bind,Function.comp_apply]
    rfl
  · rfl

/-- The normal range return is unchanged when the shared operand was issued
    first. The memory returned by the real early execution is exactly the
    memory produced by issuing the same handle after the range return. -/
theorem handoff {s : State} {layout : StoragePair} {kept : List Place} {lo hi : Scalar}
    {old dst : Place} {ptr : Pointer} {borrowed : NativeNormalize14.Memory} {after : State}
    (member : old ∈ kept)
    (issued : borrow s.owners old.address old .shared = some (ptr,borrowed))
    (made : run s layout kept lo hi = some (.returned after dst)) :
    ∃ live, run ⟨s.bytes,borrowed⟩ layout kept lo hi = some (.returned ⟨after.bytes,live⟩ dst) ∧
      borrow after.owners old.address old .shared = some (ptr,live) := by
  obtain ⟨a,found,_,stored⟩ := borrow_slot issued
  have carried := run_patch (NativeLoan14.locate_sound found).1 layout kept lo hi
  rw [made] at carried
  refine ⟨NativeLoan14.store after.owners old.address (some (push a .shared)), ?_, ?_⟩
  · simpa only [stored,Option.map_some,patch] using carried
  · exact borrow_transfer issued stored (NativeRangeOwner14.kept_slot made member)

theorem from_deferred {s : State} {layout : StoragePair} {kept : List Place} {lo hi : Scalar}
    {old dst : Place} {ptr : Pointer} {live : NativeNormalize14.Memory} {after : State}
    (member : old ∈ kept)
    (made : run s layout kept lo hi = some (.returned after dst))
    (deferred : borrow after.owners old.address old .shared = some (ptr,live)) :
    ∃ borrowed, borrow s.owners old.address old .shared = some (ptr,borrowed) ∧
      run ⟨s.bytes,borrowed⟩ layout kept lo hi = some (.returned ⟨after.bytes,live⟩ dst) := by
  obtain ⟨a,_,_,stored⟩ := borrow_slot deferred
  have issued := borrow_transfer deferred stored (NativeRangeOwner14.kept_slot made member).symm
  obtain ⟨actual,early,late⟩ := handoff member issued made
  have equal : actual = live := congrArg Prod.snd (Option.some.inj (late.symm.trans deferred))
  exact ⟨_,issued,equal ▸ early⟩

/-- The early reference still selects its original live allocation at the
    parser continuation. Its allocation identity, epoch, and top of stack
    come from the successful issuance. -/
theorem held {s : State} {layout : StoragePair} {kept : List Place} {lo hi : Scalar}
    {old dst : Place} {ptr : Pointer} {borrowed : NativeNormalize14.Memory} {after : State}
    (member : old ∈ kept)
    (issued : borrow s.owners old.address old .shared = some (ptr,borrowed))
    (made : run ⟨s.bytes,borrowed⟩ layout kept lo hi = some (.returned after dst)) :
    ∃ a, NativeLoan14.locate s.owners old.address old = some a ∧
      NativeLoan14.locateLoan after.owners old.address ptr = some (push a .shared) ∧
      NativeLoan14.read after.owners old.address ptr = a.payload := by
  have same := NativeRangeOwner14.kept_slot made member
  obtain ⟨a,found,rfl,stored⟩ := borrow_slot issued
  have active : NativeLoan14.locateLoan after.owners old.address
      (NativeLoan14.issue old.address a .shared) = some (push a .shared) := by
    simp [NativeLoan14.locateLoan,NativeLoan14.locate,same,stored,NativeLoan14.issue,
      NativeLoan14.place,push]
  exact ⟨a,found,active,by simp [NativeLoan14.read,active,push]⟩

end RegexRel.SourceMatch.Trust.NativeRangeBorrow14
