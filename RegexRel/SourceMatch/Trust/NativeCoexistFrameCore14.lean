module

public import RegexRel.SourceMatch.Trust.NativeCoexistLayout14

/-! Registry allocation and retirement and the byte frames for the
corresponding vector operations. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCoexistFrames14

open NativeCoexist14 (Keeps Lower LayoutFits)
open NativeLoan14 (Allocation Place)
open NativeNormalize14 (Memory registered view footprint clear)
open NativeSuffix14 (header data nextIndex)
open MirIntervalBytes14 (Heap)
open NativeHeapGuard14 (fresh)

/-- A registry replacement can introduce one suffix reservation. All
entries at other addresses are covered by the incoming lower fence. -/
theorem lower_frame {limit m after address} (lower : Lower limit m)
    (frame : NativeLoan14.PreservesElsewhere m after address)
    (atAddress : ∀ (p : Place) (r : NativeSet14.Region), p.address = address → registered after p = some r →
      limit ≤ p.address ∧ (0 < r.capacity → limit ≤ r.data)) :
    Lower limit after := by
  intro p r reg
  by_cases there : p.address = address
  · exact atAddress p r there reg
  · have old := NativeHeapGuard14.registered_frame (frame p.address there)
    exact lower p r (old.symm.trans reg)

theorem lower_allocated {limit m after address p} {r : NativeSet14.Region} (lower : Lower limit m)
    (head : limit ≤ address) (payload : 0 < r.capacity → limit ≤ r.data)
    (ran : NativeLoan14.allocate m address r = some (p,after)) :
    Lower limit after := by
  obtain ⟨_, identity, _, _, frame⟩ := NativeLoan14.allocate_spec ran
  have installed := NativeHeapGuard14.allocate_registered ran
  apply lower_frame lower frame
  intro q s here reg
  obtain ⟨a, known, _⟩ := NativeHeapGuard14.locate_registered installed
  obtain ⟨b, found, _⟩ := NativeHeapGuard14.locate_registered reg
  obtain ⟨slot, same⟩ := NativeLoan14.locate_sound known
  obtain ⟨other, identified⟩ := NativeLoan14.locate_sound found
  have pAddr : p.address = address := congrArg Place.address identity
  rw [pAddr, ← here] at slot
  cases Option.some.inj (slot.symm.trans other)
  have eq : q = p := identified.symm.trans ((congrArg (fun x => NativeLoan14.place x a) (here.trans pAddr.symm)).trans same)
  rw [eq] at reg
  cases Option.some.inj (reg.symm.trans installed)
  exact ⟨here.symm ▸ head,payload⟩

theorem lower_freed {limit m after address p} (lower : Lower limit m)
    (ran : NativeLoan14.free m address p = some after) :
    Lower limit after := by
  obtain ⟨_,vacant,_,frame⟩ := NativeLoan14.free_spec ran
  apply lower_frame lower frame
  intro q r here reg
  simp [registered,NativeLoan14.locate,here,vacant] at reg

theorem lower_borrowed {limit m after p ptr} (lower : Lower limit m)
    (ran : NativeLoan14.borrow m p.address p .shared = some (ptr,after)) :
    Lower limit after := by
  unfold NativeLoan14.borrow at ran
  obtain ⟨a,found,ran⟩ := Option.bind_eq_some_iff.mp ran
  split at ran
  · cases ran
    obtain ⟨located,_⟩ := NativeLoan14.locate_sound found
    apply lower_frame lower (fun _ away => NativeLoan14.store_elsewhere _ _ _ _ away)
    intro q r eq reg
    apply lower q r
    by_cases same : (⟨p.address,a.id,a.epoch⟩ : Place) = q
    · simpa [registered,NativeLoan14.locate,eq,located,NativeLoan14.place,NativeLoan14.push,same] using reg
    · simp [registered,NativeLoan14.locate,eq,NativeLoan14.place,NativeLoan14.push,same] at reg
  · contradiction

theorem lower_released {limit m after address ptr} (lower : Lower limit m)
    (ran : NativeLoan14.release m address ptr = some after) :
    Lower limit after := by
  unfold NativeLoan14.release at ran
  obtain ⟨a,found,same⟩ := Option.bind_eq_some_iff.mp ran
  cases same
  obtain ⟨located,_⟩ := NativeLoan14.locateLoan_sound found
  apply lower_frame lower (fun _ away => NativeLoan14.store_elsewhere _ _ _ _ away)
  intro q r eq reg
  apply lower q r
  by_cases same : (⟨address,a.id,a.epoch⟩ : Place) = q
  · simpa [registered,NativeLoan14.locate,eq,located,NativeLoan14.place,same] using reg
  · simp [registered,NativeLoan14.locate,eq,NativeLoan14.place,same] at reg

theorem clear_keeps {limit h m p r} (lower : Lower limit m) (reg : registered m p = some r) :
    Keeps limit h (clear h p r) := by
  intro q below
  simp [clear, lower.outside reg below]

theorem publish_keeps {limit h out p r xs}
    (head : limit ≤ p.address) (payload : 0 < r.capacity → limit ≤ r.data)
    (ran : NativeSet14.publish h r (view p) xs = some out) :
    Keeps limit h out := by
  intro q below
  apply NativeHeapGuard14.publish_frame ran
  unfold footprint
  by_cases nonempty : 0 < r.capacity
  · have data := payload nonempty
    omega
  · omega

theorem checked_publish {limit h out m after places address dest capacity items p}
    (lower : Lower limit m)
    (head : limit ≤ address) (payload : 0 < capacity → limit ≤ dest)
    (ran : NativeHeapGuard14.checkedAllocatePublish h m places address dest capacity items =
      some (p,out,after)) :
    Keeps limit h out ∧ Lower limit after := by
  obtain ⟨_,made⟩ := NativeHeapGuard14.checked_allocatePublish_spec ran
  unfold NativeHeapGuard14.allocatePublish at made
  obtain ⟨⟨q,next⟩,allocated,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨bytes,published,same⟩ := Option.bind_eq_some_iff.mp made
  have identity := (NativeLoan14.allocate_spec allocated).2.1
  have hq : limit ≤ q.address := by rw [identity]; exact head
  have kept := publish_keeps hq payload published
  have post := lower_allocated lower head payload allocated
  cases same
  exact ⟨kept,post⟩

theorem suffix_publish {limit frontier h out m after places index capacity items p}
    (lower : Lower limit m) (enclosed : limit ≤ frontier)
    (above : frontier ≤ header index)
    (ran : NativeHeapGuard14.checkedAllocatePublish h m places (header index) (data index) capacity items =
      some (p,out,after)) :
    Keeps limit h out ∧ Lower limit after :=
  checked_publish lower (enclosed.trans above) (fun _ => by
    have before := enclosed.trans above
    unfold data
    omega) ran

theorem normalize {limit h out m after src dst} (lower : Lower limit m)
    (ran : NativeNormalize14.run h m src dst = some (out,after)) :
    Keeps limit h out ∧ Lower limit after := by
  obtain ⟨a,b,sr,dr,_,_,source,destination,sourcePayload,destPayload,_,_,_,_,_,_,_,freed⟩ :=
    NativeNormalize14.run_spec ran
  have srcReg : registered m src = some sr := by simp [registered,source,sourcePayload]
  have dstReg : registered m dst = some dr := by simp [registered,destination,destPayload]
  exact ⟨fun q before => (NativeNormalize14.byte_effects ran srcReg dstReg).2 q
    (lower.outside srcReg before) (lower.outside dstReg before),lower_freed lower freed⟩

end RegexRel.SourceMatch.Trust.NativeCoexistFrames14
