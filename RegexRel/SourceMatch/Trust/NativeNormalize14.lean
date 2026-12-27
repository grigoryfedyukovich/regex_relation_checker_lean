module

public import RegexRel.SourceMatch.Trust.NativeSet14
public import RegexRel.SourceMatch.Trust.NativeLoan14
public import RegexRel.SourceMatch.Trust.MirNormalizationAdmission14
public import RegexRel.MatchRelA3CharsetMergeRefine

/-! The pinned normalizer takes ownership of a vector read from its native
header and initialized payload. Its typed sort, iterator and merge loop
produce the words of a separately reserved return value. The old allocation
is retired from the ownership store and its byte footprint is cleared. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeNormalize14

open MirIntervalBytes14 (Heap)
open MirNormalization14 (WordInterval Vector project pushValue)
open NativeLoan14 (Allocation Place locate free)
open NativeSet14 (Region View)
open MatchRelA3Charset (pinnedNormalize)

abbrev Memory := NativeLoan14.Memory Region

def view (p : Place) : View := ⟨p.address,p.id,p.epoch⟩

def registered (m : Memory) (p : Place) : Option Region :=
  (locate m p.address p).bind Allocation.payload

def read (bytes : Heap) (m : Memory) (p : Place) : Option (List WordInterval) :=
  (registered m p).bind fun r => NativeSet14.read bytes r (view p)

def cell (a : Allocation Region) (items : List WordInterval) : Vector :=
  ⟨a.id,a.epoch,a.nextLoan,some items,a.stack⟩

def disjoint (a sizeA b sizeB : Nat) : Prop :=
  sizeA = 0 ∨ sizeB = 0 ∨ a+sizeA ≤ b ∨ b+sizeB ≤ a

instance (a sizeA b sizeB : Nat) : Decidable (disjoint a sizeA b sizeB) := by
  unfold disjoint; infer_instance

def separate (src dst : Place) (sr dr : Region) : Prop :=
  src.id ≠ dst.id ∧
  disjoint src.address 24 dst.address 24 ∧
  disjoint src.address 24 dr.data (8*dr.capacity) ∧
  disjoint sr.data (8*sr.capacity) dst.address 24 ∧
  disjoint sr.data (8*sr.capacity) dr.data (8*dr.capacity)

instance (src dst : Place) (sr dr : Region) : Decidable (separate src dst sr dr) := by
  unfold separate; infer_instance

theorem separate_headers {src dst sr dr} (sep : separate src dst sr dr) :
    dst.address ≠ src.address := by
  have apart := sep.2.1
  unfold disjoint at apart
  omega

def footprint (p : Place) (r : Region) (q : Nat) : Prop :=
  (p.address ≤ q ∧ q < p.address+24) ∨ (r.data ≤ q ∧ q < r.data+8*r.capacity)

instance (p : Place) (r : Region) (q : Nat) : Decidable (footprint p r q) := by
  unfold footprint; infer_instance

def clear (bytes : Heap) (p : Place) (r : Region) : Heap :=
  fun q => if footprint p r q then none else bytes q

/-- The destination allocation is reserved for the return. Its capacity
    accommodates the normalizer's Vec::with_capacity request. -/
def run (bytes : Heap) (m : Memory) (src dst : Place) : Option (Heap × Memory) := do
  let a ← locate m src.address src
  let b ← locate m dst.address dst
  let sr ← a.payload
  let dr ← b.payload
  if separate src dst sr dr ∧ a.stack = [] ∧ b.stack = [] then
    let items ← NativeSet14.read bytes sr (view src)
    if items.length ≤ dr.capacity then
      let normalized ← MirNormalizationEntry14.body (cell a items)
      let retired ← free m src.address src
      let result ← NativeSet14.publish (clear bytes src sr) dr (view dst) normalized.loop.value
      return (result,retired)
    else none
  else none

theorem attempt {bytes m src dst a b sr dr items}
    (source : locate m src.address src = some a) (destination : locate m dst.address dst = some b)
    (sourceRegion : a.payload = some sr) (destinationRegion : b.payload = some dr)
    (sep : separate src dst sr dr) (sourceFree : a.stack = []) (destinationFree : b.stack = [])
    (decoded : NativeSet14.read bytes sr (view src) = some items) (room : items.length ≤ dr.capacity) :
    ∃ r, MirNormalizationEntry14.body (cell a items) = some r ∧
      r.source.contents = none ∧
      MirNormalizationLoop14.Finished r.loop
        (MirNormalizationEntry14.iterator (cell a items) items)
        (MirNormalizationEntry14.output (cell a items))
        (((MirNormalizationEntry14.sorted items).foldl pushValue []).reverse) ∧
      r.loop.value.map project = pinnedNormalize.run (items.map project) ∧
      run bytes m src dst =
        (NativeSet14.publish (clear bytes src sr) dr (view dst) r.loop.value).map
          (fun result => (result,NativeLoan14.store m src.address none)) := by
  have width := NativeSet14.width decoded
  obtain ⟨r,computed,retired,finished,projected⟩ :=
    MirNormalizationEntry14.body_exact (cell a items) items sourceFree rfl (by omega)
  refine ⟨r,computed,retired,finished,projected,?_⟩
  cases pub : NativeSet14.publish (clear bytes src sr) dr (view dst) r.loop.value <;>
    simp [run, source, destination, sourceRegion, destinationRegion, sep, sourceFree,
      destinationFree, decoded, room, computed, free, pub]

theorem separate_clear {bytes src dst sr dr q}
    (sep : separate src dst sr dr) (inside : footprint src sr q) :
    clear bytes src sr q = none ∧ ¬ footprint dst dr q := by
  obtain ⟨_,hh,hd,dh,dd⟩ := sep
  refine ⟨by simp [clear,inside],?_⟩
  unfold footprint at inside ⊢
  unfold disjoint at hh hd dh dd
  omega

private theorem fold_bound (xs acc : List WordInterval) :
    (xs.foldl pushValue acc).length ≤ acc.length + xs.length := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    have step : (pushValue acc x).length ≤ acc.length + 1 := by
      cases acc with
      | nil => simp [pushValue]
      | cons last tail =>
        by_cases h : MirNormalization14.adjacent last x = true <;> simp [pushValue,h]
    have rest := ih (pushValue acc x)
    simp only [List.foldl_cons,List.length_cons]
    omega

theorem succeeds {bytes m src dst a b sr dr items}
    (source : locate m src.address src = some a) (destination : locate m dst.address dst = some b)
    (sourceRegion : a.payload = some sr) (destinationRegion : b.payload = some dr)
    (sep : separate src dst sr dr) (sourceFree : a.stack = []) (destinationFree : b.stack = [])
    (decoded : NativeSet14.read bytes sr (view src) = some items)
    (ready : NativeSet14.Ready (clear bytes src sr) dr (view dst) items.length) :
    ∃ out after, run bytes m src dst = some (out,after) := by
  obtain ⟨live,header,align,address,legal,vacantHeader,vacantData⟩ := ready
  have room : items.length ≤ dr.capacity := legal.1
  obtain ⟨r,_,_,finished,_,computed⟩ :=
    attempt source destination sourceRegion destinationRegion sep sourceFree destinationFree decoded room
  have len : r.loop.value.length ≤ items.length := by
    rw [finished.1]
    simpa [MirNormalizationEntry14.sorted] using fold_bound (MirNormalizationEntry14.sorted items) []
  have readyResult : NativeSet14.Ready (clear bytes src sr) dr (view dst) r.loop.value.length :=
    ⟨live,header,align,address,⟨len.trans room,legal.2⟩,vacantHeader,VecPayload14.vacant_prefix _ _ _ _ len vacantData⟩
  rw [computed,NativeSet14.publish_exact readyResult,Option.map_some]
  exact ⟨_,_,rfl⟩

theorem run_spec {bytes m src dst out after}
    (ran : run bytes m src dst = some (out,after)) :
    ∃ a b sr dr items r,
      locate m src.address src = some a ∧ locate m dst.address dst = some b ∧
      a.payload = some sr ∧ b.payload = some dr ∧ separate src dst sr dr ∧
      a.stack = [] ∧ b.stack = [] ∧
      NativeSet14.read bytes sr (view src) = some items ∧ items.length ≤ dr.capacity ∧
      MirNormalizationEntry14.body (cell a items) = some r ∧
      NativeSet14.publish (clear bytes src sr) dr (view dst) r.loop.value = some out ∧
      free m src.address src = some after := by
  unfold run at ran
  obtain ⟨a,source,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨b,destination,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨sr,sourcePayload,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨dr,destPayload,ran⟩ := Option.bind_eq_some_iff.mp ran
  split at ran
  · rename_i valid
    obtain ⟨items,decoded,ran⟩ := Option.bind_eq_some_iff.mp ran
    split at ran
    · rename_i room
      obtain ⟨r,computed,ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨m',freed,ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨out',published,ran⟩ := Option.bind_eq_some_iff.mp ran
      cases ran
      exact ⟨a,b,sr,dr,items,r,source,destination,sourcePayload,destPayload,
        valid.1,valid.2.1,valid.2.2,decoded,room,computed,published,freed⟩
    · contradiction
  · contradiction

theorem output {bytes m src dst out after}
    (ran : run bytes m src dst = some (out,after)) :
    ∃ items value, read bytes m src = some items ∧ read out after dst = some value ∧
      value.map project = pinnedNormalize.run (items.map project) := by
  obtain ⟨a,b,sr,dr,items,r,source,destination,sourcePayload,destPayload,
    sep,sourceFree,_,decoded,_,computed,published,freed⟩ := run_spec ran
  have width := NativeSet14.width decoded
  obtain ⟨expected,actual,_,_,projected⟩ :=
    MirNormalizationEntry14.body_exact (cell a items) items sourceFree rfl (by omega)
  rw [computed] at actual
  cases actual
  have afterDest : locate after dst.address dst = some b := by
    obtain ⟨_,_,_,frame⟩ := NativeLoan14.free_spec freed
    obtain ⟨found,same⟩ := NativeLoan14.locate_sound destination
    simp [locate,frame dst.address (separate_headers sep),found,same]
  have readback := NativeSet14.published published
  exact ⟨items,r.loop.value,by simp [read,registered,source,sourcePayload,decoded],
    by simp [read,registered,afterDest,destPayload,readback],projected⟩

theorem retired_read {bytes m src dst out after}
    (ran : run bytes m src dst = some (out,after)) :
    read out after src = none := by
  obtain ⟨a,b,sr,dr,items,r,source,destination,sourcePayload,destPayload,
    sep,sourceFree,destFree,decoded,room,computed,published,freed⟩ := run_spec ran
  obtain ⟨_,vacant,_,_⟩ := NativeLoan14.free_spec freed
  simp [read,registered,locate,vacant]

theorem byte_effects {bytes m src dst out after sr dr}
    (ran : run bytes m src dst = some (out,after))
    (source : registered m src = some sr) (destination : registered m dst = some dr) :
    (∀ q, footprint src sr q → out q = none) ∧
      ∀ q, ¬ footprint src sr q → ¬ footprint dst dr q → out q = bytes q := by
  obtain ⟨a,b,sr',dr',items,r,foundSrc,foundDst,sourcePayload,destPayload,
    sep,_,_,_,_,_,published,_⟩ := run_spec ran
  simp [registered,foundSrc,sourcePayload] at source
  simp [registered,foundDst,destPayload] at destination
  subst sr'
  subst dr'
  have cap : r.loop.value.length ≤ dr.capacity := (NativeSet14.read_spec (NativeSet14.published published)).2.2.1.1
  have untouched (q : Nat) (outside : ¬ footprint dst dr q) :
      out q = clear bytes src sr q := by
    apply NativeSet14.frame published q
    · unfold footprint at outside
      change q < dst.address ∨ dst.address+24 ≤ q
      omega
    · unfold footprint at outside
      omega
  exact ⟨fun q hit => (untouched q (separate_clear (bytes := bytes) sep hit).2).trans (by simp [clear,hit]),
    fun q hsrc hdst => (untouched q hdst).trans (by simp [clear,hsrc])⟩

theorem representation {bytes m src dst out after items}
    (ran : run bytes m src dst = some (out,after))
    (decoded : read bytes m src = some items)
    (ordered : ∀ i ∈ items, i.lo.val ≤ i.hi.val) :
    ∃ value, read out after dst = some value ∧
      RustIntervals.Normalized (value.map project) ∧
      ∀ n, RustCharsetNormalize.NumericMember (value.map project) n ↔
        RustCharsetNormalize.NumericMember (items.map project) n := by
  obtain ⟨actual,value,entered,returned,projected⟩ := output ran
  rw [decoded] at entered
  cases entered
  have bounded : RustCharsetNormalize.Bounded RustCharsetPrimitives.u32Max (items.map project) := by
    intro i mem
    obtain ⟨w,member,equal⟩ := List.mem_map.mp mem
    rw [← equal]
    refine ⟨ordered w member,?_⟩
    have hi := w.hi.isLt
    change w.hi.val ≤ 2^32-1
    omega
  obtain ⟨_,normalized,same⟩ := MatchRelA3Charset.pinned_normalizer_represents _ bounded
  exact ⟨value,returned,projected.symm ▸ normalized,projected.symm ▸ same⟩

abbrev Image := MirNormalizationAdmission14.Image
def load := MirNormalizationAdmission14.load

theorem Image.execution (im : Image rows) {bytes m src dst out after}
    (ran : run bytes m src dst = some (out,after)) :
    MirCursorAdmission14.BoundTemplate rows MirNormalizationAdmission14.normalizer ∧
    MirCursorAdmission14.BoundTemplate rows MirNormalizationAdmission14.key ∧
    read out after src = none ∧
    ∃ items value, read bytes m src = some items ∧ read out after dst = some value ∧
      value.map project = pinnedNormalize.run (items.map project) :=
  ⟨im.bound _ (by simp [MirNormalizationAdmission14.templates]),
    im.bound _ (by simp [MirNormalizationAdmission14.templates]),retired_read ran,output ran⟩

end RegexRel.SourceMatch.Trust.NativeNormalize14
