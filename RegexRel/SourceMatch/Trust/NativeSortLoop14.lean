module

public import RegexRel.SourceMatch.Trust.NativeNormalize14
public import RegexRel.SourceMatch.Trust.NativeMerge14

/-! Physical execution of the selected normalizer. The E3 slice sort
contract orders the decoded words by the checked key closure. The sorted
payload is written back into the source allocation. IntoIter reads that
payload one interval at a time while the reserved destination grows in
place. The exhausted source is freed before the destination returns. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeSortLoop14

open MirIntervalBytes14 (Heap readInterval)
open MirNormalization14 (WordInterval project pushValue)
open MirNormalizationEntry14 (keyCallback keyCmp sorted)
open NativeLoan14 (Allocation Place free locate)
open NativeNormalize14 (Memory view registered separate footprint clear)
open NativeSet14 (Region Ready descriptor)
open MatchRelA3Charset (pinnedNormalize)

def itemCell (r : Region) (x : WordInterval) : MirBorrow14.Cell WordInterval :=
  {MirBorrow14.fresh r.owner x with epoch := r.epoch}

def key (r : Region) (x : WordInterval) : Option MirNormalization14.Value :=
  let c := itemCell r x
  keyCallback (MirBorrow14.push c .shared)
    (MirFrame14.args [.closure,.reference (MirBorrow14.handle c .shared)])

theorem key_exact (r : Region) (x : WordInterval) :
    key r x = some (.keyPair x.lo x.hi) :=
  MirNormalizationEntry14.key_exact _ _ x (MirBorrow14.read_new _ _) rfl

def compare (r : Region) (a b : WordInterval) : Bool :=
  match key r a, key r b with
  | some (.keyPair al ah), some (.keyPair bl bh) =>
    decide (al.val < bl.val ∨ al.val = bl.val ∧ ah.val ≤ bh.val)
  | _, _ => false

theorem compare_exact (r : Region) : compare r = keyCmp := by
  funext a b
  simp [compare,key_exact,keyCmp]

def orderedHeap (bytes : Heap) (r : Region) (items : List WordInterval) : Heap :=
  VecPayload14.write bytes r.data (items.mergeSort (compare r))

theorem ordered_heap {bytes r p items}
    (decoded : NativeSet14.read bytes r p = some items) :
    NativeSet14.read (orderedHeap bytes r items) r p = some (sorted items) := by
  obtain ⟨live,head,legal,_⟩ := NativeSet14.read_spec decoded
  rw [orderedHeap,compare_exact]
  change NativeSet14.read (VecPayload14.write bytes r.data (sorted items)) r p = _
  have length : (sorted items).length = items.length := by simp [sorted]
  have data := VecPayload14.read_write bytes r.data (sorted items)
  rw [length] at data
  have header : VecHeader14.read (VecPayload14.write bytes r.data (sorted items)) p.header =
      VecHeader14.read bytes p.header := by
    unfold VecHeader14.read
    rw [VecPayload14.read_bytes_congr _ bytes _ _ (by
      intro q lo hi
      apply VecPayload14.write_outside
      rw [length]
      have span := live.2.2.2
      have cap := legal.1
      change items.length ≤ r.capacity at cap
      omega)]
  simp [NativeSet14.read,live,header,head,descriptor,data]

theorem ordered_frame {bytes r p items} (decoded : NativeSet14.read bytes r p = some items)
    {q} (outside : q < r.data ∨ r.data+8*r.capacity ≤ q) :
    orderedHeap bytes r items q = bytes q := by
  have cap : items.length ≤ r.capacity := (NativeSet14.read_spec decoded).2.2.1.1
  apply VecPayload14.write_outside
  simp only [List.length_mergeSort]
  omega

/-- The cursor is the current physical address of the IntoIter payload.
    The remaining count comes from the original header length. -/
def consume (r : Region) (dst : Place) : Nat → Nat → Heap → Option Heap
  | 0,_,bytes => some bytes
  | n+1,cursor,bytes => do
    let x ← readInterval bytes cursor
    let after ← NativeMerge14.step bytes r (view dst) x
    consume r dst n (cursor+8) after

private theorem outside {dst r q} (away : ¬ footprint dst r q) :
    (q < dst.address ∨ dst.address+24 ≤ q) ∧ (q < r.data ∨ r.data+8*r.capacity ≤ q) := by
  unfold footprint at away
  omega

theorem consume_frame {r dst n cursor bytes out}
    (ran : consume r dst n cursor bytes = some out) {q} (away : ¬ footprint dst r q) :
    out q = bytes q := by
  induction n generalizing cursor bytes with
  | zero => cases ran; rfl
  | succ n ih =>
    obtain ⟨x,_,step⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨after,merged,rest⟩ := Option.bind_eq_some_iff.mp step
    exact (ih rest).trans (NativeMerge14.step_frame merged q (outside away).1 (outside away).2)

theorem consume_exact {r dst cursor bytes} (xs acc : List WordInterval)
    (source : VecPayload14.read bytes cursor xs.length = some xs)
    (output : NativeSet14.read bytes r (view dst) = some acc.reverse)
    (room : acc.length+xs.length ≤ r.capacity)
    (gap : ∀ q, cursor ≤ q → q < cursor+8*xs.length → ¬ footprint dst r q) :
    ∃ out, consume r dst xs.length cursor bytes = some out ∧
      NativeSet14.read out r (view dst) = some (xs.foldl pushValue acc).reverse := by
  induction xs generalizing acc cursor bytes with
  | nil => exact ⟨bytes,rfl,output⟩
  | cons x xs ih =>
    have ⟨item,tail⟩ := (VecPayload14.read_cons_iff bytes cursor xs.length x xs).mp source
    simp only [List.length_cons] at room gap
    obtain ⟨after,merged,next⟩ := NativeMerge14.step_exact x acc output (by omega)
    have apart (q : Nat) (lo : cursor+8 ≤ q) (hi : q < cursor+8+8*xs.length) :=
      gap q (by omega) (by omega)
    have tailAfter : VecPayload14.read after (cursor+8) xs.length = some xs := by
      rw [VecPayload14.read_congr _ bytes _ _ (by
        intro q lo hi
        have frame := outside (apart q lo hi)
        exact NativeMerge14.step_frame merged q frame.1 frame.2)]
      exact tail
    have len := MirNormalizeLookup14.push_length acc x
    obtain ⟨out,ran,got⟩ := ih (pushValue acc x) tailAfter next (by omega) apart
    exact ⟨out,by simp [consume,item,merged,ran],got⟩

theorem ready_congr {bytes other dst dr n}
    (agree : ∀ q, footprint dst dr q → bytes q = other q) :
    Ready bytes dr (view dst) n ↔ Ready other dr (view dst) n := by
  suffices preserve : ∀ a b : Heap,
      (∀ q, footprint dst dr q → a q = b q) →
      Ready a dr (view dst) n → Ready b dr (view dst) n by
    exact ⟨preserve bytes other agree,preserve other bytes (fun q hit => (agree q hit).symm)⟩
  intro a b same ready
  obtain ⟨live,h,align,bound,legal,head,data⟩ := ready
  refine ⟨live,h,align,bound,legal,?_,?_⟩
  · rw [VecPayload14.vacant_iff] at head ⊢
    intro i hi
    rw [← same _ (Or.inl (by
      change dst.address ≤ dst.address+i ∧ dst.address+i < dst.address+24
      omega))]
    exact head i hi
  · rw [VecPayload14.vacant_iff] at data ⊢
    intro i hi
    have le : n ≤ dr.capacity := legal.1
    rw [← same _ (Or.inr (by omega))]
    exact data i hi

private theorem swap_separate {src dst sr dr} (sep : separate src dst sr dr) :
    separate dst src dr sr := by
  obtain ⟨id,hh,hd,dh,dd⟩ := sep
  refine ⟨Ne.symm id,?_,?_,?_,?_⟩ <;>
    unfold NativeNormalize14.disjoint at * <;> omega

theorem sort_ready {bytes src dst sr dr items n}
    (decoded : NativeSet14.read bytes sr (view src) = some items)
    (sep : separate src dst sr dr) :
    Ready (orderedHeap bytes sr items) dr (view dst) n ↔ Ready bytes dr (view dst) n := by
  apply ready_congr
  intro q hit
  exact ordered_frame decoded (outside (NativeNormalize14.separate_clear (bytes := bytes)
    (swap_separate sep) hit).2).2

theorem clear_ready {bytes src dst sr dr n} (sep : separate src dst sr dr) :
    Ready (clear bytes src sr) dr (view dst) n ↔ Ready bytes dr (view dst) n := by
  apply ready_congr
  intro q hit
  have away := (NativeNormalize14.separate_clear (bytes := bytes) (swap_separate sep) hit).2
  simp [clear,away]

def accumulate (bytes : Heap) (sr : Region) (dst : Place) (dr : Region)
    (n : Nat) : Option Heap :=
  if Ready bytes dr (view dst) n then
    consume dr dst n sr.data (NativeSet14.install bytes dr (view dst) [])
  else none

theorem accumulate_exact {bytes src sr dst dr items}
    (source : NativeSet14.read bytes sr (view src) = some items)
    (sep : separate src dst sr dr)
    (ready : Ready bytes dr (view dst) items.length) :
    ∃ out, accumulate bytes sr dst dr items.length = some out ∧
      NativeSet14.read out dr (view dst) = some (items.foldl pushValue []).reverse := by
  have reservation := ready
  obtain ⟨live,h,align,bound,legal,header,_⟩ := ready
  have empty : Ready bytes dr (view dst) 0 :=
    ⟨live,h,align,bound,⟨Nat.zero_le _,legal.2⟩,header,rfl⟩
  have cap : items.length ≤ sr.capacity := (NativeSet14.read_spec source).2.2.1.1
  have gap (q : Nat) (lo : sr.data ≤ q) (hi : q < sr.data+8*items.length) :
      ¬ footprint dst dr q :=
    (NativeNormalize14.separate_clear (bytes := bytes) sep (Or.inr ⟨lo,by omega⟩)).2
  have unchanged : VecPayload14.read (NativeSet14.install bytes dr (view dst) [])
      sr.data items.length = some items := by
    rw [VecPayload14.read_congr _ bytes _ _ (by
      intro q lo hi
      exact VecHeader14.write_outside _ _ _ _ (outside (gap q lo hi)).1)]
    exact (NativeSet14.read_spec source).2.2.2
  obtain ⟨out,ran,got⟩ := consume_exact items [] unchanged
    (NativeSet14.read_install (xs := []) empty) (by simpa [descriptor] using legal.1) gap
  exact ⟨out,by simp [accumulate,reservation,ran],got⟩

theorem accumulate_frame {bytes sr dst dr n out}
    (ran : accumulate bytes sr dst dr n = some out) {q} (away : ¬ footprint dst dr q) :
    out q = bytes q := by
  unfold accumulate at ran
  split at ran
  · rw [consume_frame ran away]
    exact VecHeader14.write_outside _ _ _ _ (outside away).1
  · contradiction

def run (bytes : Heap) (m : Memory) (src dst : Place) : Option (Heap × Memory) := do
  let a ← locate m src.address src
  let b ← locate m dst.address dst
  let sr ← a.payload
  let dr ← b.payload
  if separate src dst sr dr ∧ a.stack = [] ∧ b.stack = [] then
    let items ← NativeSet14.read bytes sr (view src)
    let merged ← accumulate (orderedHeap bytes sr items) sr dst dr items.length
    let retired ← free m src.address src
    return (clear merged src sr,retired)
  else none

def normalized (items : List WordInterval) : List WordInterval :=
  ((sorted items).foldl pushValue []).reverse

theorem project_normalized (items : List WordInterval) :
    (normalized items).map project = pinnedNormalize.run (items.map project) := by
  rw [normalized,List.map_reverse,MirNormalizationEntry14.fold_refines,
    MirNormalizationEntry14.sort_refines]
  rfl

private theorem clear_destination {bytes src sr dst dr items}
    (sep : separate src dst sr dr)
    (returned : NativeSet14.read bytes dr (view dst) = some items) :
    NativeSet14.read (clear bytes src sr) dr (view dst) = some items := by
  obtain ⟨current,head,legal,data⟩ := NativeSet14.read_spec returned
  have unchanged (q : Nat) (hit : footprint dst dr q) : clear bytes src sr q = bytes q := by
    have away := (NativeNormalize14.separate_clear (bytes := bytes) (swap_separate sep) hit).2
    simp [clear,away]
  have head' : VecHeader14.read (clear bytes src sr) dst.address =
      VecHeader14.read bytes dst.address := by
    unfold VecHeader14.read
    rw [VecPayload14.read_bytes_congr _ bytes _ _ (fun q lo hi => unchanged q (Or.inl ⟨lo,hi⟩))]
  have data' : VecPayload14.read (clear bytes src sr) dr.data items.length =
      VecPayload14.read bytes dr.data items.length := by
    apply VecPayload14.read_congr
    intro q lo hi
    have cap : items.length ≤ dr.capacity := legal.1
    exact unchanged q (Or.inr ⟨lo,by omega⟩)
  change VecHeader14.read bytes dst.address = _ at head
  have headView : VecHeader14.read (clear bytes src sr) (view dst).header =
      some (descriptor dr items.length) := head'.trans head
  simp [NativeSet14.read,current,headView,descriptor,data',data]

theorem run_spec {bytes m src dst out after}
    (ran : run bytes m src dst = some (out,after)) :
    ∃ a b sr dr items merged,
      locate m src.address src = some a ∧ locate m dst.address dst = some b ∧
      a.payload = some sr ∧ b.payload = some dr ∧ separate src dst sr dr ∧
      a.stack = [] ∧ b.stack = [] ∧
      NativeSet14.read bytes sr (view src) = some items ∧
      accumulate (orderedHeap bytes sr items) sr dst dr items.length = some merged ∧
      free m src.address src = some after ∧ out = clear merged src sr := by
  unfold run at ran
  obtain ⟨a,source,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨b,destination,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨sr,sourcePayload,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨dr,destPayload,ran⟩ := Option.bind_eq_some_iff.mp ran
  split at ran
  · rename_i valid
    obtain ⟨items,decoded,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨merged,mergedEq,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨retired,freed,ran⟩ := Option.bind_eq_some_iff.mp ran
    cases ran
    exact ⟨a,b,sr,dr,items,merged,source,destination,sourcePayload,destPayload,
      valid.1,valid.2.1,valid.2.2,decoded,mergedEq,freed,rfl⟩
  · contradiction

theorem accumulated {bytes src sr dst dr items merged}
    (decoded : NativeSet14.read bytes sr (view src) = some items)
    (sep : separate src dst sr dr)
    (ran : accumulate (orderedHeap bytes sr items) sr dst dr items.length = some merged) :
    NativeSet14.read merged dr (view dst) = some (normalized items) := by
  have ready : Ready (orderedHeap bytes sr items) dr (view dst) items.length := by
    by_contra notReady
    simp [accumulate,notReady] at ran
  have length : (sorted items).length = items.length := by simp [sorted]
  obtain ⟨expected,computed,result⟩ := accumulate_exact (ordered_heap decoded) sep
    (show Ready (orderedHeap bytes sr items) dr (view dst) (sorted items).length by rwa [length])
  rw [length,ran] at computed
  cases computed
  exact result

theorem succeeds {bytes m src dst a b sr dr items}
    (source : locate m src.address src = some a) (destination : locate m dst.address dst = some b)
    (sourceRegion : a.payload = some sr) (destinationRegion : b.payload = some dr)
    (sep : separate src dst sr dr) (sourceFree : a.stack = []) (destinationFree : b.stack = [])
    (decoded : NativeSet14.read bytes sr (view src) = some items)
    (ready : Ready bytes dr (view dst) items.length) :
    ∃ out after, run bytes m src dst = some (out,after) := by
  have reservation := (sort_ready decoded sep).mpr ready
  have length : (sorted items).length = items.length := by simp [sorted]
  obtain ⟨merged,ran,_⟩ := accumulate_exact (ordered_heap decoded) sep
    (show Ready (orderedHeap bytes sr items) dr (view dst) (sorted items).length by rwa [length])
  rw [length] at ran
  refine ⟨clear merged src sr,NativeLoan14.store m src.address none,?_⟩
  simp [run,source,destination,sourceRegion,destinationRegion,sep,sourceFree,destinationFree,
    decoded,ran,free]

theorem succeeds_after_clear {bytes m src dst a b sr dr items}
    (source : locate m src.address src = some a) (destination : locate m dst.address dst = some b)
    (sourceRegion : a.payload = some sr) (destinationRegion : b.payload = some dr)
    (sep : separate src dst sr dr) (sourceFree : a.stack = []) (destinationFree : b.stack = [])
    (decoded : NativeSet14.read bytes sr (view src) = some items)
    (ready : Ready (clear bytes src sr) dr (view dst) items.length) :
    ∃ out after, run bytes m src dst = some (out,after) :=
  succeeds source destination sourceRegion destinationRegion sep sourceFree destinationFree
    decoded ((clear_ready sep).mp ready)

theorem output_words {bytes m src dst out after}
    (ran : run bytes m src dst = some (out,after)) :
    ∃ items, NativeNormalize14.read bytes m src = some items ∧ NativeNormalize14.read out after dst = some (normalized items) := by
  obtain ⟨a,b,sr,dr,items,merged,source,destination,sourcePayload,destPayload,
    sep,_,_,decoded,loop,freed,rfl⟩ := run_spec ran
  have result := clear_destination sep (accumulated decoded sep loop)
  have afterDest : locate after dst.address dst = some b := by
    obtain ⟨_,_,_,frame⟩ := NativeLoan14.free_spec freed
    obtain ⟨found,same⟩ := NativeLoan14.locate_sound destination
    simp [locate,frame dst.address (NativeNormalize14.separate_headers sep),found,same]
  exact ⟨items,by simp [NativeNormalize14.read,registered,source,sourcePayload,decoded],
    by simp [NativeNormalize14.read,registered,afterDest,destPayload,result]⟩

theorem output {bytes m src dst out after}
    (ran : run bytes m src dst = some (out,after)) :
    ∃ items value, NativeNormalize14.read bytes m src = some items ∧ NativeNormalize14.read out after dst = some value ∧
      value.map project = pinnedNormalize.run (items.map project) := by
  obtain ⟨items,source,dest⟩ := output_words ran
  exact ⟨items,normalized items,source,dest,project_normalized items⟩

theorem retired_read {bytes m src dst out after}
    (ran : run bytes m src dst = some (out,after)) :
    NativeNormalize14.read out after src = none := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,freed,_⟩ := run_spec ran
  obtain ⟨_,vacant,_,_⟩ := NativeLoan14.free_spec freed
  simp [NativeNormalize14.read,registered,locate,vacant]

theorem ownership_effects {bytes m src dst out after}
    (ran : run bytes m src dst = some (out,after)) :
    after = NativeLoan14.store m src.address none := by
  obtain ⟨_,_,_,_,_,_,source,_,_,_,_,sourceFree,_,_,_,freed,_⟩ := run_spec ran
  simpa [free,source,sourceFree] using freed.symm

theorem byte_effects {bytes m src dst out after sr dr}
    (ran : run bytes m src dst = some (out,after))
    (source : registered m src = some sr) (destination : registered m dst = some dr) :
    (∀ q, footprint src sr q → out q = none) ∧
      ∀ q, ¬ footprint src sr q → ¬ footprint dst dr q → out q = bytes q := by
  obtain ⟨a,b,sr',dr',items,merged,foundSrc,foundDst,sourcePayload,destPayload,
    _,_,_,decoded,loop,_,rfl⟩ := run_spec ran
  simp [registered,foundSrc,sourcePayload] at source
  simp [registered,foundDst,destPayload] at destination
  subst sr'
  subst dr'
  constructor
  · exact fun q hit => by simp [clear,hit]
  · intro q srcFrame dstFrame
    simp only [clear,srcFrame,ite_false]
    exact (accumulate_frame loop dstFrame).trans (ordered_frame decoded (outside srcFrame).2)

theorem representation {bytes m src dst out after items}
    (ran : run bytes m src dst = some (out,after))
    (decoded : NativeNormalize14.read bytes m src = some items)
    (ordered : ∀ i ∈ items, i.lo.val ≤ i.hi.val) :
    ∃ value, NativeNormalize14.read out after dst = some value ∧
      RustIntervals.Normalized (value.map project) ∧
      ∀ n, RustCharsetNormalize.NumericMember (value.map project) n ↔
        RustCharsetNormalize.NumericMember (items.map project) n := by
  obtain ⟨actual,value,entered,returned,projected⟩ := output ran
  rw [decoded] at entered
  cases entered
  obtain ⟨_,normalized,same⟩ := MatchRelA3Charset.pinned_normalizer_represents _
    (MirNormalizeLookup14.bounded items ordered)
  exact ⟨value,returned,projected.symm ▸ normalized,projected.symm ▸ same⟩

abbrev Image := MirNormalizationAdmission14.Image
def load := MirNormalizationAdmission14.load

theorem Image.execution (im : Image rows) {bytes m src dst out after}
    (ran : run bytes m src dst = some (out,after)) :
    MirCursorAdmission14.BoundTemplate rows MirNormalizationAdmission14.normalizer ∧
    MirCursorAdmission14.BoundTemplate rows MirNormalizationAdmission14.key ∧
    NativeNormalize14.read out after src = none ∧
    ∃ items value, NativeNormalize14.read bytes m src = some items ∧ NativeNormalize14.read out after dst = some value ∧
      value.map project = pinnedNormalize.run (items.map project) :=
  ⟨im.bound _ (by simp [MirNormalizationAdmission14.templates]),
    im.bound _ (by simp [MirNormalizationAdmission14.templates]),retired_read ran,output ran⟩

end RegexRel.SourceMatch.Trust.NativeSortLoop14
