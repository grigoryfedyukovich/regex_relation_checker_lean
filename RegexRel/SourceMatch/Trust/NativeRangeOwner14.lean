module

public import RegexRel.SourceMatch.Trust.NativeDomainOwners14
public import RegexRel.SourceMatch.Trust.NativeHeapGuard14
public import RegexRel.SourceMatch.Trust.NativeHistory14
public import RegexRel.SourceMatch.Trust.NativeSharedState14
public import RegexRel.SourceMatch.Trust.NativeSortLoop14

/-! The range call writes the moved Interval into its fresh boxed payload.
The Vec on that storage is consumed by the byte-addressed normalizer.
Both places are allocated in the caller's existing registry. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeRangeOwner14

open NativeDomainOwners14 (State Storage reserve apartFrom)
open NativeLoan14 (Place Pointer)
open NativeNormalize14 (registered view footprint)
open NativeFrame14 (Stack setCell)
open MirInterval14 (Value)
open MirIntervalBytes14 (Heap)
open MirNormalization14 (WordInterval project)
open MirCharsetConstruct14 (endpoints)

structure StoragePair where
  scratch : Storage
  dest : Storage

def caller : NativeFrame14.Region := ⟨0,8⟩
def callee : NativeFrame14.Region := ⟨8,5⟩
def capacity : Nat := 13

def entry (lo hi : Scalar) : Stack Value :=
  setCell (setCell (fun _ => .vacant) 1 (.initialized (.scalar lo))) 2 (.initialized (.scalar hi))

theorem entry_ready (lo hi : Scalar) :
    NativeIntervalCall14.Ready capacity caller callee (entry lo hi) lo hi := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro k _
  change entry lo hi (8+k) = .vacant
  simp [entry,setCell,show 8+k ≠ 2 by omega,show 8+k ≠ 1 by omega]

inductive Outcome where
  | returned (state : State) (result : Place)
  | panicked (stack : Stack Value) (trace : List Nat)

/-- The normal continuation receives the actual stack returned by the
    interval call. Its box owner is determined by the scratch place. -/
def build (s : State) (layout : StoragePair) (kept : List Place)
    (stack : Stack Value) : Option (State × Place) := do
  if h : layout.scratch.data < 2^64 ∧ 0 < s.owners.nextId ∧ layout.scratch.capacity = 1 then
    let (src,one) ← reserve s layout.scratch
    let (dst,two) ← reserve one layout.dest
    if kept.all (fun p => apartFrom two p src && apartFrom two p dst) then
      let address : MirBox14.Usize := ⟨layout.scratch.data,h.1⟩
      let packed ← IntervalPack14.packReturned capacity caller stack s.bytes
        (MirBox14.fresh (src.id-1) address)
      let array ← NativeConstruct14.finishHeader s.bytes packed.heap
        (NativeConstruct14.allocation (src.id-1) address) (view src)
      let (bytes,owners) ← NativeSortLoop14.run array two.owners src dst
      return (⟨bytes,owners⟩,dst)
    else none
  else none

def run (s : State) (layout : StoragePair) (kept : List Place)
    (lo hi : Scalar) : Option Outcome := do
  let (status,stack,trace) ← NativeIntervalCall14.fromInterval capacity caller callee (entry lo hi)
  match status with
  | .panicked => return .panicked stack trace
  | .returned =>
    let (after,result) ← build s layout kept stack
    return .returned after result

theorem reversed {s layout kept lo hi} (order : hi.val < lo.val) :
    run s layout kept lo hi =
      some (.panicked (NativeIntervalCall14.panicState caller callee (entry lo hi) lo hi) [0,1]) := by
  simp [run, NativeIntervalCall14.fromInterval_exact (entry_ready lo hi), Nat.not_le_of_gt order]

theorem built {s layout kept lo hi after dst}
    (ran : run s layout kept lo hi = some (.returned after dst)) :
    lo.val ≤ hi.val ∧
      build s layout kept (NativeIntervalCall14.returnState caller callee (entry lo hi) lo hi) =
        some (after,dst) := by
  have order : lo.val ≤ hi.val := by
    by_contra no
    rw [reversed (Nat.lt_of_not_ge no)] at ran
    cases Option.some.inj ran
  simp only [run,NativeIntervalCall14.fromInterval_exact (entry_ready lo hi),ite_eq_left order] at ran
  change (build s layout kept (NativeIntervalCall14.returnState caller callee (entry lo hi) lo hi)).bind
    (fun pair => some (Outcome.returned pair.1 pair.2)) = _ at ran
  obtain ⟨⟨state,p⟩,done,eq⟩ := Option.bind_eq_some_iff.mp ran
  cases eq
  exact ⟨order,done⟩

private theorem reserve_alloc {s t p after} (ran : reserve s t = some (p,after)) :
    NativeLoan14.allocate s.owners t.header (t.region s) = some (p,after.owners) := by
  unfold reserve at ran
  split at ran
  · contradiction
  · simp only [Pure.pure,Bind.bind] at ran
    obtain ⟨⟨q,m⟩,allocated,eq⟩ := Option.bind_eq_some_iff.mp ran
    cases eq
    exact allocated

private structure Trace (s : State) (layout : StoragePair) (kept : List Place)
    (stack : Stack Value) (after : State) (dst : Place) where
  src : Place
  one : State
  two : State
  address : MirBox14.Usize
  width : address.val = layout.scratch.data
  positive : 0 < s.owners.nextId
  size : layout.scratch.capacity = 1
  scratch : reserve s layout.scratch = some (src,one)
  dest : reserve one layout.dest = some (dst,two)
  keeps : kept.all (fun p => apartFrom two p src && apartFrom two p dst) = true
  packed : IntervalPack14.Packed
  pack : IntervalPack14.packReturned capacity caller stack s.bytes
    (MirBox14.fresh (src.id-1) address) = some packed
  array : Heap
  header : NativeConstruct14.finishHeader s.bytes packed.heap
    (NativeConstruct14.allocation (src.id-1) address) (view src) = some array
  sort : NativeSortLoop14.run array two.owners src dst = some (after.bytes,after.owners)

private theorem build_trace {s layout kept stack after dst}
    (ran : build s layout kept stack = some (after,dst)) : Nonempty (Trace s layout kept stack after dst) := by
  unfold build at ran
  split at ran
  · rename_i h
    obtain ⟨⟨src,one⟩,r1,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨out,two⟩,r2,ran⟩ := Option.bind_eq_some_iff.mp ran
    dsimp only at ran
    split at ran
    · rename_i sep
      obtain ⟨packed,pack,ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨array,header,ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨bytes,owners⟩,sort,ran⟩ := Option.bind_eq_some_iff.mp ran
      cases ran
      exact ⟨⟨src,one,two,⟨_,h.1⟩,rfl,h.2.1,h.2.2,r1,r2,sep,packed,pack,array,header,sort⟩⟩
    · contradiction
  · contradiction

private theorem Trace.regions {s layout kept stack after dst}
    (h : Trace s layout kept stack after dst) :
    registered h.two.owners h.src = some (layout.scratch.region s) ∧
      registered h.two.owners dst = some (layout.dest.region h.one) := by
  obtain ⟨_,_,src,live,_⟩ := NativeDomainOwners14.reserve_spec h.scratch
  obtain ⟨_,_,dest,_,other⟩ := NativeDomainOwners14.reserve_spec h.dest
  exact ⟨(NativeHeapGuard14.registered_frame (other h.src.address live)).trans src,dest⟩

private theorem Trace.keeps_region {s layout kept stack after dst}
    (h : Trace s layout kept stack after dst) {p : Place} (member : p ∈ kept) :
    ∃ r, registered s.owners p = some r ∧
      after.owners.atAddress p.address = s.owners.atAddress p.address ∧
      NativeDomain14.apart ⟨r,view p⟩ ⟨layout.scratch.region s,view h.src⟩ ∧
      NativeDomain14.apart ⟨r,view p⟩ ⟨layout.dest.region h.one,view dst⟩ := by
  have together := List.all_eq_true.mp h.keeps p member
  simp only [Bool.and_eq_true] at together
  obtain ⟨left,src,sp,ss,source⟩ := NativeDomainOwners14.apartFrom_spec together.1
  obtain ⟨right,dest,rp,sd,destination⟩ := NativeDomainOwners14.apartFrom_spec together.2
  rw [sp] at rp
  cases rp
  obtain ⟨r,reg,rfl⟩ := NativeDomainOwners14.registered_slot sp
  obtain ⟨sr,sourceReg,rfl⟩ := NativeDomainOwners14.registered_slot ss
  obtain ⟨dr,destReg,rfl⟩ := NativeDomainOwners14.registered_slot sd
  rw [h.regions.1] at sourceReg
  rw [h.regions.2] at destReg
  cases sourceReg
  cases destReg
  have ds := NativeDomainOwners14.apart_address source
  have dd := NativeDomainOwners14.apart_address destination
  have p1 := (NativeLoan14.allocate_spec (reserve_alloc h.scratch)).2.2.2.2 p.address
    (by rwa [(NativeDomainOwners14.reserve_spec h.scratch).2.1] at ds)
  have p2 := (NativeLoan14.allocate_spec (reserve_alloc h.dest)).2.2.2.2 p.address
    (by rwa [(NativeDomainOwners14.reserve_spec h.dest).2.1] at dd)
  have same := p2.trans p1
  refine ⟨r,(NativeHeapGuard14.registered_frame same).symm.trans reg,?_,source,destination⟩
  rw [NativeSortLoop14.ownership_effects h.sort]
  exact (NativeLoan14.store_elsewhere _ _ _ _ ds).trans same

theorem kept_slot {s layout kept lo hi after result}
    (ran : run s layout kept lo hi = some (.returned after result))
    {p : Place} (member : p ∈ kept) :
    after.owners.atAddress p.address = s.owners.atAddress p.address := by
  obtain ⟨h⟩ := build_trace (built ran).2
  obtain ⟨_,_,same,_,_⟩ := h.keeps_region member
  exact same

private theorem scratch_region {s t src one address}
    (reserved : reserve s t = some (src,one))
    (positive : 0 < s.owners.nextId) (size : t.capacity = 1)
    (data : address.val = t.data) :
    NativeConstruct14.allocation (src.id-1) address = t.region s := by
  have key := congrArg Place.id (NativeDomainOwners14.reserve_spec reserved).2.1
  have id : src.id-1+1 = s.owners.nextId := by
    change src.id = s.owners.nextId at key
    omega
  simp [NativeConstruct14.allocation,Storage.region,id,data,size]

private theorem Trace.installed {s layout kept lo hi after dst}
    (h : Trace s layout kept
      (NativeIntervalCall14.returnState caller callee (entry lo hi) lo hi) after dst)
    (ordered : lo.val ≤ hi.val) :
    let sr := layout.scratch.region s
    let item := endpoints lo hi
    NativeConstruct14.rangeInput capacity caller callee (entry lo hi) s.bytes (h.src.id-1)
      h.address (view h.src) = some h.array ∧
    h.array = NativeSet14.install s.bytes sr (view h.src) [item] ∧
    NativeSet14.read h.array sr (view h.src) = some [item] ∧
    NativeSet14.Ready s.bytes sr (view h.src) 1 := by
  dsimp only
  have packed : IntervalPack14.range capacity caller callee (entry lo hi) s.bytes
      (h.src.id-1) h.address = some (.packed h.packed [0,2]) := by
    simp [IntervalPack14.range,NativeIntervalCall14.fromInterval_exact (entry_ready lo hi),
      ordered,h.pack]
  have alloc : IntervalPack14.AllocationReady s.bytes (h.src.id-1) h.address := by
    by_contra failed
    rw [IntervalPack14.range_pack_refused (entry_ready lo hi) ordered failed] at packed
    contradiction
  have raw := IntervalPack14.range_exact (entry_ready lo hi) alloc
  dsimp only at raw
  rw [ite_eq_left ordered,packed] at raw
  have payload : h.packed.heap = MirIntervalBytes14.writeInterval s.bytes h.address.val
      (endpoints lo hi) :=
    congrArg IntervalPack14.Packed.heap (IntervalPack14.Outcome.packed.inj (Option.some.inj raw)).1
  have region := scratch_region h.scratch h.positive h.size h.width
  have input : NativeConstruct14.rangeInput capacity caller callee (entry lo hi) s.bytes
      (h.src.id-1) h.address (view h.src) = some h.array := by
    simp [NativeConstruct14.rangeInput,packed,h.header]
  have header := h.header
  rw [region,payload,h.width] at header
  unfold NativeConstruct14.finishHeader at header
  split at header
  · rename_i ready
    have equal : h.array =
        NativeSet14.install s.bytes (layout.scratch.region s) (view h.src) [endpoints lo hi] :=
      (Option.some.inj header).symm
    exact ⟨input,equal,equal.symm ▸ NativeSet14.read_install ready,ready⟩
  · contradiction

/-- The successful call consumes the Vec sealed by the checked range
    constructor, using the two reservations from the incoming state. -/
theorem pipeline {s layout kept lo hi after dst}
    (ran : run s layout kept lo hi = some (.returned after dst)) :
    ∃ (src : Place) (one two : State) (address : MirBox14.Usize) (array : Heap),
      reserve s layout.scratch = some (src,one) ∧
      reserve one layout.dest = some (dst,two) ∧
      address.val = layout.scratch.data ∧
      NativeConstruct14.rangeInput capacity caller callee (entry lo hi) s.bytes (src.id-1)
        address (view src) = some array ∧
      NativeSortLoop14.run array two.owners src dst = some (after.bytes,after.owners) := by
  obtain ⟨ordered,done⟩ := built ran
  obtain ⟨h⟩ := build_trace done
  exact ⟨h.src,h.one,h.two,h.address,h.array,h.scratch,h.dest,h.width,
    (h.installed ordered).1,h.sort⟩

private theorem Trace.byte_frame {s layout kept lo hi after dst}
    (h : Trace s layout kept
      (NativeIntervalCall14.returnState caller callee (entry lo hi) lo hi) after dst)
    (ordered : lo.val ≤ hi.val) :
    ∀ q, ¬ footprint h.src (layout.scratch.region s) q →
      ¬ footprint dst (layout.dest.region h.one) q → after.bytes q = s.bytes q := by
  intro q source dest
  rw [(NativeSortLoop14.byte_effects h.sort h.regions.1 h.regions.2).2 q source dest,
    (h.installed ordered).2.1]
  exact NativeHeapGuard14.publish_frame
    (NativeSet14.publish_exact (xs := [endpoints lo hi]) (h.installed ordered).2.2.2) source

private theorem Trace.kept_bytes {s layout kept lo hi after dst}
    (h : Trace s layout kept
      (NativeIntervalCall14.returnState caller callee (entry lo hi) lo hi) after dst)
    (ordered : lo.val ≤ hi.val) {p r} (member : p ∈ kept) (reg : registered s.owners p = some r) :
    ∀ q, footprint p r q → after.bytes q = s.bytes q := by
  obtain ⟨_,old,_,source,dest⟩ := h.keeps_region member
  rw [reg] at old
  cases old
  exact fun q hit => h.byte_frame ordered q
    (NativeDomainOwners14.apart_footprint source hit)
    (NativeDomainOwners14.apart_footprint dest hit)

theorem kept_read {s layout kept lo hi after result}
    (ran : run s layout kept lo hi = some (.returned after result))
    {p : Place} (member : p ∈ kept) :
    after.read p = s.read p := by
  obtain ⟨ordered,done⟩ := built ran
  obtain ⟨h⟩ := build_trace done
  obtain ⟨_,reg,same,_,_⟩ := h.keeps_region member
  exact NativeDomainOwners14.read_frame reg same.symm (h.kept_bytes ordered member reg)

private theorem Trace.freed {s layout kept stack after dst}
    (h : Trace s layout kept stack after dst) :
    NativeLoan14.free h.two.owners h.src.address h.src = some after.owners := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,freed,_⟩ := NativeSortLoop14.run_spec h.sort
  exact freed

theorem future {s layout kept lo hi after result}
    (ran : run s layout kept lo hi = some (.returned after result)) :
    NativeHistory14.Future s.owners after.owners := by
  obtain ⟨h⟩ := build_trace (built ran).2
  exact (NativeHistory14.allocated (reserve_alloc h.scratch)).trans
    ((NativeHistory14.allocated (reserve_alloc h.dest)).trans (NativeHistory14.freed h.freed))

private theorem Trace.destination {s layout kept stack after dst}
    (h : Trace s layout kept stack after dst) :
    NativeLoan14.locate after.owners dst.address dst =
      some ⟨h.one.owners.nextId,0,0,some (layout.dest.region h.one),[]⟩ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,separate,_,_,_,_,_,_⟩ := NativeSortLoop14.run_spec h.sort
  obtain ⟨_,_,_,other⟩ := NativeLoan14.free_spec h.freed
  have frame := other dst.address (NativeNormalize14.separate_headers separate)
  simpa only [NativeLoan14.locate,frame] using NativeHeapGuard14.allocate_locate (reserve_alloc h.dest)

theorem destination {s layout kept lo hi after result}
    (ran : run s layout kept lo hi = some (.returned after result)) :
    ∃ r, NativeLoan14.locate after.owners result.address result =
      some ⟨result.id,0,0,some r,[]⟩ ∧ result.address = layout.dest.header ∧
      result.id = s.owners.nextId+1 := by
  obtain ⟨h⟩ := build_trace (built ran).2
  have place := (NativeDomainOwners14.reserve_spec h.dest).2.1
  have next := (NativeLoan14.allocate_spec (reserve_alloc h.scratch)).2.2.2.1
  exact ⟨layout.dest.region h.one,by simpa only [place] using h.destination,
    congrArg Place.address place,(congrArg Place.id place).trans next⟩

private theorem Trace.output {s layout kept lo hi after dst}
    (h : Trace s layout kept
      (NativeIntervalCall14.returnState caller callee (entry lo hi) lo hi) after dst)
    (ordered : lo.val ≤ hi.val) :
    NativeNormalize14.read after.bytes after.owners dst = some [endpoints lo hi] := by
  obtain ⟨items,source,output⟩ := NativeSortLoop14.output_words h.sort
  simp [NativeNormalize14.read,h.regions.1,(h.installed ordered).2.2.1] at source
  subst items
  simpa [NativeSortLoop14.normalized,MirNormalizationEntry14.sorted,MirNormalization14.pushValue] using output

theorem returned_value {s layout kept lo hi after result}
    (ran : run s layout kept lo hi = some (.returned after result)) :
    after.read result = some (RustCharsetPrimitives.range lo hi) ∧
    RustIntervals.Normalized (RustCharsetPrimitives.range lo hi) := by
  obtain ⟨ordered,done⟩ := built ran
  obtain ⟨h⟩ := build_trace done
  exact ⟨by simp [State.read_words,h.output ordered,RustCharsetPrimitives.range,
    RustCharsetNormalize.normalizeIntervals,RustCharsetNormalize.sortIntervals,
    RustCharsetNormalize.pushMerged,endpoints,project,MirInterval14.scalarWord],
    (RustCharsetPrimitives.ordered_range lo hi ordered).1⟩

theorem retired {s layout kept lo hi after dst}
    (ran : run s layout kept lo hi = some (.returned after dst)) :
    ∃ src, src.address = layout.scratch.header ∧ src.id = s.owners.nextId ∧
      NativeDomainOwners14.Cleared after src (layout.scratch.region s) := by
  obtain ⟨h⟩ := build_trace (built ran).2
  have place := (NativeDomainOwners14.reserve_spec h.scratch).2.1
  exact ⟨h.src,congrArg Place.address place,congrArg Place.id place,
    (NativeLoan14.free_spec h.freed).2.1,(NativeSortLoop14.byte_effects h.sort h.regions.1 h.regions.2).1⟩

private theorem read_bytes_eq {s t : State} {p r}
    (agrees : ∀ q, footprint p r q → t.bytes q = s.bytes q) :
    NativeSet14.read t.bytes r (view p) = NativeSet14.read s.bytes r (view p) := by
  have headers : VecHeader14.read t.bytes p.address =
      VecHeader14.read s.bytes p.address := by
    unfold VecHeader14.read
    rw [VecPayload14.read_bytes_congr _ _ _ _ (fun q lo hi => agrees q (Or.inl ⟨lo,hi⟩))]
  unfold NativeSet14.read
  split
  · change (VecHeader14.read t.bytes p.address).bind _ =
      (VecHeader14.read s.bytes p.address).bind _
    rw [headers]
    cases decoded : VecHeader14.read s.bytes p.address with
    | none => rfl
    | some v =>
      simp only [Option.bind_some]
      split
      · rename_i descriptor
        have bound := (VecHeader14.read_valid _ _ _ decoded).2.2.2.1
        rw [descriptor] at bound
        change v.len ≤ r.capacity at bound
        apply VecPayload14.read_congr
        intro q lo hi
        exact agrees q (Or.inr ⟨lo,by omega⟩)
      · rfl
  · rfl

theorem kept_shared {s layout kept lo hi after dst ptr}
    (ran : run s layout kept lo hi = some (.returned after dst))
    (member : ptr.place ∈ kept) (live : NativeFrameGuard14.LiveShared s.owners ptr) :
    NativeFrameGuard14.LiveShared after.owners ptr ∧
      NativeSharedState14.readShared after.bytes after.owners ptr =
        NativeSharedState14.readShared s.bytes s.owners ptr := by
  obtain ⟨order,built⟩ := built ran
  obtain ⟨h⟩ := build_trace built
  obtain ⟨r,reg,same,_,_⟩ := h.keeps_region member
  have later := live.memory same
  refine ⟨later,?_⟩
  rw [NativeSharedState14.readShared_eq later, NativeSharedState14.readShared_eq live]
  have regAfter := (NativeHeapGuard14.registered_frame same).trans reg
  simp [NativeNormalize14.read,reg,regAfter, read_bytes_eq (h.kept_bytes order member reg)]

theorem heap {s layout kept lo hi after dst}
    (incoming : NativeHeapGuard14.Valid s.bytes s.owners kept)
    (ran : run s layout kept lo hi = some (.returned after dst)) :
    NativeHeapGuard14.Valid after.bytes after.owners (dst :: kept) := by
  obtain ⟨ordered,built⟩ := built ran
  obtain ⟨h⟩ := build_trace built
  let dr := layout.dest.region h.one
  have destReg : registered after.owners dst = some dr := by
    simp [registered,h.destination,dr]
  have destRead : NativeSet14.read after.bytes dr (view dst) = some [endpoints lo hi] := by
    simpa [NativeNormalize14.read,destReg] using h.output ordered
  have registry := NativeRegistry14.free_valid
      (NativeRegistry14.allocate_valid
        (NativeRegistry14.allocate_valid incoming.registry (reserve_alloc h.scratch))
        (reserve_alloc h.dest)) h.freed
  have regions (p : Place) (member : p ∈ kept) :
      registered after.owners p = registered s.owners p :=
    NativeHeapGuard14.registered_frame (kept_slot ran member)
  have old := NativeHeapGuard14.preserve incoming registry regions
    (fun p member r reg => h.kept_bytes ordered member reg)
  have separate (p : Place) (member : p ∈ kept) (r : NativeSet14.Region)
      (reg : registered after.owners p = some r) :
      NativeNormalize14.separate p dst r dr := by
    obtain ⟨prior,before,_,_,apart⟩ := h.keeps_region member
    have same : prior = r := Option.some.inj (before.symm.trans ((regions p member).symm.trans reg))
    subst prior
    obtain ⟨actual,items,actualReg,decoded⟩ := old.live p member
    rw [reg] at actualReg
    cases actualReg
    have pId : r.owner = p.id := (NativeSet14.read_spec decoded).1.2.1
    have dId : dr.owner = dst.id := (NativeSet14.read_spec destRead).1.2.1
    exact ⟨by rw [← pId,← dId]; exact apart.1,apart.2⟩
  refine ⟨registry,?_,?_⟩
  · intro p member
    rcases List.mem_cons.mp member with rfl | prior
    · exact ⟨dr,[endpoints lo hi],destReg,destRead⟩
    · exact old.live p prior
  · intro p pm q qm diff r t rp qt
    rcases List.mem_cons.mp pm with rfl | prior
    · have qm' := (List.mem_cons.mp qm).resolve_left (Ne.symm diff)
      have eq : r = dr := Option.some.inj (rp.symm.trans destReg)
      subst r
      exact NativeHeapGuard14.separate_symm (separate q qm' t qt)
    · rcases List.mem_cons.mp qm with rfl | other
      · have eq : t = dr := Option.some.inj (qt.symm.trans destReg)
        subst t
        exact separate p prior r rp
      · exact old.separated p prior q other diff r t rp qt

abbrev Image := MirCharsetAdmission14.Image
def load := MirCharsetAdmission14.load

theorem Image.returned_execution {rows} (image : Image rows)
    {s layout kept lo hi after dst}
    (ran : run s layout kept lo hi = some (.returned after dst)) :
    MirCursorAdmission14.BoundTemplate rows MirCharsetAdmission14.rangeBody ∧
    MirCursorAdmission14.BoundTemplate rows MirNormalizationAdmission14.normalizer ∧
    MirCursorAdmission14.BoundTemplate rows MirNormalizationAdmission14.key ∧
    after.read dst = RustCharsetPrimitives.checkedRange lo hi := by
  have order := (built ran).1
  exact ⟨image.bound _ (by simp [MirCharsetAdmission14.templates]),
    image.normalizer.bound _ (by simp [MirNormalizationAdmission14.templates]),
    image.normalizer.bound _ (by simp [MirNormalizationAdmission14.templates]),
    by simpa [RustCharsetPrimitives.checkedRange,order] using (returned_value ran).1⟩

theorem Image.panic_execution {rows} (image : Image rows) {s layout kept lo hi}
    (order : hi.val < lo.val) :
    MirCursorAdmission14.BoundTemplate rows MirCharsetAdmission14.rangeBody ∧
    run s layout kept lo hi =
      some (.panicked (NativeIntervalCall14.panicState caller callee (entry lo hi) lo hi) [0,1]) ∧
    RustCharsetPrimitives.checkedRange lo hi = none :=
  ⟨image.bound _ (by simp [MirCharsetAdmission14.templates]),reversed order,
    RustCharsetPrimitives.range_refuses_reversed lo hi order⟩

/-- The fresh reservations and readiness conditions are sufficient for the
    ordered MIR path to return. -/
theorem succeeds {s layout kept lo hi src one dst two}
    (ordered : lo.val ≤ hi.val)
    (positive : 0 < s.owners.nextId) (size : layout.scratch.capacity = 1)
    (scratch : reserve s layout.scratch = some (src,one))
    (dest : reserve one layout.dest = some (dst,two))
    (protect : kept.all (fun p => apartFrom two p src && apartFrom two p dst) = true)
    (apart : NativeNormalize14.separate src dst (layout.scratch.region s) (layout.dest.region one))
    (sourceReady : NativeSet14.Ready s.bytes (layout.scratch.region s) (view src) 1)
    (destReady : NativeSet14.Ready s.bytes (layout.dest.region one) (view dst) 1) :
    ∃ after, run s layout kept lo hi = some (.returned after dst) := by
  have ⟨_,_,_,_,legal,_,vacant⟩ := sourceReady
  obtain ⟨_,nonzero,aligned,_,hdata,bound⟩ := legal
  change layout.scratch.data < 2^64 at hdata
  change layout.scratch.data + 8*layout.scratch.capacity ≤ 2^64 at bound
  rw [size] at bound
  let address : MirBox14.Usize := ⟨layout.scratch.data,hdata⟩
  have box : IntervalPack14.AllocationReady s.bytes (src.id-1) address := by
    refine ⟨?_,bound,?_⟩
    · change 0 < layout.scratch.data at nonzero
      change layout.scratch.data % 4 = 0 at aligned
      have mask : layout.scratch.data &&& 3 = 0 := by
        simpa using (Nat.and_two_pow_sub_one_eq_mod layout.scratch.data 2).trans aligned
      simp [MirBox14.admissible,MirBox14.aligned,MirBox14.nonnull,
        MirIntervalBytes14.layout,MirBox14.pointer,MirBox14.fresh,address,mask,Nat.ne_of_gt nonzero]
    · exact vacant
  have registeredSrc : NativeLoan14.locate two.owners src.address src =
      some ⟨s.owners.nextId,0,0,some (layout.scratch.region s),[]⟩ := by
    have frame := (NativeDomainOwners14.reserve_spec dest).2.2.2.2 src.address
      (NativeDomainOwners14.reserve_spec scratch).2.2.2.1
    simpa only [NativeLoan14.locate,frame] using NativeHeapGuard14.allocate_locate (reserve_alloc scratch)
  have registeredDst := NativeHeapGuard14.allocate_locate (reserve_alloc dest)
  let array := NativeSet14.install s.bytes (layout.scratch.region s) (view src) [endpoints lo hi]
  have input : NativeSet14.read array (layout.scratch.region s) (view src) =
      some [endpoints lo hi] := NativeSet14.read_install sourceReady
  have room : NativeSet14.Ready array (layout.dest.region one) (view dst) 1 := by
    apply (NativeSortLoop14.ready_congr ?_).mpr destReady
    intro q hit
    apply NativeHeapGuard14.publish_frame (NativeSet14.publish_exact sourceReady)
    exact NativeHeapGuard14.footprint_disjoint (NativeHeapGuard14.separate_symm apart) hit
  obtain ⟨bytes,owners,ran⟩ := NativeSortLoop14.succeeds registeredSrc registeredDst rfl rfl
    apart rfl rfl input room
  have alloc := scratch_region scratch positive size (address := address) rfl
  have header : NativeConstruct14.finishHeader s.bytes
      (MirIntervalBytes14.writeInterval s.bytes address.val (endpoints lo hi))
      (NativeConstruct14.allocation (src.id-1) address) (view src) = some array := by
    rw [alloc]
    exact ite_eq_left sourceReady
  refine ⟨⟨bytes,owners⟩,?_⟩
  have guard : layout.scratch.data < 2^64 ∧ 0 < s.owners.nextId ∧ layout.scratch.capacity = 1 :=
    ⟨hdata,positive,size⟩
  rw [run, NativeIntervalCall14.fromInterval_exact (entry_ready lo hi), ite_eq_left ordered]
  change (build s layout kept (NativeIntervalCall14.returnState caller callee (entry lo hi) lo hi)).bind
    (fun pair => some (Outcome.returned pair.1 pair.2)) = _
  rw [build, dite_eq_left guard]
  simp only [scratch,dest,Bind.bind,Option.bind_some,protect,ite_true]
  have packed : IntervalPack14.packReturned capacity caller
      (NativeIntervalCall14.returnState caller callee (entry lo hi) lo hi) s.bytes
      (MirBox14.fresh (src.id-1) address) =
      some ⟨setCell (NativeIntervalCall14.returnState caller callee (entry lo hi) lo hi)
        (caller.base+5) .moved,MirIntervalBytes14.writeInterval s.bytes address.val (endpoints lo hi),
        MirBox14.dead (MirBox14.fresh (src.id-1) address),MirBorrow14.fresh (src.id-1+1) [endpoints lo hi]⟩ := by
    simp [IntervalPack14.packReturned,box.admitted,IntervalPack14.moveReturn_exact (entry_ready lo hi),
      IntervalPack14.packFresh_exact box,endpoints]
  rw [packed]
  change ((NativeConstruct14.finishHeader s.bytes
    (MirIntervalBytes14.writeInterval s.bytes address.val (endpoints lo hi))
    (NativeConstruct14.allocation (src.id-1) address) (view src)).bind
      (fun a => (NativeSortLoop14.run a two.owners src dst).bind
        (fun pair => some ((⟨pair.1,pair.2⟩ : State),dst)))).bind
    (fun pair => some (Outcome.returned pair.1 pair.2)) = _
  rw [header, Option.bind_some, ran]
  rfl

theorem retired_history {s layout kept lo hi after dst}
    (valid : NativeRegistry14.Valid s.owners)
    (ran : run s layout kept lo hi = some (.returned after dst)) :
    ∃ src, src.address = layout.scratch.header ∧ src.id = s.owners.nextId ∧
      NativeHistory14.Gone after.owners src := by
  obtain ⟨h⟩ := build_trace (built ran).2
  have place := (NativeDomainOwners14.reserve_spec h.scratch).2.1
  have registry := NativeRegistry14.allocate_valid
    (NativeRegistry14.allocate_valid valid (reserve_alloc h.scratch)) (reserve_alloc h.dest)
  exact ⟨h.src,congrArg Place.address place,congrArg Place.id place,
    NativeHistory14.free_gone registry h.freed⟩

end RegexRel.SourceMatch.Trust.NativeRangeOwner14
