module

public import RegexRel.SourceMatch.Trust.NativeClassStep14

/-! The normal error return enters bb75 with the accumulator still in _9.
The drop retires that owner and clears its complete reservation before bb76.
The diagnostic return value and both aggregate projections are untouched. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassAbort14


open NativeFrame14 (Region Stack setCell)
open NativeSetCall14 (Value)
open NativeDomainOwners14 (State)
open NativeLoan14 (Place free)
open NativeNormalize14 (registered read clear footprint)
open NativeSuffix14 (Fence)
open NativeClassCleanup14 (Aggregates)

structure Result where
  state : State
  stack : Stack Value
  locals : Aggregates
  limit : Nat
  next : Nat

/-- The caller has already taken its ordinary jump to bb75. -/
def run (cap : Nat) (f : Region) (w : NativeClassStep14.Machine) : Option Result := do
  let addr ← f.locate cap 9
  let .owned p ← (w.stack addr).value | none
  if p ≠ w.owner then none else
    let r ← registered w.heap.owners p
    let m ← free w.heap.owners p.address p
    return ⟨⟨clear w.heap.bytes p r,m⟩,setCell w.stack addr .vacant,w.locals,w.limit,76⟩

structure Effect (f : Region) (kept : List Place) (w : NativeClassStep14.Machine) (out : Result) : Prop where
  block : out.next = 76
  dropped : out.stack (f.base+9) = .vacant
  frame : ∀ j, j ≠ f.base+9 → out.stack j = w.stack j
  locals : out.locals = w.locals
  vacant : NativeRangeFinish14.vacant f out.locals
  limit : out.limit = w.limit
  gone : NativeHistory14.Gone out.state.owners w.owner
  retired : out.state.owners.atAddress w.owner.address = none
  future : NativeHistory14.Future w.heap.owners out.state.owners
  counter : out.state.owners.nextId = w.heap.owners.nextId
  heap : NativeHeapGuard14.Valid out.state.bytes out.state.owners kept
  fence : Fence out.state.bytes out.state.owners kept w.limit
  cleared : ∃ r, registered w.heap.owners w.owner = some r ∧
    free w.heap.owners w.owner.address w.owner = some out.state.owners ∧
    out.state.bytes = clear w.heap.bytes w.owner r
  memoryFrame : NativeLoan14.PreservesElsewhere w.heap.owners out.state.owners w.owner.address
  allocations : ∀ q, ∀ (_mem : q ∈ kept),
    out.state.owners.atAddress q.address = w.heap.owners.atAddress q.address
  reserved : ∀ q, ∀ (_mem : q ∈ kept), ∀ r, registered w.heap.owners q = some r →
    ∀ j, footprint q r j → out.state.bytes j = w.heap.bytes j
  reads : ∀ q, ∀ (_mem : q ∈ kept),
    read out.state.bytes out.state.owners q = read w.heap.bytes w.heap.owners q

theorem succeeds {cap f kept w old} (valid : NativeClassStep14.Valid cap f kept w old) :
    ∃ out, run cap f w = some out ∧ Effect f kept w out := by
  let p := w.owner
  obtain ⟨r,_,reg,_⟩ := valid.loop.heap.live p (by simp [p])
  obtain ⟨a,owned,unborrowed⟩ := valid.loop.owner
  let m := NativeLoan14.store w.heap.owners p.address none
  let bytes := clear w.heap.bytes p r
  let out : Result := ⟨⟨bytes,m⟩,setCell w.stack (f.base+9) .vacant,w.locals,w.limit,76⟩
  have slots := valid.loop.idle.slots
  have located := NativeFrame14.locate_of_within valid.loop.idle.fits (show 9 < f.slots by omega)
  have freed : free w.heap.owners p.address p = some m := by
    simp [free,p,m,owned,unborrowed]
  obtain ⟨_,retired,counter,frame⟩ := NativeLoan14.free_spec freed
  have ran : run cap f w = some out := by
    simp [run,located,valid.loop.idle.owner,NativeFrame14.Cell.value,reg,freed,p,out,bytes]
  have sep (q : Place) (mem : q ∈ kept) (s : NativeSet14.Region)
      (qr : registered w.heap.owners q = some s) : NativeNormalize14.separate p q r s :=
    valid.loop.heap.separated p (by simp [p]) q (List.mem_cons_of_mem _ mem)
      (fun same => valid.loop.distinct (show p ∈ kept from same.symm ▸ mem)) r s reg qr
  have allocations (q : Place) (mem : q ∈ kept) :
      m.atAddress q.address = w.heap.owners.atAddress q.address := by
    obtain ⟨s,_,qr,_⟩ := valid.loop.heap.live q (List.mem_cons_of_mem _ mem)
    exact frame q.address (NativeNormalize14.separate_headers (sep q mem s qr))
  have regions (q : Place) (mem : q ∈ kept) :
      registered m q = registered w.heap.owners q :=
    NativeHeapGuard14.registered_frame (allocations q mem)
  have reserved (q : Place) (mem : q ∈ kept) (s : NativeSet14.Region)
      (qr : registered w.heap.owners q = some s) (j : Nat) (hit : footprint q s j) :
      bytes j = w.heap.bytes j := by
    have off := NativeHeapGuard14.footprint_disjoint
      (NativeHeapGuard14.separate_symm (sep q mem s qr)) hit
    simp [bytes,clear,off]
  have heap := NativeHeapGuard14.preserve
    (NativeClassEntry14.restrict valid.loop.heap (fun q mem => List.mem_cons_of_mem _ mem))
    (NativeRegistry14.free_valid valid.loop.heap.registry freed) regions reserved
  have fence : Fence bytes m kept w.limit := by
    have h := (valid.fence.bounds p (by simp [p]) r reg).1
    refine ⟨?_,?_,?_⟩
    · intro j high
      rw [frame j (by omega)]
      exact valid.fence.memory j high
    · intro j high
      have off := valid.fence.outside p (by simp [p]) r reg high
      simp [bytes,clear,off,valid.fence.bytes j high]
    · intro q mem s qr
      exact valid.fence.bounds q (List.mem_cons_of_mem _ mem) s ((regions q mem).symm.trans qr)
  have reads (q : Place) (mem : q ∈ kept) :
      read bytes m q = read w.heap.bytes w.heap.owners q := by
    obtain ⟨s,_,qr,decoded⟩ := valid.loop.heap.live q (List.mem_cons_of_mem _ mem)
    have keptRead := NativeHeapGuard14.read_frame decoded (reserved q mem s qr)
    simp [NativeNormalize14.read,regions q mem,qr,decoded,keptRead]
  exact ⟨out,ran,⟨rfl,by simp [out,setCell],fun j away => by simp [out,setCell,away],
    rfl,valid.vacant,rfl,NativeHistory14.free_gone valid.loop.heap.registry freed,retired,
    NativeHistory14.freed freed,counter,heap,fence,⟨r,reg,freed,rfl⟩,frame,allocations,reserved,reads⟩⟩

theorem Effect.cleared_bytes {f kept w out} (done : Effect f kept w out) :
    ∃ r, registered w.heap.owners w.owner = some r ∧
      (∀ j, footprint w.owner r j → out.state.bytes j = none) ∧
      ∀ j, ¬ footprint w.owner r j → out.state.bytes j = w.heap.bytes j := by
  obtain ⟨r,reg,_,bytes⟩ := done.cleared
  exact ⟨r,reg,fun j inside => by simp [bytes,clear,inside],
    fun j outside => by simp [bytes,clear,outside]⟩

theorem Effect.kept_shared {f kept w out} (done : Effect f kept w out)
    {ptr : NativeLoan14.Pointer} (member : ptr.place ∈ kept)
    (live : NativeFrameGuard14.LiveShared w.heap.owners ptr) :
    NativeSharedState14.readShared out.state.bytes out.state.owners ptr =
      NativeSharedState14.readShared w.heap.bytes w.heap.owners ptr := by
  have now := live.memory (done.allocations ptr.place member)
  rw [NativeSharedState14.readShared_eq now,NativeSharedState14.readShared_eq live]
  exact done.reads ptr.place member

def rows : List (Nat × String) :=
  [(57513,"    bb14: {"),
   (57514,"        _0 = Result::<Expr, FrontendError>::Err(move _11);"),
   (57515,"        goto -> bb75;"),
   (57826,"    bb75: {"),
   (57827,"        drop(_9) -> [return: bb76, unwind unreachable];"),
   (57830,"    bb76: {"),
   (57831,"        return;")]

def checked (image : List String) : Bool :=
  rows.all fun (line,row) => image[line-1]? == some row

structure Image (raw : ByteArray) (manifest : String) where
  update : NativeClassUpdate14.Input raw manifest
  bound : checked (update.calls.raw.capture.image.splitOn "\n") = true

def check (update : NativeClassUpdate14.Input raw manifest) : Option (Image raw manifest) :=
  if h : checked (update.calls.raw.capture.image.splitOn "\n") then some ⟨update,h⟩ else none

theorem Image.lines (im : Image raw manifest) :
    ∀ row, ∀ (_mem : row ∈ rows),
      (im.update.calls.raw.capture.image.splitOn "\n")[row.1-1]? = some row.2 := by
  intro row mem
  exact eq_of_beq (List.all_eq_true.mp im.bound row mem)

theorem Image.execution (im : Image raw manifest) {cap f kept w old} (valid : NativeClassStep14.Valid cap f kept w old) :
    ∃ out, run cap f w = some out ∧ Effect f kept w out ∧
      ∀ row, ∀ (_mem : row ∈ rows),
        (im.update.calls.raw.capture.image.splitOn "\n")[row.1-1]? = some row.2 := by
  obtain ⟨out,ran,effect⟩ := succeeds valid
  exact ⟨out,ran,effect,im.lines⟩

end RegexRel.SourceMatch.Trust.NativeClassAbort14
