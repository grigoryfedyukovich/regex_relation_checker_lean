module

public import RegexRel.SourceMatch.Trust.NativeAlphabetHeld14

/-! Transport the alphabet result's physical owner through the parser's
CharSet, ExprKind, Expr and Result locals. The final drop targets the
original accumulator, which is still in local 9. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassReturn14

open NativeLoan14 (Place free)
open NativeFrame14 (Stack Region setCell fetch init)
open NativeDomainOwners14 (State Returned)
open NativeNormalize14 (registered read clear footprint)
open NativeClassEntry14 (Owned)
open NativeSuffix14 (Fence)

inductive Value where
  | flat (v : NativeSetCall14.Value)
  | kind (p : Place)
  | expr (p : Place) (start stop : Nat)
  | ok (p : Place) (start stop : Nat)
  deriving DecidableEq

def lift (s : Stack NativeSetCall14.Value) : Stack Value := fun q =>
  match s q with
  | .vacant => .vacant
  | .moved => .moved
  | .initialized v => .initialized (.flat v)

def transfer (cap : Nat) (f : Region) (s : Stack Value) (src dst : Nat)
    (convert : Value → Option Value) : Option (Stack Value) := do
  let (v, moved) ← fetch cap f (fun _ => false) s (.move src)
  let v' ← convert v
  init cap f moved dst v'

def charSet : Value → Option Value
  | .flat (.owned p) => some (.kind p)
  | _ => none

def expression (start stop : Nat) : Value → Option Value
  | .kind p => some (.expr p start stop)
  | _ => none

def ok : Value → Option Value
  | .expr p lo hi => some (.ok p lo hi)
  | _ => none

structure Result where
  state : State
  stack : Stack Value
  next : Nat

def run (cap : Nat) (f : Region) (caller : Stack NativeSetCall14.Value)
    (start close : Nat) (ret : Returned) : Option Result := do
  if ret.block ≠ 5 then none else pure ()
  let (.owned p,_) ← fetch 10 NativeDomainOwners14.localFrame NativeSetCall14.copyable ret.frame (.move 0)
    | none
  let s ← init cap f (lift caller) 22 (.flat (.owned p))
  let s ← transfer cap f s 22 30 some
  let s ← transfer cap f s 30 29 charSet
  if close+1 ≥ 2^64 then none else pure ()
  let s ← transfer cap f s 29 28 (expression start (close+1))
  let s ← transfer cap f s 28 0 ok
  let (.flat (.owned raw), t) ← fetch cap f (fun _ => false) s (.move 9) | none
  let r ← registered ret.state.owners raw
  let m ← free ret.state.owners raw.address raw
  return ⟨⟨clear ret.state.bytes raw r,m⟩,setCell t (f.base+9) .vacant,76⟩

structure Locals (cap : Nat) (f : Region) (s : Stack NativeSetCall14.Value)
    (raw : Place) : Prop where
  fits : f.within cap
  slots : 31 ≤ f.slots
  rawOwner : s (f.base+9) = .initialized (.owned raw)
  fresh : ∀ (j : Nat) (_member : j ∈ [22,30,29,28,0]), (s (f.base+j)).value = none

def targets : List Nat := [22,30,29,28,0,9]

structure Effect (f : Region) (s : Stack NativeSetCall14.Value) (ret : Returned)
    (raw : Place) (start close : Nat) (kept : List Place) (out : Result) : Prop where
  block : out.next = 76
  result : out.stack (f.base+0) = .initialized (.ok ret.result start (close+1))
  moved : ∀ (j : Nat) (_member : j ∈ [22,30,29,28]), out.stack (f.base+j) = .moved
  dropped : out.stack (f.base+9) = .vacant
  frame : ∀ q, (∀ (j : Nat) (_member : j ∈ targets), q ≠ f.base+j) → out.stack q = lift s q
  gone : NativeHistory14.Gone out.state.owners raw
  future : NativeHistory14.Future ret.state.owners out.state.owners
  counter : out.state.owners.nextId = ret.state.owners.nextId
  heap : NativeHeapGuard14.Valid out.state.bytes out.state.owners (ret.result :: kept)
  allocations : ∀ (q : Place) (_member : q ∈ ret.result :: kept),
    out.state.owners.atAddress q.address = ret.state.owners.atAddress q.address
  cleared : ∃ r, registered ret.state.owners raw = some r ∧
    free ret.state.owners raw.address raw = some out.state.owners ∧
    out.state.bytes = clear ret.state.bytes raw r
  footprints : ∀ (q : Place) (_member : q ∈ ret.result :: kept) (r : NativeSet14.Region),
    registered ret.state.owners q = some r → ∀ j, footprint q r j → out.state.bytes j = ret.state.bytes j
  reads : ∀ (q : Place) (_member : q ∈ ret.result :: kept),
    read out.state.bytes out.state.owners q = read ret.state.bytes ret.state.owners q

private theorem value_lift_empty {s : Stack NativeSetCall14.Value} {q : Nat}
    (empty : (s q).value = none) : (lift s q).value = none := by
  cases h : s q <;> simp_all [lift,NativeFrame14.Cell.value]

private theorem do_transfer {cap f s src dst v w map}
    (fit : f.within cap) (hs : src < f.slots) (hd : dst < f.slots)
    (found : s (f.base+src) = .initialized v) (openSlot : (s (f.base+dst)).value = none)
    (apart : dst ≠ src) (mapped : map v = some w) :
    transfer cap f s src dst map = some
      (setCell (setCell s (f.base+src) .moved) (f.base+dst) (.initialized w)) := by
  have taken : fetch cap f (fun _ : Value => false) s (.move src) =
      some (v,setCell s (f.base+src) .moved) := by
    simp [fetch,NativeFrame14.locate_of_within fit hs,found,NativeFrame14.Cell.value]
  have available : ((setCell s (f.base+src) .moved) (f.base+dst)).value = none := by
    simpa [setCell,apart] using openSlot
  simp [transfer,taken,mapped,init,NativeFrame14.locate_of_within fit hd,available]

theorem succeeds {cap f s ret raw start close kept}
    (locals : Locals cap f s raw)
    (returned : ret.frame 0 = .initialized (.owned ret.result)) (block : ret.block = 5)
    (endpoint : close+1 < 2^64)
    (rawOwned : Owned ret.state.owners raw)
    (valid : NativeHeapGuard14.Valid ret.state.bytes ret.state.owners (raw :: ret.result :: kept))
    (distinct : raw ∉ ret.result :: kept) :
    ∃ out, run cap f s start close ret = some out ∧ Effect f s ret raw start close kept out := by
  have fit := locals.fits
  have slots := locals.slots
  have hslot (j : Nat) (h : j ≤ 30) : j < f.slots := by omega
  let z := f.base
  let a := setCell (lift s) (z+22) (.initialized (.flat (.owned ret.result)))
  let b := setCell (setCell a (z+22) .moved) (z+30) (.initialized (.flat (.owned ret.result)))
  let c := setCell (setCell b (z+30) .moved) (z+29) (.initialized (.kind ret.result))
  let d := setCell (setCell c (z+29) .moved) (z+28) (.initialized (.expr ret.result start (close+1)))
  let e := setCell (setCell d (z+28) .moved) (z+0) (.initialized (.ok ret.result start (close+1)))
  have openSlot (j : Nat) (mem : j ∈ [22,30,29,28,0]) :
      ((lift s) (f.base+j)).value = none :=
    value_lift_empty (locals.fresh j mem)
  have returnMove : fetch 10 NativeDomainOwners14.localFrame NativeSetCall14.copyable ret.frame (.move 0) =
      some (.owned ret.result,setCell ret.frame 0 .moved) := by
    simp [fetch, show NativeDomainOwners14.localFrame.locate 10 0 = some 0 from rfl,
      returned,NativeFrame14.Cell.value]
  have into22 : init cap f (lift s) 22 (.flat (.owned ret.result)) = some a := by
    simp [init,NativeFrame14.locate_of_within fit (hslot 22 (by decide)),openSlot 22 (by simp),a,z]
  have into30 : transfer cap f a 22 30 some = some b := by
    apply do_transfer (v := .flat (.owned ret.result)) fit (hslot 22 (by decide)) (hslot 30 (by decide))
    · simp [a,z,setCell]
    · simpa [a,z,setCell] using openSlot 30 (by simp)
    · decide
    · rfl
  have into29 : transfer cap f b 30 29 charSet = some c := by
    apply do_transfer (v := .flat (.owned ret.result)) fit (hslot 30 (by decide)) (hslot 29 (by decide))
    · simp [b,z,setCell]
    · simpa [b,a,z,setCell] using openSlot 29 (by simp)
    · decide
    · rfl
  have into28 : transfer cap f c 29 28 (expression start (close+1)) = some d := by
    apply do_transfer (v := .kind ret.result) fit (hslot 29 (by decide)) (hslot 28 (by decide))
    · simp [c,z,setCell]
    · simpa [c,b,a,z,setCell] using openSlot 28 (by simp)
    · decide
    · rfl
  have into0 : transfer cap f d 28 0 ok = some e := by
    apply do_transfer (v := .expr ret.result start (close+1)) fit (hslot 28 (by decide)) (hslot 0 (by decide))
    · simp [d,z,setCell]
    · simpa [d,c,b,a,z,setCell] using openSlot 0 (by simp)
    · decide
    · rfl
  have stillOwned : e (f.base+9) = .initialized (.flat (.owned raw)) := by
    simp [e,d,c,b,a,z,setCell,lift,locals.rawOwner]
  have dropMove : fetch cap f (fun _ : Value => false) e (.move 9) =
      some (.flat (.owned raw),setCell e (f.base+9) .moved) := by
    simp [fetch,NativeFrame14.locate_of_within fit (hslot 9 (by decide)),stillOwned,NativeFrame14.Cell.value]
  obtain ⟨r,_,reg,_⟩ := valid.live raw (by simp)
  obtain ⟨rawAllocation,found,vacant⟩ := rawOwned
  let m := NativeLoan14.store ret.state.owners raw.address none
  let bytes := clear ret.state.bytes raw r
  let out : Result := ⟨⟨bytes,m⟩,setCell (setCell e (f.base+9) .moved) (f.base+9) .vacant,76⟩
  have freed : free ret.state.owners raw.address raw = some m := by simp [free,found,vacant,m]
  have ran : run cap f s start close ret = some out := by
    simp [run,block,returnMove,into22,into30,into29,into28,into0,dropMove,reg,freed,
      out,bytes]
    omega
  have registry := NativeRegistry14.free_valid valid.registry freed
  have separated (q : Place) (mem : q ∈ ret.result :: kept) (u : NativeSet14.Region)
      (rg : registered ret.state.owners q = some u) :
      NativeNormalize14.separate raw q r u :=
    valid.separated raw (by simp) q (by simp [mem]) (fun e => distinct (e.symm ▸ mem)) r u reg rg
  have allocations (q : Place) (mem : q ∈ ret.result :: kept) :
      m.atAddress q.address = ret.state.owners.atAddress q.address := by
    obtain ⟨u,_,rg,_⟩ := valid.live q (by simp [mem])
    exact NativeLoan14.store_elsewhere _ _ _ _ (NativeNormalize14.separate_headers (separated q mem u rg))
  have bytesSame (q : Place) (mem : q ∈ ret.result :: kept) (u : NativeSet14.Region)
      (rg : registered ret.state.owners q = some u) (j : Nat) (hit : footprint q u j) :
      bytes j = ret.state.bytes j := by
    have off := NativeHeapGuard14.footprint_disjoint
      (NativeHeapGuard14.separate_symm (separated q mem u rg)) hit
    simp [bytes,clear,off]
  have regions (q : Place) (mem : q ∈ ret.result :: kept) :=
    NativeHeapGuard14.registered_frame (allocations q mem)
  have heap := NativeHeapGuard14.preserve (NativeClassEntry14.restrict valid (by simp_all))
    registry regions bytesSame
  refine ⟨out,ran,rfl,?_,?_,?_,?_,NativeHistory14.free_gone valid.registry freed,
    NativeHistory14.freed freed,rfl,heap,allocations,⟨r,reg,freed,rfl⟩,bytesSame,?_⟩
  · simp [out,e,z,setCell]
  · intro j mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> simp [out,e,d,c,b,a,z,setCell]
  · simp [out,setCell]
  · intro q safe
    simp only [out,e,d,c,b,a,z,setCell]
    have away : ∀ (j : Nat) (_mem : j ∈ targets), q ≠ f.base+j := safe
    have zero : q ≠ f.base := by simpa using away 0 (by decide)
    simp [zero,away 9 (by decide),away 22 (by decide),away 30 (by decide),
      away 29 (by decide),away 28 (by decide)]
  · intro q mem
    obtain ⟨u,words,rg,rd⟩ := valid.live q (by simp [mem])
    have again := NativeHeapGuard14.read_frame rd (bytesSame q mem u rg)
    change read bytes m q = read ret.state.bytes ret.state.owners q
    simp [NativeNormalize14.read,regions q mem,rg,again,rd]

theorem Effect.fence {f s ret raw start close kept out limit}
    (done : Effect f s ret raw start close kept out)
    (fence : Fence ret.state.bytes ret.state.owners (raw :: ret.result :: kept) limit) :
    Fence out.state.bytes out.state.owners (ret.result :: kept) limit := by
  obtain ⟨r,_,freed,bytes⟩ := done.cleared
  obtain ⟨_,vacant,_,others⟩ := NativeLoan14.free_spec freed
  refine ⟨?_,?_,?_⟩
  · intro q high
    by_cases same : q = raw.address
    · subst q
      exact vacant
    · exact (others q same).trans (fence.memory q high)
  · intro q high
    simp [bytes,clear,fence.bytes q high]
  · intro q mem region rg
    have same := NativeHeapGuard14.registered_frame (done.allocations q mem)
    exact fence.bounds q (by simp [mem]) region (same.symm.trans rg)

def rows : List (Nat × String) :=
  [(57550, "        _24 = &_9;"),
   (57553, "        _22 = CharSet::complement(move _24, move _25) -> [return: bb23, unwind unreachable];"),
   (57557, "        _26 = &_9;"),
   (57560, "        _22 = CharSet::clipped(move _26, move _27) -> [return: bb23, unwind unreachable];"),
   (57564, "        _30 = move _22;"),
   (57565, "        _29 = ExprKind::CharSet(move _30);"),
   (57566, "        _33 = AddWithOverflow(copy _14, const 1_usize);"),
   (57567, "        assert(!move (_33.1: bool), \"attempt to compute `{} + {}`, which would overflow\", copy _14, const 1_usize) -> [success: bb24, unwind unreachable];"),
   (57571, "        _32 = move (_33.0: usize);"),
   (57572, "        _31 = Span::new(copy _2, move _32) -> [return: bb25, unwind unreachable];"),
   (57576, "        _28 = Expr::new(move _29, move _31) -> [return: bb26, unwind unreachable];"),
   (57580, "        _0 = Result::<Expr, FrontendError>::Ok(move _28);"),
   (57581, "        goto -> bb75;"),
   (57827, "        drop(_9) -> [return: bb76, unwind unreachable];"),
   (57831, "        return;")]

def checked (image : List String) : Bool :=
  rows.all fun (line,row) => image[line-1]? == some row

structure Image (raw : ByteArray) (manifest : String) where
  update : NativeClassUpdate14.Input raw manifest
  bound : checked (update.calls.raw.capture.image.splitOn "\n") = true

def check (update : NativeClassUpdate14.Input raw manifest) : Option (Image raw manifest) :=
  if h : checked (update.calls.raw.capture.image.splitOn "\n") then some ⟨update,h⟩ else none

theorem Image.lines (im : Image raw manifest) :
    ∀ (row : Nat × String) (_member : row ∈ rows),
      (im.update.calls.raw.capture.image.splitOn "\n")[row.1-1]? = some row.2 := by
  intro row mem
  exact eq_of_beq (List.all_eq_true.mp im.bound row mem)

theorem Effect.owned {f s ret raw start close kept out}
    (done : Effect f s ret raw start close kept out)
    (before : Owned ret.state.owners ret.result) : Owned out.state.owners ret.result :=
  before.frame (done.allocations ret.result (by simp))

theorem Image.execution (image : Image raw manifest) {cap f s ret accumulator start close kept}
    (locals : Locals cap f s accumulator)
    (returned : ret.frame 0 = .initialized (.owned ret.result)) (block : ret.block = 5)
    (endpoint : close+1 < 2^64)
    (rawOwned : Owned ret.state.owners accumulator)
    (valid : NativeHeapGuard14.Valid ret.state.bytes ret.state.owners (accumulator :: ret.result :: kept))
    (distinct : accumulator ∉ ret.result :: kept) :
    ∃ out, run cap f s start close ret = some out ∧
      Effect f s ret accumulator start close kept out ∧
      ∀ (row : Nat × String) (_member : row ∈ rows),
        (image.update.calls.raw.capture.image.splitOn "\n")[row.1-1]? = some row.2 := by
  obtain ⟨out,ran,effect⟩ := succeeds locals returned block endpoint rawOwned valid distinct
  exact ⟨out,ran,effect,image.lines⟩

end RegexRel.SourceMatch.Trust.NativeClassReturn14
