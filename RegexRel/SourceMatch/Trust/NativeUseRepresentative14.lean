module

public import RegexRel.SourceMatch.Trust.NativeUseScan14
public import RegexRel.SourceMatch.Trust.NativeReceiverBytesLayout14
public import RegexRel.SourceRelation.Checked.ReachCatalog11

/-! The representative iterator's any-predicate for the reached T = &CharSet
instantiation. The local _2 refers to a typed iterator element slot that
contains the existing shared handle. The captured scalar is read from the
heap through the closure field. Only the temporary membership children
expire at the callback return. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseRepresentative14

open NativeDomainOwners14 (State)
open NativeLoan14 (Pointer Place)
open NativeMemberQuery14 (Ready Done count query)
open MirFrame14 (Frame fetch init put)
open RustDebugChar (ofChar)
open RegexRel.SourceRelation.Checked.Reach11 (supplements)

def callback : Option PublicPin.Body := supplements.find? (fun b => b.first == 31747)

def caller : Option PublicPin.Body := supplements.find? (fun b => b.first == 31722)

structure Image (bytes : ByteArray) (manifest : String) where
  raw : Fix04.Emission.Certificate .library bytes manifest
  outer : PublicPin.Body
  inner : PublicPin.Body
  outerSite : caller = some outer
  innerSite : callback = some inner
  outerBound : PublicPin.Bound outer (raw.image.splitOn "\n")
  innerBound : PublicPin.Bound inner (raw.image.splitOn "\n")
  lookup : MirLookupAdmission14.Image (raw.image.splitOn "\n")

def load (bytes : ByteArray) (manifest : String) : Option (Image bytes manifest) := do
  let raw ← Fix04.Emission.load .library bytes manifest
  let rows := raw.image.splitOn "\n"
  match a : caller, b : callback with
  | some selectedOuter, some selectedInner =>
    if checked : selectedOuter.check rows = true ∧ selectedInner.check rows = true then
      let lookup ← MirLookupAdmission14.load rows
      return ⟨raw,selectedOuter,selectedInner,a,b,PublicPin.Body.check_iff.mp checked.1,
        PublicPin.Body.check_iff.mp checked.2,lookup⟩
    else none
  | _,_ => none

inductive Value where
  | closure (scalarAddress : Nat)
  | element (index : Nat)
  | scalarRef (address : Nat)
  | scalar (letter : Scalar)
  | shared (ptr : Pointer)
  | bit (answer : Bool)
  deriving DecidableEq

def copyable : Value → Bool
  | .scalar _ => true
  | .shared ptr => decide (ptr.loan.kind = .shared)
  | _ => true

/-- _2 names one slot of the Iterator<Item=&&CharSet> argument. This
    service implements <&CharSet as Borrow<CharSet>>::borrow(copy _2). -/
def borrowItem (items : List Pointer) (f : Frame Value) : Option (Frame Value) := do
  let (.element i,f) ← fetch copyable f (.copy 2) | none
  let ptr ← items[i]?
  guard (ptr.loan.kind == .shared)
  init f 3 (.shared ptr)

def loadCapture (s : State) (f : Frame Value) : Option (Frame Value) := do
  let .closure addr ← f 1 | none
  let f ← init f 5 (.scalarRef addr)
  let (.scalarRef addr,f) ← fetch copyable f (.copy 5) | none
  let c ← NativeReceiverBytesLayout14.readScalar s.bytes addr
  init f 4 (.scalar (ofChar c))

structure Returned where
  frame : Frame Value
  state : State
  block : Nat

def run (s : State) (items : List Pointer) (f : Frame Value) : Option Returned := do
  let f ← borrowItem items f
  let f ← loadCapture s f
  let (.shared ptr,f) ← fetch copyable f (.copy 3) | none
  let (.scalar c,f) ← fetch copyable f (.move 4) | none
  let (answer,t) ← query s ptr c
  let f ← init f 0 (.bit answer)
  return ⟨f,t,2⟩

def response (out : Returned) : Option Bool :=
  match out.frame 0 with
  | some (.bit b) => some b
  | _ => none

def returned (f : Frame Value) (p : Pointer) (addr : Nat) (answer : Bool) : Frame Value :=
  put (put (put (put f 3 (some (.shared p))) 5 (some (.scalarRef addr))) 4 none) 0
    (some (.bit answer))

theorem run_path {s t : State} {p : Pointer} {items : List Pointer}
    {f : Frame Value} {i addr : Nat} {letter : Char} {answer : Bool}
    (capture : f 1 = some (.closure addr))
    (element : f 2 = some (.element i))
    (item : items[i]? = some p)
    (vacant : f 0 = none ∧ f 3 = none ∧ f 4 = none ∧ f 5 = none)
    (loaded : MirIntervalBytes14.readBytes s.bytes addr 4 =
      some (MirIntervalBytes14.encode32 (NativeReceiverBytesLayout14.scalarWord letter)))
    (shared : p.loan.kind = .shared) (ran : query s p (ofChar letter) = some (answer,t)) :
    run s items f = some ⟨returned f p addr answer,t,2⟩ := by
  have borrowed : borrowItem items f = some (put f 3 (some (.shared p))) := by
    simp [borrowItem,fetch,element,item,shared,copyable,init,vacant.2.1,guard]
  have charBytes := NativeReceiverBytesLayout14.readScalar_exact s.bytes addr letter loaded
  have read : loadCapture s (put f 3 (some (.shared p))) =
      some (put (put (put f 3 (some (.shared p))) 5 (some (.scalarRef addr))) 4
        (some (.scalar (ofChar letter)))) := by
    simp [loadCapture,capture,init,put,fetch,copyable,charBytes,vacant.2.2.1,vacant.2.2.2]
  simp [run,borrowed,read,fetch,put,copyable,shared,ran,init,vacant.1,returned]
  funext j
  by_cases same : j = 4 <;> simp [put,same]

theorem run_exact {s : State} {ps : List Place} {limit : Nat} {p : Pointer} {rows : List Interval}
    (ready : Ready s ps limit p rows) {items : List Pointer} {f : Frame Value} {i addr : Nat}
    {letter : Char}
    (capture : f 1 = some (.closure addr))
    (element : f 2 = some (.element i))
    (item : items[i]? = some p)
    (vacant : f 0 = none ∧ f 3 = none ∧ f 4 = none ∧ f 5 = none)
    (loaded : MirIntervalBytes14.readBytes s.bytes addr 4 =
      some (MirIntervalBytes14.encode32 (NativeReceiverBytesLayout14.scalarWord letter))) :
    ∃ t, run s items f = some ⟨returned f p addr (RustIntervals.test rows (ofChar letter)),t,2⟩ ∧
      Ready t ps limit p rows ∧ Done s t p (count rows (ofChar letter)) := by
  obtain ⟨t,ran,next,post⟩ := NativeMemberQuery14.one ready (ofChar letter)
  exact ⟨t,run_path capture element item vacant loaded ready.active.1 ran,next,post⟩

/-- The actual bb2 value is the predicate bit consumed by Iterator::any. -/
theorem checked_callback {bytes manifest} (im : Image bytes manifest)
    {s : State} {ps : List Place} {limit : Nat} {p : Pointer} {rows : List Interval}
    (ready : Ready s ps limit p rows) {items : List Pointer} {f : Frame Value} {i addr : Nat}
    {letter : Char}
    (capture : f 1 = some (.closure addr))
    (element : f 2 = some (.element i)) (item : items[i]? = some p)
    (vacant : f 0 = none ∧ f 3 = none ∧ f 4 = none ∧ f 5 = none)
    (loaded : MirIntervalBytes14.readBytes s.bytes addr 4 =
      some (MirIntervalBytes14.encode32 (NativeReceiverBytesLayout14.scalarWord letter))) :
    PublicPin.Bound im.inner (im.raw.image.splitOn "\n") ∧
      MirCursorAdmission14.BoundTemplate (im.raw.image.splitOn "\n") MirLookupAdmission14.lookup ∧
      ∃ out, run s items f = some out ∧
        response out = some (RustIntervals.test rows (ofChar letter)) ∧ out.block = 2 ∧
        Ready out.state ps limit p rows ∧ Done s out.state p (count rows (ofChar letter)) := by
  obtain ⟨t,ran,next,post⟩ := run_exact ready capture element item vacant loaded
  exact ⟨im.innerBound,im.lookup.bound _ (by simp [MirLookupAdmission14.templates]),_,ran,
    by simp [response,returned],rfl,next,post⟩


/-- Iterator::any lends each suffix head to the captured closure and stops
    as soon as the actual bb2 response is true. -/
def any (addr : Nat) : State → List Pointer → Option (Bool × State)
  | s, [] => some (false,s)
  | s, ptr::rest => do
    let out ← run s (ptr::rest) (MirFrame14.args [.closure addr,.element 0])
    let bit ← response out
    if bit then return (true,out.state) else any addr out.state rest

inductive Items (s : State) (ps : List Place) (limit : Nat) :
    List Pointer → List (List Interval) → Prop
  | nil : Items s ps limit [] []
  | cons {p : Pointer} {rest : List Pointer} {xs : List Interval} {sets : List (List Interval)} :
      Ready s ps limit p xs → Items s ps limit rest sets → Items s ps limit (p::rest) (xs::sets)

theorem Items.later {s t : State} {ps : List Place} {limit : Nat} {p : Pointer}
    {n : Nat} {items : List Pointer} {sets : List (List Interval)}
    (rows : Items s ps limit items sets) (post : Done s t p n)
    (heap : NativeHeapGuard14.Valid t.bytes t.owners ps)
    (fence : NativeSuffix14.Fence t.bytes t.owners ps limit) :
    Items t ps limit items sets := by
  induction rows with
  | nil => exact .nil
  | cons head _ ih =>
    obtain ⟨live,unchanged⟩ := post.loans _ head.active
    exact .cons ⟨heap,fence,head.member,live,by rw [unchanged]; exact head.read,head.normalized⟩ ih

structure Retained (s t : State) (ps : List Place) (limit : Nat) : Prop where
  heap : NativeHeapGuard14.Valid t.bytes t.owners ps
  fence : NativeSuffix14.Fence t.bytes t.owners ps limit
  bytes : t.bytes = s.bytes
  counter : t.owners.nextId = s.owners.nextId
  future : NativeHistory14.Future s.owners t.owners
  loans : ∀ q, NativeFrameGuard14.LiveShared s.owners q →
    NativeFrameGuard14.LiveShared t.owners q ∧
      NativeSharedState14.readShared t.bytes t.owners q = NativeSharedState14.readShared s.bytes s.owners q

theorem any_exact {s : State} {ps : List Place} {limit addr : Nat} {items : List Pointer}
    {sets : List (List Interval)} {letter : Char}
    (heap : NativeHeapGuard14.Valid s.bytes s.owners ps)
    (fence : NativeSuffix14.Fence s.bytes s.owners ps limit)
    (ready : Items s ps limit items sets)
    (loaded : MirIntervalBytes14.readBytes s.bytes addr 4 =
      some (MirIntervalBytes14.encode32 (NativeReceiverBytesLayout14.scalarWord letter))) :
    ∃ t, any addr s items = some (sets.any (fun xs => RustIntervals.test xs (ofChar letter)),t) ∧
      Retained s t ps limit := by
  induction items generalizing sets s with
  | nil =>
    cases ready
    exact ⟨s,rfl,⟨heap,fence,rfl,rfl,NativeHistory14.Future.refl _,fun _ live => ⟨live,rfl⟩⟩⟩
  | cons p rest ih =>
    cases ready with
    | @cons _ _ xs sets ready remaining =>
      let f := MirFrame14.args [Value.closure addr,.element 0]
      have capture : f 1 = some (.closure addr) := rfl
      have element : f 2 = some (.element 0) := rfl
      have item : (p::rest)[0]? = some p := rfl
      have vacant : f 0 = none ∧ f 3 = none ∧ f 4 = none ∧ f 5 = none := ⟨rfl,rfl,rfl,rfl⟩
      obtain ⟨t,called,after,done⟩ := run_exact ready capture element item vacant loaded
      cases hit : RustIntervals.test xs (ofChar letter) with
      | true =>
        exact ⟨t,by simp [any,← show f = MirFrame14.args [.closure addr,.element 0] from rfl,
          called,hit,response,returned],
          ⟨after.heap,after.fence,done.bytes,done.counter,done.future,done.loans⟩⟩
      | false =>
        obtain ⟨u,ran,post⟩ := ih after.heap after.fence
          (remaining.later done after.heap after.fence) (by rw [done.bytes]; exact loaded)
        refine ⟨u,?_,⟨post.heap,post.fence,post.bytes.trans done.bytes,
          post.counter.trans done.counter,done.future.trans post.future,?_⟩⟩
        · simp [any,← show f = MirFrame14.args [.closure addr,.element 0] from rfl,
            called,hit,response,returned,ran]
        · intro q live
          obtain ⟨active,firstRead⟩ := done.loans q live
          obtain ⟨result,secondRead⟩ := post.loans q active
          exact ⟨result,secondRead.trans firstRead⟩

theorem checked_any {bytes manifest} (im : Image bytes manifest)
    {s : State} {ps : List Place} {limit addr : Nat} {items : List Pointer}
    {sets : List (List Interval)} {letter : Char}
    (heap : NativeHeapGuard14.Valid s.bytes s.owners ps)
    (fence : NativeSuffix14.Fence s.bytes s.owners ps limit)
    (ready : Items s ps limit items sets)
    (loaded : MirIntervalBytes14.readBytes s.bytes addr 4 =
      some (MirIntervalBytes14.encode32 (NativeReceiverBytesLayout14.scalarWord letter))) :
    PublicPin.Bound im.outer (im.raw.image.splitOn "\n") ∧
      PublicPin.Bound im.inner (im.raw.image.splitOn "\n") ∧
      ∃ t, any addr s items = some (sets.any (fun xs => RustIntervals.test xs (ofChar letter)),t) ∧
        Retained s t ps limit :=
  ⟨im.outerBound,im.innerBound,any_exact heap fence ready loaded⟩

end RegexRel.SourceMatch.Trust.NativeUseRepresentative14
