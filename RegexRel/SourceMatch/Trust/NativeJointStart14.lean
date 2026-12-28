module

public import RegexRel.SourceMatch.Trust.NativeReceiverInitRoot14
public import RegexRel.SourceMatch.Trust.NativeSnapshotRoot14

/-! Re-enter the guarded root with the receiver backing store as the actual
vector heap. The first byte-backed bump precedes all set allocations. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointStart14

open NativeReceiverInit14 (base layout targets install limit)
open NativeReceiverInitRoot14 (state slot parent enter arena)
open NativeReceiverBytes14 (State Ready afterBump inspectedAllocation)
open NativeRootEntry14 (Room expected concatBase Prepared)
open NativeRootRoute14 (Program)
open NativeParserStore14 (Arena)
open MirPaid14 (Meter Exec lift newCut)
open MirPaidEntry14 (seedCut)
open MirCursor14 (initial)
open RegexSourceLanguage (Policy)
open RustParserStream (Entry peek)
open MatchRelA4Unsupported (FrontendError)

/-- The two distinct tags belong to this executable model. -/
def encoding := layout 0 1

structure Fits (p : Policy) (input : String) : Prop where
  length : input.toList.length ≤ 16378
  repeatFits : p.maxRepeat < 2^64
  wordMax : p.wordMax = 2^64-1

theorem extent {p : Policy} {input : String} (h : Fits p input) :
    limit input ≤ 327688 := by
  have size := NativeRootArena14.bytes input
  have n := h.length
  change 128 + 16*(RustParserStream.charIndices input).length + input.utf8ByteSize ≤ 327688
  rw [MirPaid14.cursor_collect_count]
  omega

theorem class_space {p : Policy} {input : String} (h : Fits p input) :
    NativeClassReserve14.quick (limit input) (input.toList.length+1) < 2^63 := by
  have n : input.toList.length + 1 ≤ 16379 := Nat.succ_le_succ h.length
  have sz := extent h
  have mul := Nat.mul_le_mul_right (2^32) n
  have blocks := Nat.mul_le_mul n (show
      192+16*2^32+8*(0+(input.toList.length+1)*2^32) ≤ 192+16*2^32+8*(0+16379*2^32) by omega)
  unfold NativeClassReserve14.quick NativeClassBound14.extent
  omega

theorem dot_space {p : Policy} {input : String} (h : Fits p input) :
    NativeAtomDot14.frontier (limit input) p.alphabet p.dotMatchesNewline < 2^63 := by
  have sz := extent h
  have capacity : NativeDotDomain14.capacity p.alphabet ≤ 2 := by cases p.alphabet <;> decide
  have upper : NativeDotPlan14.upper p.alphabet ≤ 4 := by cases p.alphabet <;> decide
  unfold NativeAtomDot14.frontier
  split <;> simp only [NativeDotCaller14.bound,NativeGrowSuffix14.mark,NativeDotCaller14.dest,
    NativeDotCaller14.single,NativeDotDomain14.mark,NativeDotDomain14.destIndex,
    NativeSuffix14.endAddress,NativeSuffix14.data,NativeSuffix14.header,NativeSuffix14.nextIndex] <;> omega

def bytes (p : Policy) (input : String) :=
  install NativeRootArena14.initial.u.bytes encoding p input

def advanced (p : Policy) (input : String) : State :=
  afterBump (state (bytes p input) encoding 4) base (slot encoding 4) encoding (initial input p)

def store (p : Policy) (input : String) : Arena :=
  arena (advanced p input).bytes input

theorem live {p : Policy} {input : String} (h : Fits p input) :
    Ready (state (bytes p input) encoding 4) base parent (slot encoding 4) encoding
      (targets input) (initial input p) :=
  NativeReceiverInitRoot14.ready (NativeReceiverInit14.readable _ 0 1 p input
    (by decide) ((extent h).trans (by decide)) h.repeatFits h.wordMax) 4

theorem store_valid (p : Policy) (input : String) : (store p input).Valid := by
  have old := NativeReceiverInitRoot14.arena_valid encoding p input
  refine ⟨⟨old.heap.registry,?_,?_⟩,⟨old.fence.memory,?_,old.fence.bounds⟩,old.exact⟩
  · simp [store,arena,NativeRootArena14.initial]
  · simp [store,arena,NativeRootArena14.initial]
  · intro q hq
    change limit input ≤ q at hq
    have pos : base + encoding.position + 8 ≤ limit input := by
      change 88 ≤ 128 + 16*(RustParserStream.charIndices input).length + input.utf8ByteSize
      omega
    exact (NativeReceiverBytes14.bump_frame (m := state (bytes p input) encoding 4)
      (address := base) (a := slot encoding 4) (l := encoding) (s := initial input p)).2.2
      q (.inr (pos.trans hq)) |>.trans (old.fence.bytes q hq)

structure Start where
  root : Prepared
  receiver : State
  token : Entry
  pool : Arena

def start (p : Policy) (input : String) (root : Prepared) : Option Start := do
  let init ← enter encoding p input
  let tok ← init.item
  guard (tok.character = '.' ∨ tok.character = '[')
  let out ← NativeReceiverBytes14.bump init.state base init.receiver
  let item ← out.item
  return ⟨root,out.state,item,arena out.state.bytes input⟩

def atToken (frame : Nat) (p : Policy) (input : String) (e : Entry) : Start :=
  ⟨expected frame p input,advanced p input,e,store p input⟩

theorem enters {frame : Nat} {p : Policy} {input : String} {e : Entry}
    (h : Fits p input) (first : peek input 0 = some e) (arm : e.character = '.' ∨ e.character = '[') :
    start p input (expected frame p input) = some (atToken frame p input e) := by
  have ready := live h
  have arrival := NativeReceiverInitRoot14.enter_exact ready.readable
  have bump := NativeReceiverBytes14.bump_exact ready
  rw [show (initial input p).input = input from rfl,show (initial input p).pos = 0 from rfl,
    (RustParserStream.bump_success input 0 e first).1] at bump
  simp only [start,arrival,first,arm,guard,↓reduceIte,
    pure,Bind.bind,Option.bind]
  change (do
    let out ← NativeReceiverBytes14.bump (state (bytes p input) encoding 4) base parent
    let item ← out.item
    pure (Start.mk (expected frame p input) out.state item (arena out.state.bytes input))) = _
  rw [bump]
  rfl

structure Linked (frame cap : Nat) (p : Policy) (input : String) (e : Entry) (s : Start) : Prop where
  call : NativeConcatClass14.First (concatBase frame) cap s.root.concat
  receiver : Ready s.receiver base parent (inspectedAllocation (slot encoding 4)) encoding
    (targets input) (MirCursorModel14.advance (initial input p))
  reference : NativeLoan14.projectRef parent = s.root.concat.receiver
  heap : s.pool.u.bytes = s.receiver.bytes
  census : s.pool.Valid
  fresh : s.root.concat.parts.owner < s.pool.u.owners.nextId
  token : s.token = e
  dotSpace : NativeAtomDot14.frontier s.pool.limit p.alphabet p.dotMatchesNewline < 2^63
  classSpace : NativeClassReserve14.quick s.pool.limit (input.toList.length+1) < 2^63

theorem linked {frame cap : Nat} {p : Policy} {input : String} {e : Entry}
    (h : Fits p input) (room : Room frame cap)
    (first : peek input 0 = some e) (arm : e.character = '.' ∨ e.character = '[') :
    Linked frame cap p input e (atToken frame p input e) :=
  ⟨NativeRootArena14.first room p first arm,NativeReceiverBytes14.bump_ready (live h),
    rfl,rfl,store_valid p input,by change 2 < 3; decide,rfl,dot_space h,class_space h⟩

variable (im : Program raw manifest) (m : Meter) (frame cap : Nat) (p : Policy) (input : String)

def run : Except FrontendError (Exec Start) :=
  (im.guardImage.run m cap frame p input).map fun receipt =>
    MirPaid14.bind receipt (fun root => lift (start p input root))

theorem entry (h : Fits p input) (depth : Nesting.deepest input ≤ 128) (room : Room frame cap)
    (fits : input.toList.length ≤ m.limits .cursorCollect) (seed : 1 ≤ m.limits .alternateSeed)
    {e : Entry} (first : peek input 0 = some e) (arm : e.character = '.' ∨ e.character = '[') :
    run im m frame cap p input =
      .ok ⟨[newCut input,seedCut],.ok (some (atToken frame p input e))⟩ ∧
    Linked frame cap p input e (atToken frame p input e) := by
  refine ⟨?_,linked h room first arm⟩
  rw [run,NativeRootEntryGuard14.scan_pass _ _ _ _ _ _ depth,
    NativeRootEntry14.run_exact _ _ room _ _ fits seed]
  simp only [Except.map,MirPaid14.bind_prepend,MirPaid14.pure_bind,enters h first arm]
  rfl

end RegexRel.SourceMatch.Trust.NativeJointStart14
