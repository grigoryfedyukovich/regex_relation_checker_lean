module

public import RegexRel.SourceMatch.Trust.NativeReceiverInit14

/-! Allocate identity 0 for the receiver, enter three scoped shared reads,
and leave the original exclusive loan active at the first concat branch.
The receiver bytes and the arena's vector bytes share one heap at this cut.
The receiver occupies the interval just below the new arena frontier. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeReceiverInitRoot14

open NativeReceiverInit14
open NativeReceiverBytes14
open NativeReceiverBytesLayout14
open NativeLoan14 (Allocation Pointer allocate borrow store project projectRef)
open MirIntervalBytes14 (Byte Heap)
open RegexSourceLanguage (Policy)
open MirCursor14 (Cursor initial)
open RustParserStream (Entry peek currentOffset)

def parent : Pointer := ⟨⟨base,0,0⟩,⟨0,.exclusive⟩⟩

def slot (l : Layout) (next : Nat) : Allocation Layout :=
  ⟨0,0,next,some l,[parent.loan]⟩

def state (bytes : Heap) (l : Layout) (next : Nat) : State :=
  ⟨bytes,store {NativeLoan14.empty with nextId := 1} base (some (slot l next))⟩

def start (bytes : Heap) (l : Layout) : Option (Pointer × State) := do
  let (p,allocated) ← allocate NativeLoan14.empty base l
  let (r,loans) ← borrow allocated base p .exclusive
  return (r,⟨bytes,loans⟩)

theorem start_exact (bytes : Heap) (l : Layout) :
    start bytes l = some (parent,state bytes l 1) := by
  simp [start,allocate,borrow,NativeLoan14.empty,NativeLoan14.locate,
    NativeLoan14.place,NativeLoan14.issue,NativeLoan14.push,
    parent,state,slot]
  change store (store {NativeLoan14.empty with nextId := 1} base
    (some (⟨0,0,0,some l,[]⟩ : Allocation Layout))) base
    (some (slot l 1)) = store {NativeLoan14.empty with nextId := 1} base (some (slot l 1))
  exact NativeLoan14.store_overwrite _ _ _ _

theorem ready {bytes l t s} (rep : Readable bytes base l t s) (next : Nat) :
    Ready (state bytes l next) base parent (slot l next) l t s :=
  ⟨by simp [state,parent,slot,NativeLoan14.locateLoan,NativeLoan14.locate,NativeLoan14.place],
    rfl,rfl,rep⟩

/-- Implements the constructor client's current_offset. The shared call
supplies the actual Option entry. Its only fallback is the loaded &str length. -/
def offset (m : State) (r : Pointer) : Option (State × Nat) := do
  let (resumed,item) ← inspect m base r
  match item with
  | some e => return (resumed,e.offset)
  | none =>
    let l ← NativeLoan14.read resumed.loans base r
    let n ← readWord resumed.bytes (base+l.inputLength)
    return (resumed,n)

private theorem inspected_state (bytes : Heap) (l : Layout) (next : Nat) :
    inspected (state bytes l next) base (slot l next) = state bytes l (next+1) := by
  simp [inspected,installed,state,inspectedAllocation,slot,NativeLoan14.store_overwrite]

theorem offset_exact {bytes l t s} (rep : Readable bytes base l t s) (next : Nat) :
    offset (state bytes l next) parent = some (state bytes l (next+1),currentOffset s.input s.pos) := by
  have h := ready rep next
  have resumed := ready rep (next+1)
  have rd : NativeLoan14.read (state bytes l (next+1)).loans base parent = some l := by
    simp [NativeLoan14.read,resumed.live,resumed.payload]
  cases got : peek s.input s.pos with
  | none =>
    simp [offset,inspect_exact h,got,currentOffset,rd,inspected_state]
    have lengthRead : readWord (state bytes l (next+1)).bytes (base+l.inputLength) =
        some s.input.utf8ByteSize := rep.stable.inputLength.loaded
    rw [lengthRead]
    rfl
  | some e => simp [offset,inspect_exact h,got,currentOffset,inspected_state]

structure Arrival where
  receiver : Pointer
  state : State
  startByte : Nat
  concatByte : Nat
  item : Option Entry

def enter (l : Layout) (p : Policy) (input : String) : Option Arrival := do
  let bytes := install NativeRootArena14.initial.u.bytes l p input
  let (r,m) ← start bytes l
  let (m,lo) ← offset m r
  let (m,concatLo) ← offset m r
  let (m,item) ← inspect m base r
  return ⟨r,m,lo,concatLo,item⟩

theorem enter_exact {l p input}
    (rep : Readable (install NativeRootArena14.initial.u.bytes l p input) base
      l (targets input) (initial input p)) :
    enter l p input = some ⟨parent,state (install NativeRootArena14.initial.u.bytes l p input) l 4,
      currentOffset input 0,currentOffset input 0,peek input 0⟩ := by
  simp [enter,start_exact,offset_exact rep 1,offset_exact rep 2,
    inspect_exact (ready rep 3),inspected_state,MirCursor14.initial]

def arena (bytes : Heap) (input : String) : NativeParserStore14.Arena :=
  {NativeRootArena14.initial with
    u := {NativeRootArena14.initial.u with bytes := bytes}
    limit := limit input}

theorem arena_valid (l : Layout) (p : Policy) (input : String) :
    (arena (install NativeRootArena14.initial.u.bytes l p input) input).Valid := by
  let old := NativeRootArena14.valid
  refine ⟨⟨old.heap.registry,?_,?_⟩,⟨?_,?_,?_⟩,old.exact⟩
  · simp [arena,NativeRootArena14.initial]
  · simp [arena,NativeRootArena14.initial]
  · intro q _
    rfl
  · intro q after
    exact install_frame _ _ _ _ _ (Or.inr after)
  · simp [arena,NativeRootArena14.initial]

theorem arena_separation {l p input} {q : Nat}
    (occupied : install NativeRootArena14.initial.u.bytes l p input q ≠ none) :
    origin ≤ q ∧ q < (arena (install NativeRootArena14.initial.u.bytes l p input) input).limit := by
  constructor
  · by_contra below
    exact occupied (install_frame _ _ _ _ _ (Or.inl (Nat.lt_of_not_ge below)))
  · by_contra above
    exact occupied (install_frame _ _ _ _ _ (Or.inr (Nat.le_of_not_gt above)))

/-- Both registries share the allocation identities through the entry
convention. Identity zero is the receiver, one and two are the saved
containers, and the first vector allocation starts at three. The typed
registries retain different payload kinds. -/
theorem entry_link (frameBase : Nat) (p : Policy) (input : String) (l : Layout) :
    projectRef parent = (NativeRootEntry14.expected frameBase p input).entered.receiver ∧
    projectRef parent = (NativeRootEntry14.expected frameBase p input).concat.receiver ∧
    project (typed (slot l 2) (initial input p)) = (NativeRootEntry14.expected frameBase p input).entered.cell ∧
    project (typed (slot l 4) (initial input p)) = (NativeRootEntry14.expected frameBase p input).concat.cell ∧
    parent.place.id < (NativeRootEntry14.expected frameBase p input).entered.reservation.owner ∧
    (NativeRootEntry14.expected frameBase p input).entered.reservation.owner <
      (NativeRootEntry14.expected frameBase p input).concat.parts.owner ∧
    (NativeRootEntry14.expected frameBase p input).concat.parts.owner <
      NativeRootArena14.initial.u.owners.nextId :=
  ⟨rfl,rfl,rfl,rfl,by change 0 < 1; decide,by change 1 < 2; decide,by change 2 < 3; decide⟩

theorem entry (frameBase : Nat) (asciiTag unicodeTag : Byte) (p : Policy) (input : String)
    (tags : asciiTag ≠ unicodeTag) (bound : limit input ≤ 2^64)
    (repeatFits : p.maxRepeat < 2^64) (wordMax : p.wordMax = 2^64-1) :
    ∃ out,
      enter (layout asciiTag unicodeTag) p input = some out ∧
      Ready out.state base out.receiver (slot (layout asciiTag unicodeTag) 4)
        (layout asciiTag unicodeTag) (targets input) (initial input p) ∧
      out.startByte = (NativeRootEntry14.expected frameBase p input).entered.startByte ∧
      out.concatByte = 0 ∧ out.item = peek input 0 ∧
      projectRef out.receiver = (NativeRootEntry14.expected frameBase p input).concat.receiver ∧
      (arena out.state.bytes input).Valid := by
  have rep := readable NativeRootArena14.initial.u.bytes asciiTag unicodeTag p input tags bound repeatFits wordMax
  have entered := enter_exact rep
  have expected := entry_link frameBase p input (layout asciiTag unicodeTag)
  exact ⟨_,entered,ready rep 4,NativeRootEntry14.offset_zero p input,
    NativeRootEntry14.offset_zero p input,rfl,expected.2.1,arena_valid _ _ _⟩

theorem paid_link (im : NativeRootEntry14.Image raw manifest) (meter : MirPaid14.Meter)
    {frameBase cap : Nat} (room : NativeRootEntry14.Room frameBase cap)
    (asciiTag unicodeTag : Byte) (p : Policy) (input : String)
    (tags : asciiTag ≠ unicodeTag) (bound : limit input ≤ 2^64)
    (repeatFits : p.maxRepeat < 2^64) (wordMax : p.wordMax = 2^64-1)
    (fits : input.toList.length ≤ meter.limits .cursorCollect)
    (funded : 1 ≤ meter.limits .alternateSeed) :
    im.run meter cap frameBase p input =
      (MirPaid14.pure (NativeRootEntry14.expected frameBase p input)).prepend
        [MirPaid14.newCut input,MirPaidEntry14.seedCut] ∧
    ∃ out, enter (layout asciiTag unicodeTag) p input = some out ∧
      NativeConcatFrame14.target out.item = (NativeRootEntry14.expected frameBase p input).concat.block ∧
      project (typed (slot (layout asciiTag unicodeTag) 4) (initial input p)) =
        (NativeRootEntry14.expected frameBase p input).concat.cell ∧
      Ready out.state base out.receiver (slot (layout asciiTag unicodeTag) 4)
        (layout asciiTag unicodeTag) (targets input) (initial input p) ∧
      (arena out.state.bytes input).Valid := by
  obtain ⟨out,ran,live,_,_,item,_,valid⟩ :=
    entry frameBase asciiTag unicodeTag p input tags bound repeatFits wordMax
  have linked := entry_link frameBase p input (layout asciiTag unicodeTag)
  exact ⟨NativeRootEntry14.run_exact im meter room p input fits funded,
    out,ran,congrArg NativeConcatFrame14.target item,linked.2.2.2.1,live,valid⟩

end RegexRel.SourceMatch.Trust.NativeReceiverInitRoot14
