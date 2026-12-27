module

public import RegexRel.SourceMatch.Trust.NativeFrame14
public import RegexRel.SourceMatch.Trust.NativeLoan14

/-! Shared-reference locals use the caller's bounded stack slots for storage
and the loan memory for dereferencing. The two addresses are independent:
moving a caller local changes its slot, while its reference continues to name
the same allocation address, identity, epoch, and loan. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeFrameGuard14

open NativeFrame14 (Region Stack Cell setCell fetch init collect)
open NativeLoan14 (Memory Pointer Place Allocation)
open MirFrame14 (Operand)

variable {Value Payload : Type}

/-- A shared pointer can be read at the address recorded in its place. -/
def LiveShared (m : Memory Payload) (p : Pointer) : Prop :=
  p.loan.kind = .shared ∧ ∃ value, NativeLoan14.read m p.place.address p = some value

theorem LiveShared.locate {m : Memory Payload} {p : Pointer}
    (active : LiveShared m p) :
    ∃ a : Allocation Payload, NativeLoan14.locateLoan m p.place.address p = some a ∧
      m.atAddress p.place.address = some a ∧ NativeLoan14.place p.place.address a = p.place ∧
      a.stack.head? = some p.loan ∧ ∃ value, a.payload = some value := by
  obtain ⟨_, value, read⟩ := active
  unfold NativeLoan14.read at read
  obtain ⟨a, located, payload⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨found, identity, loan⟩ := NativeLoan14.locateLoan_sound located
  exact ⟨a, located, found, identity, loan, value, payload⟩

/-- Recognition is supplied by the caller's value representation. Vacant and
moved slots carry no obligations. -/
def Valid (pointer : Value → Option Pointer) (caller : Region) (s : Stack Value)
    (m : Memory Payload) : Prop :=
  ∀ k, k < caller.slots → ∀ v p, s (caller.base + k) = .initialized v →
    pointer v = some p → LiveShared m p

/-- Validity of a value that has been fetched or is about to be installed. -/
def ValueValid (pointer : Value → Option Pointer) (m : Memory Payload) (v : Value) : Prop :=
  ∀ p, pointer v = some p → LiveShared m p

def Protects (pointer : Value → Option Pointer) (caller : Region) (s : Stack Value)
    (address : Nat) : Prop :=
  ∃ k, k < caller.slots ∧ ∃ v p, s (caller.base + k) = .initialized v ∧
    pointer v = some p ∧ p.place.address = address

theorem read_eq_of_same_allocation {m after : Memory Payload} {p : Pointer}
    (same : after.atAddress p.place.address = m.atAddress p.place.address) :
    NativeLoan14.read after p.place.address p = NativeLoan14.read m p.place.address p := by
  unfold NativeLoan14.read NativeLoan14.locateLoan NativeLoan14.locate
  rw [same]

theorem LiveShared.memory {m after : Memory Payload} {p : Pointer}
    (active : LiveShared m p)
    (same : after.atAddress p.place.address = m.atAddress p.place.address) :
    LiveShared after p := by
  simpa only [LiveShared, read_eq_of_same_allocation same] using active

theorem memory_preserves {pointer : Value → Option Pointer} {caller : Region}
    {s : Stack Value} {m after : Memory Payload}
    (good : Valid pointer caller s m)
    (same : ∀ address, Protects pointer caller s address →
      after.atAddress address = m.atAddress address) :
    Valid pointer caller s after := by
  intro k inside v p stored recognized
  exact (good k inside v p stored recognized).memory
    (same p.place.address ⟨k, inside, v, p, stored, recognized, rfl⟩)

theorem memory_preserves_elsewhere {pointer : Value → Option Pointer} {caller : Region}
    {s : Stack Value} {m after : Memory Payload} {address : Nat}
    (good : Valid pointer caller s m)
    (outside : ¬ Protects pointer caller s address)
    (footprint : NativeLoan14.PreservesElsewhere m after address) :
    Valid pointer caller s after :=
  memory_preserves good fun j tracked =>
    footprint j fun equal => outside (equal ▸ tracked)

theorem allocate_preserves {pointer : Value → Option Pointer} {caller : Region}
    {s : Stack Value} {m after : Memory Payload} {address : Nat} {p : Place} {v : Payload}
    (good : Valid pointer caller s m)
    (allocated : NativeLoan14.allocate m address v = some (p, after)) :
    Valid pointer caller s after := by
  obtain ⟨vacant, _, _, _, footprint⟩ := NativeLoan14.allocate_spec allocated
  apply memory_preserves_elsewhere good _ footprint
  rintro ⟨k, inside, fv, fp, stored, recognized, target⟩
  obtain ⟨_, value, reads⟩ := good k inside fv fp stored recognized
  simp [NativeLoan14.read, NativeLoan14.locateLoan, NativeLoan14.locate, target, vacant] at reads

theorem borrow_shared_live {m after : Memory Payload} {address : Nat} {p : Place}
    {ptr : Pointer}
    (borrowed : NativeLoan14.borrow m address p .shared = some (ptr, after)) :
    ptr.place.address = address ∧ LiveShared after ptr ∧
      NativeLoan14.PreservesElsewhere m after address := by
  cases found : NativeLoan14.locate m address p with
  | none => simp [NativeLoan14.borrow, found] at borrowed
  | some a =>
    cases payload : a.payload with
    | none => simp [NativeLoan14.borrow, found, payload] at borrowed
    | some value =>
      by_cases vacant : a.stack = []
      · simp [NativeLoan14.borrow, found, payload, vacant] at borrowed
        obtain ⟨rfl, rfl⟩ := borrowed
        refine ⟨rfl, ⟨rfl, value, ?_⟩, fun j other =>
          NativeLoan14.store_elsewhere _ _ _ _ other⟩
        simp [NativeLoan14.read, NativeLoan14.locateLoan, NativeLoan14.locate,
          NativeLoan14.issue, NativeLoan14.push, NativeLoan14.place, payload]
      · simp [NativeLoan14.borrow, found, payload, vacant] at borrowed

theorem fetch_preserves {pointer : Value → Option Pointer} {caller : Region}
    {s t : Stack Value} {m : Memory Payload} {capacity : Nat}
    {copyable : Value → Bool} {op : Operand} {v : Value}
    (good : Valid pointer caller s m)
    (ran : fetch capacity caller copyable s op = some (v, t)) :
    ValueValid pointer m v ∧ Valid pointer caller t m := by
  cases op with
  | copy k =>
    obtain ⟨location, stored, _, rfl⟩ := NativeFrame14.fetch_copy_storage ran
    exact ⟨fun p => good k (NativeFrame14.locate_iff.mp location).1 v p stored, good⟩
  | move k =>
    obtain ⟨location, stored, rfl⟩ := NativeFrame14.fetch_move_storage ran
    refine ⟨fun p => good k (NativeFrame14.locate_iff.mp location).1 v p stored, ?_⟩
    intro j inside w p read recognized
    by_cases same : j = k
    · subst j
      simp [setCell] at read
    · exact good j inside w p (by simpa [setCell, same] using read) recognized

theorem init_preserves {pointer : Value → Option Pointer} {caller : Region}
    {s t : Stack Value} {m : Memory Payload} {capacity k : Nat} {v : Value}
    (good : Valid pointer caller s m) (live : ValueValid pointer m v)
    (ran : init capacity caller s k v = some t) :
    Valid pointer caller t m := by
  obtain ⟨_, _, rfl⟩ := NativeFrame14.init_storage ran
  intro j inside w p read recognized
  by_cases same : j = k
  · subst j
    simp [setCell] at read
    subst w
    exact live p recognized
  · exact good j inside w p (by simpa [setCell, same] using read) recognized

theorem collect_preserves {pointer : Value → Option Pointer} {caller : Region}
    {s t : Stack Value} {m : Memory Payload} {capacity : Nat}
    {copyable : Value → Bool} {ops : List Operand} {vs : List Value}
    (good : Valid pointer caller s m)
    (ran : collect capacity caller copyable s ops = some (vs, t)) :
    (∀ v, v ∈ vs → ValueValid pointer m v) ∧ Valid pointer caller t m := by
  induction ops generalizing s t vs with
  | nil =>
    simp [collect] at ran
    obtain ⟨rfl, rfl⟩ := ran
    exact ⟨by simp, good⟩
  | cons op ops ih =>
    unfold collect at ran
    obtain ⟨⟨v, middle⟩, head, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨values, final⟩, tail, ran⟩ := Option.bind_eq_some_iff.mp ran
    change some (v :: values, final) = some (vs, t) at ran
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ran)
    obtain ⟨live, middleGood⟩ := fetch_preserves good head
    obtain ⟨restLive, endGood⟩ := ih middleGood tail
    refine ⟨?_, endGood⟩
    intro x mem
    rcases List.mem_cons.mp mem with rfl | prior
    · exact live
    · exact restLive x prior

theorem init_exact {caller : Region} {s : Stack Value} {capacity k : Nat} {v : Value}
    (bounds : caller.within capacity) (inside : k < caller.slots)
    (vacant : (s (caller.base + k)).value = none) :
    init capacity caller s k v = some (setCell s (caller.base + k) (.initialized v)) := by
  simp [init, NativeFrame14.locate_of_within bounds inside, vacant]

/-- The ten-slot caller layout of `CharSet::any`. -/
def dotCaller (base : Nat) : Region := ⟨base, 10⟩

/-- The two source references created before the subtraction call. -/
def installDotSources (capacity base : Nat) (s : Stack Value) (left right : Value) :
    Option (Stack Value) := do
  let withLeft ← init capacity (dotCaller base) s 7 left
  init capacity (dotCaller base) withLeft 8 right

theorem installDotSources_exact {pointer : Value → Option Pointer} {base capacity : Nat}
    {s : Stack Value} {m : Memory Payload} {left right : Value} {lp rp : Pointer}
    (bounds : (dotCaller base).within capacity)
    (vacant7 : (s (base + 7)).value = none) (vacant8 : (s (base + 8)).value = none)
    (good : Valid pointer (dotCaller base) s m)
    (recognized7 : pointer left = some lp) (recognized8 : pointer right = some rp)
    (live7 : LiveShared m lp) (live8 : LiveShared m rp)
    (separate : lp.place.address ≠ rp.place.address) :
    ∃ t, installDotSources capacity base s left right = some t ∧
      Valid pointer (dotCaller base) t m ∧
      t (base + 7) = .initialized left ∧ t (base + 8) = .initialized right ∧ lp ≠ rp := by
  let middle := setCell s (base + 7) (.initialized left)
  let t := setCell middle (base + 8) (.initialized right)
  have init7 : init capacity (dotCaller base) s 7 left = some middle :=
    init_exact bounds (show 7 < 10 from by decide) vacant7
  have init8 : init capacity (dotCaller base) middle 8 right = some t :=
    init_exact bounds (show 8 < 10 from by decide) (by simpa [dotCaller, middle, setCell] using vacant8)
  have leftOK : ValueValid pointer m left := by
    intro p known
    exact (Option.some.inj (recognized7.symm.trans known)) ▸ live7
  have rightOK : ValueValid pointer m right := by
    intro p known
    exact (Option.some.inj (recognized8.symm.trans known)) ▸ live8
  exact ⟨t, by simp [installDotSources, init7, init8],
    init_preserves (init_preserves good leftOK init7) rightOK init8,
    by simp [t, middle, setCell], by simp [t, setCell],
    fun equal => separate (congrArg (fun p : Pointer => p.place.address) equal)⟩

/-- The singleton return can be installed into `_9` between creation of the
left reference and the subtraction handoff. -/
theorem dot_init9_keeps7 {pointer : Value → Option Pointer} {capacity base : Nat}
    {s t : Stack Value} {m : Memory Payload} {left singleton : Value} {lp : Pointer}
    (good : Valid pointer (dotCaller base) s m)
    (stored : s (base + 7) = .initialized left) (recognized : pointer left = some lp)
    (valueOK : ValueValid pointer m singleton)
    (ran : init capacity (dotCaller base) s 9 singleton = some t) :
    Valid pointer (dotCaller base) t m ∧
      t (base + 7) = .initialized left ∧ LiveShared m lp := by
  refine ⟨init_preserves good valueOK ran, ?_, good 7 (show 7 < 10 from by decide) left lp stored recognized⟩
  have unchanged := (NativeFrame14.init_refines ran).2.2 (base + 7)
    (show base + 7 ≠ (dotCaller base).base + 9 from by simp [dotCaller])
  exact unchanged.trans stored

/-- Moving the singleton's value out of its local leaves an initialized
left reference in slot seven at the same address and with the same loan. -/
theorem dot_move9_keeps7 {pointer : Value → Option Pointer} {capacity base : Nat}
    {copyable : Value → Bool} {s t : Stack Value} {m : Memory Payload}
    {left singleton : Value} {lp : Pointer}
    (good : Valid pointer (dotCaller base) s m)
    (stored : s (base + 7) = .initialized left) (recognized : pointer left = some lp)
    (ran : fetch capacity (dotCaller base) copyable s (.move 9) = some (singleton, t)) :
    Valid pointer (dotCaller base) t m ∧
      t (base + 7) = .initialized left ∧ LiveShared m lp := by
  refine ⟨(fetch_preserves good ran).2, ?_,
    good 7 (show 7 < 10 from by decide) left lp stored recognized⟩
  have unchanged := (NativeFrame14.fetch_refines ran).2 (base + 7)
    (show base + 7 ≠ (dotCaller base).base + NativeFrame14.operandSlot (.move 9) from
      by simp [dotCaller, NativeFrame14.operandSlot])
  exact unchanged.trans stored

/-- At the subtraction terminator the caller moves `_7` and copies `_8`.
Its two returned operands remain readable at their original addresses. -/
theorem dot_subtract_operands {pointer : Value → Option Pointer} {capacity base : Nat}
    {copyable : Value → Bool} {s : Stack Value} {m : Memory Payload} {left right : Value}
    {lp rp : Pointer}
    (bounds : (dotCaller base).within capacity)
    (good : Valid pointer (dotCaller base) s m)
    (cell7 : s (base + 7) = .initialized left) (cell8 : s (base + 8) = .initialized right)
    (ptr7 : pointer left = some lp) (ptr8 : pointer right = some rp)
    (canCopy : copyable right = true) :
    ∃ t, collect capacity (dotCaller base) copyable s [.move 7, .copy 8] =
      some ([left, right], t) ∧ Valid pointer (dotCaller base) t m ∧
      t (base + 7) = .moved ∧ t (base + 8) = .initialized right ∧
      t (base + 9) = s (base + 9) ∧ LiveShared m lp ∧ LiveShared m rp := by
  let t := setCell s (base + 7) .moved
  have move7 : fetch capacity (dotCaller base) copyable s (.move 7) = some (left, t) := by
    rw [fetch, NativeFrame14.locate_of_within bounds (show 7 < 10 from by decide)]
    simp [dotCaller, t, cell7, Cell.value]
  have copy8 : fetch capacity (dotCaller base) copyable t (.copy 8) = some (right, t) := by
    rw [fetch, NativeFrame14.locate_of_within bounds (show 8 < 10 from by decide)]
    simp [dotCaller, t, setCell, cell8, Cell.value, canCopy]
  have ran : collect capacity (dotCaller base) copyable s [.move 7, .copy 8] =
      some ([left, right], t) := by simp [collect, move7, copy8]
  obtain ⟨live, endGood⟩ := collect_preserves good ran
  exact ⟨t, ran, endGood, by simp [t, setCell], by simp [t, setCell, cell8],
    by simp [t, setCell], live left (by simp) lp ptr7, live right (by simp) rp ptr8⟩

end RegexRel.SourceMatch.Trust.NativeFrameGuard14
