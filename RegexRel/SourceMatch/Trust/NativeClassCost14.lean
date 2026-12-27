module

public import RegexRel.SourceMatch.Trust.NativeClassGuard14
public import RegexRel.SourceMatch.Trust.MirPaidClassUnion14

/-! Read the two live class vectors before journaling the reservation.
The journal sees the input lengths, the two registered capacities and
the capacity of the retained range endpoints. Execution selects an exact
reservation only in the admitted continuation. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassCost14

open NativeClassUpdate14 (Candidate Effect Initial Kind Result)
open NativeFrame14 (Region Stack)
open NativeLoan14 (Place)
open NativeSetCall14 (Value)
open NativeNormalize14 (Memory read registered)
open MirIntervalBytes14 (Heap)
open MirNormalization14 (WordInterval project)
open MirPaidClassUnion14 (State)
open MirPaid14 (Exec Meter)
open RegexSourceLanguage (ClassItem)
open ParserClassTimeline (Cut)

variable {k : Kind} {cap : Nat} {f : Region} {s : Stack Value}
  {bytes : Heap} {m : Memory} {pool : List Candidate} {raw : ByteArray} {manifest : String}

def physical (bytes : Heap) (m : Memory) (p : Place) : Option State := do
  let region ← registered m p
  let words ← read bytes m p
  return ⟨words, region.capacity⟩

theorem physical_eq {p : Place} {r : NativeSet14.Region} {words : List WordInterval}
    (reg : registered m p = some r) (load : read bytes m p = some words) :
    physical bytes m p = some ⟨words, r.capacity⟩ := by
  simp [physical, reg, load]

def oldState (i : Initial k cap f s bytes m) : State :=
  ⟨i.leftWords, i.oldRegion.capacity⟩

def itemState (i : Initial k cap f s bytes m) : State :=
  ⟨i.rightWords, i.itemRegion.capacity⟩

private theorem old_registered (i : Initial k cap f s bytes m) :
    registered m i.old = some i.oldRegion := by
  simp [registered, NativeLoan14.locate, Initial.old, NativeLoan14.place, i.oldFound, i.oldPayload]

private theorem item_registered (i : Initial k cap f s bytes m) :
    registered m i.item = some i.itemRegion := by
  simp [registered, NativeLoan14.locate, Initial.item, NativeLoan14.place, i.itemFound, i.itemPayload]

theorem old_physical (i : Initial k cap f s bytes m) :
    physical bytes m i.old = some (oldState i) := by
  apply physical_eq (old_registered i)
  rw [NativeNormalize14.read, old_registered i]
  exact i.oldBytes

theorem item_physical (i : Initial k cap f s bytes m) :
    physical bytes m i.item = some (itemState i) := by
  apply physical_eq (item_registered i)
  rw [NativeNormalize14.read, item_registered i]
  exact i.itemBytes

def operands (k : Kind) (f : Region) (s : Stack Value) (bytes : Heap) (m : Memory) :
    Option (State × State) := do
  let .owned old ← (s (f.base+9)).value | none
  let .owned item ← (s (f.base+k.itemOwner)).value | none
  let a ← physical bytes m old
  let b ← physical bytes m item
  return (a,b)

theorem operands_eq (i : Initial k cap f s bytes m) :
    operands k f s bytes m = some (oldState i, itemState i) := by
  unfold operands
  rw [i.oldLocal, i.itemLocal]
  change (do
    let a ← physical bytes m i.old
    let b ← physical bytes m i.item
    return (a,b)) = _
  simp [old_physical i, item_physical i]

def kind : ClassItem → Kind
  | .range .. => .range
  | .unit _ => .item

def request (k : Kind) (old operand : State) : ClassAllocation.Request :=
  ⟨match k with | .range => 65 | .item => 69, old.words.length, operand.words.length⟩

def peak (endpoints : Nat) (old operand : State) : Nat :=
  8 * old.capacity + 8 * operand.capacity + 8 * endpoints +
    8 * (old.words.length + operand.words.length)

def cut (cursor : Nat) (k : Kind) (endpoints : Nat) (old operand : State) : Cut :=
  .union cursor (request k old operand).classBlock (request k old operand).slots
    (peak endpoints old operand)

theorem request_eq (tok : ClassItem) (old operand : State) :
    request (kind tok) old operand = MirPaidClassUnion14.request tok old operand.words := by
  cases tok <;> rfl

theorem peak_eq (tok : ClassItem) (endpoints : Nat) (old operand : State)
    (itemCap : operand.capacity = ClassUnionBudget.operandCapacity tok operand.words.length)
    (endpointCap : endpoints = ClassUnionBudget.endpointSlots tok) :
    peak endpoints old operand = MirPaidClassUnion14.peak tok old operand.words := by
  rw [peak, itemCap, endpointCap, MirPaidClassUnion14.peak, ← request_eq]
  rfl

theorem cut_eq (cursor : Nat) (tok : ClassItem) (endpoints : Nat) (old operand : State)
    (itemCap : operand.capacity = ClassUnionBudget.operandCapacity tok operand.words.length)
    (endpointCap : endpoints = ClassUnionBudget.endpointSlots tok) :
    cut cursor (kind tok) endpoints old operand = MirPaidClassUnion14.cut cursor tok old operand.words := by
  rw [cut, request_eq, peak_eq tok endpoints old operand itemCap endpointCap]
  rfl

def exactPool (slots : Nat) (pool : List Candidate) : List Candidate :=
  pool.filter fun c => c.capacity == slots

/-- Inspect the owners before issuing the allocation. The endpoint charge
is the total capacity of the endpoint buffers retained by the caller. -/
def paidRun (meter : Meter) (cursor : Nat) (k : Kind) (endpoints cap : Nat) (f : Region)
    (s : Stack Value) (survivors : List Place) (pool : List Candidate) (bytes : Heap) (m : Memory) :
    Exec Result :=
  match operands k f s bytes m with
  | none => MirPaid14.lift none
  | some (old,operand) =>
    let slots := (request k old operand).slots
    if 2^63 ≤ 8 * slots then MirPaid14.lift none
    else Journal.issue meter.fails meter.parents (cut cursor k endpoints old operand) fun _ =>
      MirPaid14.lift (NativeClassGuard14.checkedRun k cap f s survivors (exactPool slots pool) bytes m)

theorem width (i : Initial k cap f s bytes m) :
    i.leftWords.length + i.rightWords.length < 2^64 := by
  have left := NativeSet14.width i.oldBytes
  have right := NativeSet14.width i.itemBytes
  omega

private theorem word_eq {a b : WordInterval} (eq : project a = project b) : a = b := by
  cases a with
  | mk lo hi =>
    cases b with
    | mk lo' hi' =>
      have eLo : lo = lo' := Fin.ext (congrArg Interval.lo eq)
      have eHi : hi = hi' := Fin.ext (congrArg Interval.hi eq)
      cases eLo
      cases eHi
      rfl

theorem words_eq {xs ys : List WordInterval} (eq : xs.map project = ys.map project) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at eq
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at eq
      rw [word_eq eq.1, ih eq.2]

/-- The native readback and typed union compute the same interval list
at word precision. The exact reservation supplies the second state field. -/
theorem effect_exact {mir : String} (code : ClassCompilation.Image mir)
    (owner : Nat) (tok : ClassItem) {im : NativeClassUpdate14.Input raw manifest}
    {i : Initial k cap f s bytes m} {c : Candidate} {out : Result}
    (effect : Effect im i c out) (exactCap : c.capacity = i.leftWords.length + i.rightWords.length) :
    ∃ typed, MirClassFold14.step code.program owner (oldState i).words tok (itemState i).words = some typed ∧
      physical out.bytes out.memory out.owner =
        some (MirPaidClassUnion14.after tok (oldState i) (itemState i).words typed) := by
  obtain ⟨typed, ran, _, _, _, projected, _⟩ :=
    MirClassFold14.step_exact code owner i.leftWords tok i.rightWords (width i)
  obtain ⟨zs, loaded, decoded⟩ := effect.decoded
  have bound : (i.leftWords.map project).length + (i.rightWords.map project).length < 2^64 := by
    simpa only [List.length_map] using width i
  rw [CharsetAdmission12.Program.union_exact, MatchRelA3Charset.pinned_union_exact _ _ bound] at decoded
  have same : typed.value = zs := by
    apply words_eq
    exact projected.trans (Except.ok.inj (Option.some.inj decoded))
  refine ⟨typed, ran, ?_⟩
  have physicalResult := physical_eq effect.registered loaded
  rw [physicalResult]
  change some (State.mk zs c.capacity) = some (State.mk typed.value (i.leftWords.length+i.rightWords.length))
  rw [same, exactCap]

/-- A checked native run also yields the projection law when its selected
owner is an exact reservation. This form can be used by other callers. -/
theorem checked_exact {mir : String} (code : ClassCompilation.Image mir)
    (owner : Nat) (tok : ClassItem) (im : NativeClassUpdate14.Input raw manifest)
    (i : Initial k cap f s bytes m) {survivors : List Place} {out : Result}
    (tracking : NativeClassGuard14.Tracking i survivors)
    (ran : NativeClassGuard14.checkedRun k cap f s survivors pool bytes m = some out)
    {region : NativeSet14.Region}
    (reg : registered out.memory out.owner = some region)
    (exactCap : region.capacity = i.leftWords.length + i.rightWords.length) :
    ∃ c typed, c ∈ pool ∧ Effect im i c out ∧ NativeClassGuard14.Guarded bytes m survivors c out ∧
      MirClassFold14.step code.program owner (oldState i).words tok (itemState i).words = some typed ∧
      physical out.bytes out.memory out.owner =
        some (MirPaidClassUnion14.after tok (oldState i) (itemState i).words typed) := by
  obtain ⟨c, member, effect, guarded⟩ := NativeClassGuard14.checked_preserves im i tracking ran
  have actual : (c.slot m.nextId).region = region :=
    Option.some.inj (effect.registered.symm.trans reg)
  have capEq : c.capacity = region.capacity := congrArg NativeSet14.Region.capacity actual
  obtain ⟨typed, step, result⟩ := effect_exact code owner tok effect (capEq.trans exactCap)
  exact ⟨c, typed, member, effect, guarded, step, result⟩

theorem denied (meter : Meter) (cursor endpoints : Nat) (i : Initial k cap f s bytes m)
    (survivors : List Place)
    (layout : 8 * (i.leftWords.length + i.rightWords.length) < 2^63)
    (short : meter.bytes < peak endpoints (oldState i) (itemState i)) :
    paidRun meter cursor k endpoints cap f s survivors pool bytes m =
      ⟨[], .error ⟨cut cursor k endpoints (oldState i) (itemState i), .member cursor :: meter.parents⟩⟩ := by
  have refused : meter.fails (cut cursor k endpoints (oldState i) (itemState i)) = true := by
    simpa [MirPaid14.Meter.fails, ParserClassTimeline.denied, cut] using short
  rw [paidRun, operands_eq i]
  change (if 2^63 ≤ 8 * (i.leftWords.length + i.rightWords.length) then MirPaid14.lift none
    else Journal.issue meter.fails meter.parents (cut cursor k endpoints (oldState i) (itemState i)) _) = _
  rw [ite_eq_right (Nat.not_le.mpr layout)]
  rw [Journal.issue, refused]
  rfl

theorem admitted (meter : Meter) (cursor endpoints : Nat) (i : Initial k cap f s bytes m)
    (survivors : List Place)
    (layout : 8 * (i.leftWords.length + i.rightWords.length) < 2^63)
    (fits : peak endpoints (oldState i) (itemState i) ≤ meter.bytes) :
    paidRun meter cursor k endpoints cap f s survivors pool bytes m =
      ⟨[cut cursor k endpoints (oldState i) (itemState i)],
        .ok (NativeClassGuard14.checkedRun k cap f s survivors
          (exactPool (i.leftWords.length + i.rightWords.length) pool) bytes m)⟩ := by
  have accepted : meter.fails (cut cursor k endpoints (oldState i) (itemState i)) = false := by
    simp [MirPaid14.Meter.fails, ParserClassTimeline.denied, cut, Nat.not_lt.mpr fits]
  rw [paidRun, operands_eq i]
  change (if 2^63 ≤ 8 * (i.leftWords.length + i.rightWords.length) then MirPaid14.lift none
    else Journal.issue meter.fails meter.parents (cut cursor k endpoints (oldState i) (itemState i)) _) = _
  rw [ite_eq_right (Nat.not_le.mpr layout)]
  rw [Journal.issue, accepted]
  rfl

theorem denied_exact (meter : Meter) (code : ClassCompilation.Program) (cursor owner endpoints : Nat)
    (tok : ClassItem) (i : Initial (kind tok) cap f s bytes m) (survivors : List Place)
    (itemCap : (itemState i).capacity = ClassUnionBudget.operandCapacity tok (itemState i).words.length)
    (endpointCap : endpoints = ClassUnionBudget.endpointSlots tok)
    (layout : 8 * (i.leftWords.length + i.rightWords.length) < 2^63)
    (short : meter.bytes < peak endpoints (oldState i) (itemState i)) :
    let halt : Journal.Halt := ⟨cut cursor (kind tok) endpoints (oldState i) (itemState i),
      .member cursor :: meter.parents⟩
    paidRun meter cursor (kind tok) endpoints cap f s survivors pool bytes m = ⟨[], .error halt⟩ ∧
      MirPaidClassUnion14.step meter code cursor owner (oldState i) tok (itemState i).words =
        ⟨[], .error halt⟩ := by
  have event := cut_eq cursor tok endpoints (oldState i) (itemState i) itemCap endpointCap
  have actualPeak := peak_eq tok endpoints (oldState i) (itemState i) itemCap endpointCap
  refine ⟨denied meter cursor endpoints i survivors layout short, ?_⟩
  rw [event]
  exact MirPaidClassUnion14.denied meter code cursor owner (oldState i) tok (itemState i).words
    (by rw [← request_eq]; exact layout) (actualPeak ▸ short)

/-- Execute the checked native union and derive the exact typed state on
the same admitted cut. Pool availability is a separate geometric premise
from the meter's byte test. -/
theorem succeeds {mir : String} (code : ClassCompilation.Image mir)
    (meter : Meter) (cursor owner endpoints : Nat) (tok : ClassItem)
    (im : NativeClassUpdate14.Input raw manifest) (i : Initial (kind tok) cap f s bytes m)
    {survivors : List Place} (tracking : NativeClassGuard14.Tracking i survivors)
    (itemCap : (itemState i).capacity = ClassUnionBudget.operandCapacity tok (itemState i).words.length)
    (endpointCap : endpoints = ClassUnionBudget.endpointSlots tok)
    (fits : peak endpoints (oldState i) (itemState i) ≤ meter.bytes)
    (space : ∃ c, c ∈ pool ∧ c.capacity = i.leftWords.length + i.rightWords.length ∧
      NativeHeapGuard14.Fits m survivors c.header c.data c.capacity ∧
      c.available bytes m i.left i.right (i.leftWords.length + i.rightWords.length)) :
    ∃ c out typed, c ∈ pool ∧
      paidRun meter cursor (kind tok) endpoints cap f s survivors pool bytes m =
        ⟨[cut cursor (kind tok) endpoints (oldState i) (itemState i)], .ok (some out)⟩ ∧
      Effect im i c out ∧ NativeClassGuard14.Guarded bytes m survivors c out ∧
      MirClassFold14.step code.program owner (oldState i).words tok (itemState i).words = some typed ∧
      MirPaidClassUnion14.step meter code.program cursor owner (oldState i) tok (itemState i).words =
        ⟨[cut cursor (kind tok) endpoints (oldState i) (itemState i)],
          .ok (some (MirPaidClassUnion14.after tok (oldState i) (itemState i).words typed))⟩ ∧
      physical out.bytes out.memory out.owner =
        some (MirPaidClassUnion14.after tok (oldState i) (itemState i).words typed) := by
  let slots := i.leftWords.length + i.rightWords.length
  obtain ⟨candidate, inPool, exactCap, safe, available⟩ := space
  have layout : 8 * slots < 2^63 := by
    obtain ⟨_, _, _, _, legal, _, _⟩ := available.2.2.2.1
    have bound := legal.2.2.2.1
    simpa only [NativeSet14.descriptor, Candidate.slot, exactCap] using bound
  have space' : ∃ c, c ∈ exactPool slots pool ∧
      NativeHeapGuard14.Fits m survivors c.header c.data c.capacity ∧
      c.available bytes m i.left i.right slots := by
    refine ⟨candidate, List.mem_filter.mpr ⟨inPool, ?_⟩, safe, available⟩
    simpa only [beq_iff_eq] using exactCap
  obtain ⟨c, member, out, ran, effect, guarded⟩ :=
    NativeClassGuard14.checked_succeeds im i tracking space'
  obtain ⟨original, exact'⟩ := List.mem_filter.mp member
  obtain ⟨typed, step, projection⟩ := effect_exact code owner tok effect (eq_of_beq exact')
  refine ⟨c, out, typed, original, ?_, effect, guarded, step, ?_, projection⟩
  · rw [admitted meter cursor endpoints i survivors layout fits, ran]
  · rw [cut_eq cursor tok endpoints (oldState i) (itemState i) itemCap endpointCap]
    have layout' : 8 * (MirPaidClassUnion14.request tok (oldState i) (itemState i).words).slots < 2^63 := by
      rw [← request_eq]
      exact layout
    have actualPeak := peak_eq tok endpoints (oldState i) (itemState i) itemCap endpointCap
    rw [MirPaidClassUnion14.admitted meter code.program cursor owner (oldState i) tok
      (itemState i).words layout' (actualPeak ▸ fits), step]
    rfl

end RegexRel.SourceMatch.Trust.NativeClassCost14
