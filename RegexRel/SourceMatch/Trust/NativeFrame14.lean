module

public import RegexRel.SourceMatch.Trust.MirSourceCall14

/-! A bounded stack-slot model for native call transfers. A slot is a typed
machine value, with separate states for vacant and moved storage. Addresses
are slot indices. This model does not assign the compiler's actual stack
offsets or describe the bytes of a slot's payload. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeFrame14

open MirFrame14 MirSourceCall14

variable {α μ : Type}

inductive Cell (α : Type) where
  | vacant
  | initialized (value : α)
  | moved
  deriving Repr, DecidableEq

def Cell.value : Cell α → Option α
  | .initialized v => some v
  | _ => none

def Cell.isVacant : Cell α → Bool
  | .vacant => true
  | _ => false

abbrev Stack (α : Type) := Nat → Cell α

structure Region where
  base : Nat
  slots : Nat
  deriving Repr, DecidableEq

def Region.within (r : Region) (capacity : Nat) : Prop :=
  r.base + r.slots ≤ capacity

def Region.contains (r : Region) (addr : Nat) : Prop :=
  r.base ≤ addr ∧ addr < r.base + r.slots

def Region.separate (caller callee : Region) : Prop :=
  caller.base + caller.slots ≤ callee.base ∨ callee.base + callee.slots ≤ caller.base

instance (r : Region) (capacity : Nat) : Decidable (r.within capacity) :=
  inferInstanceAs (Decidable (_ ≤ _))

instance (r : Region) (addr : Nat) : Decidable (r.contains addr) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (caller callee : Region) : Decidable (caller.separate callee) :=
  inferInstanceAs (Decidable (_ ∨ _))

def Region.locate (r : Region) (capacity k : Nat) : Option Nat :=
  if k < r.slots ∧ r.base + k < capacity then some (r.base + k) else none

def view (r : Region) (stack : Stack α) : Frame α :=
  fun k => if k < r.slots then (stack (r.base + k)).value else none

def setCell (stack : Stack α) (addr : Nat) (cell : Cell α) : Stack α :=
  fun j => if j = addr then cell else stack j

theorem locate_iff {r : Region} {capacity k addr : Nat} :
    r.locate capacity k = some addr ↔
      k < r.slots ∧ r.base + k < capacity ∧ addr = r.base + k := by
  unfold Region.locate
  split
  · simp_all [eq_comm]
  · rename_i excluded
    constructor
    · simp
    · rintro ⟨slots, cap, _⟩
      exact False.elim (excluded ⟨slots, cap⟩)

theorem address_contains {r : Region} {k : Nat} (inside : k < r.slots) :
    r.contains (r.base+k) := by
  unfold Region.contains
  omega

theorem separate_excludes {r t : Region} {addr : Nat} (sep : r.separate t)
    (inside : r.contains addr) : ¬ t.contains addr := by
  unfold Region.separate Region.contains at *
  omega

theorem locate_bounded {r : Region} {capacity k addr : Nat}
    (located : r.locate capacity k = some addr) : r.contains addr ∧ addr < capacity := by
  obtain ⟨inside, bound, rfl⟩ := locate_iff.mp located
  exact ⟨address_contains inside, bound⟩

theorem locate_of_within {r : Region} {capacity k : Nat}
    (within : r.within capacity) (inside : k < r.slots) :
    r.locate capacity k = some (r.base+k) := by
  unfold Region.within at within
  exact locate_iff.mpr ⟨inside, by omega, rfl⟩

theorem view_setCell {r : Region} {s : Stack α} {k : Nat} {cell : Cell α}
    (inside : k < r.slots) :
    view r (setCell s (r.base+k) cell) = put (view r s) k cell.value := by
  funext j
  by_cases eq : j = k
  · subst j
    simp [view, setCell, inside]
  · simp [view, setCell, put, eq]

def operandSlot : Operand → Nat
  | .copy k => k
  | .move k => k

def fetch (capacity : Nat) (r : Region) (copyable : α → Bool) (s : Stack α) :
    Operand → Option (α × Stack α)
  | .copy k => do
    let addr ← r.locate capacity k
    let value ← (s addr).value
    if copyable value then some (value, s) else none
  | .move k => do
    let addr ← r.locate capacity k
    let value ← (s addr).value
    return (value, setCell s addr .moved)

def init (capacity : Nat) (r : Region) (s : Stack α) (k : Nat) (v : α) :
    Option (Stack α) := do
  let addr ← r.locate capacity k
  match (s addr).value with
  | none => some (setCell s addr (.initialized v))
  | some _ => none

theorem fetch_copy_storage {capacity : Nat} {r : Region} {copyable : α → Bool}
    {s t : Stack α} {k : Nat} {v : α}
    (ran : fetch capacity r copyable s (.copy k) = some (v,t)) :
    r.locate capacity k = some (r.base+k) ∧ s (r.base+k) = .initialized v ∧
      copyable v = true ∧ t = s := by
  unfold fetch at ran
  obtain ⟨addr, located, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, _, rfl⟩ := locate_iff.mp located
  cases read : s (r.base+k) with
  | vacant => simp [read,Cell.value] at ran
  | moved => simp [read,Cell.value] at ran
  | initialized value =>
    by_cases legal : copyable value = true
    · simp [read,Cell.value,legal] at ran
      obtain ⟨rfl,rfl⟩ := ran
      exact ⟨located,rfl,legal,rfl⟩
    · simp [read,Cell.value,legal] at ran

theorem fetch_move_storage {capacity : Nat} {r : Region} {copyable : α → Bool}
    {s t : Stack α} {k : Nat} {v : α}
    (ran : fetch capacity r copyable s (.move k) = some (v,t)) :
    r.locate capacity k = some (r.base+k) ∧ s (r.base+k) = .initialized v ∧
      t = setCell s (r.base+k) .moved := by
  unfold fetch at ran
  obtain ⟨addr, located, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, _, rfl⟩ := locate_iff.mp located
  cases read : s (r.base+k) with
  | vacant => simp [read,Cell.value] at ran
  | moved => simp [read,Cell.value] at ran
  | initialized value =>
    simp [read,Cell.value] at ran
    obtain ⟨rfl,rfl⟩ := ran
    exact ⟨located,rfl,rfl⟩

theorem fetch_refines {capacity : Nat} {r : Region} {copyable : α → Bool}
    {s t : Stack α} {op : Operand} {v : α}
    (ran : fetch capacity r copyable s op = some (v,t)) :
    OperandRun copyable (view r s) op v (view r t) ∧
      ∀ addr, addr ≠ r.base + operandSlot op → t addr = s addr := by
  cases op with
  | copy k =>
    obtain ⟨located, read, legal, rfl⟩ := fetch_copy_storage ran
    obtain ⟨inside, _, _⟩ := locate_iff.mp located
    exact ⟨.copy (by simp [view,inside,read,Cell.value]) legal, fun _ _ => rfl⟩
  | move k =>
    obtain ⟨located, read, rfl⟩ := fetch_move_storage ran
    obtain ⟨inside, _, _⟩ := locate_iff.mp located
    constructor
    · rw [view_setCell inside]
      exact .move (by simp [view,inside,read,Cell.value])
    · intro addr diff
      change addr ≠ r.base+k at diff
      simp [setCell,diff]

theorem fetch_realizes {capacity : Nat} {r : Region} {copyable : α → Bool}
    {s : Stack α} {op : Operand} {v : α} {f : Frame α}
    (within : r.within capacity)
    (ran : OperandRun copyable (view r s) op v f) :
    ∃ t, fetch capacity r copyable s op = some (v,t) ∧ view r t = f := by
  cases ran with
  | @copy k _ got legal =>
    have inside : k < r.slots := by
      by_contra h
      simp [view,h] at got
    have actual : (s (r.base+k)).value = some v := by simpa [view,inside] using got
    exact ⟨s, by simp [fetch, locate_of_within within inside, actual, legal], rfl⟩
  | @move k _ got =>
    have inside : k < r.slots := by
      by_contra h
      simp [view,h] at got
    have actual : (s (r.base+k)).value = some v := by simpa [view,inside] using got
    exact ⟨setCell s (r.base+k) .moved,
      by simp [fetch, locate_of_within within inside, actual], view_setCell inside⟩

theorem init_storage {capacity : Nat} {r : Region} {s t : Stack α} {k : Nat} {v : α}
    (ran : init capacity r s k v = some t) :
    r.locate capacity k = some (r.base+k) ∧ (s (r.base+k)).value = none ∧
      t = setCell s (r.base+k) (.initialized v) := by
  unfold init at ran
  obtain ⟨addr, located, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, _, rfl⟩ := locate_iff.mp located
  cases read : (s (r.base+k)).value with
  | none =>
    simp [read] at ran
    subst t
    exact ⟨located,rfl,rfl⟩
  | some value => simp [read] at ran

theorem init_refines {capacity : Nat} {r : Region} {s t : Stack α} {k : Nat} {v : α}
    (ran : init capacity r s k v = some t) :
    view r s k = none ∧ view r t = put (view r s) k (some v) ∧
      ∀ addr, addr ≠ r.base+k → t addr = s addr := by
  obtain ⟨located, vacant, rfl⟩ := init_storage ran
  obtain ⟨inside, _, _⟩ := locate_iff.mp located
  exact ⟨by simp [view,inside,vacant],view_setCell inside,fun j diff => by simp [setCell,diff]⟩

def collect (capacity : Nat) (r : Region) (copyable : α → Bool) (s : Stack α) :
    List Operand → Option (List α × Stack α)
  | [] => some ([],s)
  | op :: ops => do
    let (v,t) ← fetch capacity r copyable s op
    let (vs,u) ← collect capacity r copyable t ops
    return (v :: vs,u)

theorem collect_refines {capacity : Nat} {r : Region} {copyable : α → Bool}
    {s t : Stack α} {ops : List Operand} {vs : List α}
    (ran : collect capacity r copyable s ops = some (vs,t)) :
    OperandRuns copyable (view r s) ops vs (view r t) ∧
      ∀ addr, (∀ k, .move k ∈ ops → addr ≠ r.base+k) → t addr = s addr := by
  induction ops generalizing s t vs with
  | nil =>
    simp [collect] at ran
    obtain ⟨rfl,rfl⟩ := ran
    exact ⟨.nil _,fun _ _ => rfl⟩
  | cons op ops ih =>
    unfold collect at ran
    obtain ⟨⟨v,u⟩,head,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨values,w⟩,tail,ran⟩ := Option.bind_eq_some_iff.mp ran
    change some (v :: values,w) = some (vs,t) at ran
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran)
    have ⟨headRun, headOther⟩ := fetch_refines head
    have ⟨tailRun, tailOther⟩ := ih tail
    refine ⟨.cons headRun tailRun, ?_⟩
    intro addr safe
    rw [tailOther addr (fun k hk => safe k (List.mem_cons_of_mem _ hk))]
    cases op with
    | copy k =>
      exact congrFun (fetch_copy_storage head).2.2.2 addr
    | move k => exact headOther addr (safe k (List.mem_cons_self ..))

theorem collect_realizes {capacity : Nat} {r : Region} {copyable : α → Bool}
    {s : Stack α} {ops : List Operand} {vs : List α} {f : Frame α}
    (within : r.within capacity)
    (ran : OperandRuns copyable (view r s) ops vs f) :
    ∃ t, collect capacity r copyable s ops = some (vs,t) ∧ view r t = f := by
  generalize startEq : view r s = start at ran
  induction ran generalizing s with
  | nil => exact ⟨s, rfl, startEq⟩
  | cons head tail ih =>
    rw [← startEq] at head
    obtain ⟨u, read, middle⟩ := fetch_realizes within head
    obtain ⟨t, more, result⟩ := ih middle
    exact ⟨t, by simp [collect,read,more], result⟩


def localCells (r : Region) (s : Stack α) : Stack α :=
  fun k => if k < r.slots then s (r.base+k) else .vacant

def splice (r : Region) (s locals : Stack α) : Stack α :=
  fun addr => if r.contains addr then locals (addr-r.base) else s addr

theorem splice_outside {r : Region} {s locals : Stack α} {addr : Nat}
    (outside : ¬ r.contains addr) : splice r s locals addr = s addr := by
  simp [splice,outside]

theorem splice_inside {r : Region} {s locals : Stack α} {k : Nat}
    (inside : k < r.slots) : splice r s locals (r.base+k) = locals k := by
  simp [splice,address_contains inside]

theorem view_localCells (r : Region) (s : Stack α) :
    view r s = fun k => (localCells r s k).value := by
  funext k
  by_cases inside : k < r.slots <;> simp [view,localCells,inside,Cell.value]

def argumentCells (vs : List α) : Stack α
  | 0 => .vacant
  | k+1 => match vs[k]? with
    | some v => .initialized v
    | none => .vacant

theorem argumentCells_refines (vs : List α) :
    (fun k => (argumentCells vs k).value) = args vs := by
  funext k
  cases k with
  | zero => simp [argumentCells,Cell.value]
  | succ k =>
    cases read : vs[k]? with
    | none =>
      have bound := List.getElem?_eq_none_iff.mp read
      simpa [argumentCells,read,Cell.value] using (args_scratch_empty vs (k+1) (by omega)).symm
    | some v => simpa [argumentCells,read,Cell.value] using (args_argument vs k v read).symm

def enter (r : Region) (s : Stack α) (vs : List α) : Option (Stack α) :=
  if vs.length < r.slots &&
      (List.range r.slots).all (fun k => (s (r.base+k)).isVacant)
  then some (splice r s (argumentCells vs))
  else none

theorem enter_refines {r : Region} {s entry : Stack α} {vs : List α}
    (ran : enter r s vs = some entry) :
    view r entry = args vs ∧
      (∀ addr, ¬ r.contains addr → entry addr = s addr) ∧
      (∀ k, k < r.slots → s (r.base+k) = .vacant) := by
  unfold enter at ran
  split at ran
  · rename_i checks
    simp only [Bool.and_eq_true, decide_eq_true_eq] at checks
    obtain ⟨fits, fresh⟩ := checks
    simp at ran
    subst entry
    refine ⟨?_,fun _ outside => splice_outside outside,?_⟩
    · funext k
      by_cases inside : k < r.slots
      · have point := congrFun (argumentCells_refines vs) k
        simpa [view,inside,splice_inside inside] using point
      · simp [view,inside,args_scratch_empty vs k (by omega)]
    · intro k inside
      have vacant := List.all_eq_true.mp fresh k (List.mem_range.mpr inside)
      cases cell : s (r.base+k) <;> simp_all [Cell.isVacant]
  · simp at ran

/-- The body sees only its own slots, indexed from zero. The stack splice
    installs its local updates inside that frame. Slot zero is then moved
    into the caller's checked destination. -/
def call (capacity : Nat) (caller callee : Region) (copyable : α → Bool)
    (runBody : μ → Stack α → Option (μ × Stack α)) (before : μ) (s : Stack α)
    (ops : List Operand) (dest : Nat) : Option (μ × Stack α) := do
  if caller.within capacity ∧ callee.within capacity ∧ caller.separate callee then
    let (vs,middle) ← collect capacity caller copyable s ops
    let entry ← enter callee middle vs
    let (after,locals) ← runBody before (localCells callee entry)
    let (ret,movedReturn) ← fetch capacity callee copyable (splice callee entry locals) (.move 0)
    let done ← init capacity caller movedReturn dest ret
    return (after,done)
  else none

/-- The body premise concerns the local execution supplied to this call. It
    connects an initialized physical return with the given source relation. -/
theorem call_refines {capacity : Nat} {caller callee : Region} {copyable : α → Bool}
    {runBody : μ → Stack α → Option (μ × Stack α)} {body : μ → Frame α → μ → α → Prop}
    (bodySound : ∀ before input after locals ret,
      runBody before input = some (after,locals) → (locals 0).value = some ret →
      body before (fun k => (input k).value) after ret)
    {before after : μ} {s done : Stack α} {ops : List Operand} {dest : Nat}
    (ran : call capacity caller callee copyable runBody before s ops dest = some (after,done)) :
    Call copyable body before (view caller s) ops dest after (view caller done) ∧
      (∀ addr, ¬ callee.contains addr → addr ≠ caller.base+dest →
        (∀ k, .move k ∈ ops → addr ≠ caller.base+k) → done addr = s addr) ∧
      ∃ ret, view caller done dest = some ret ∧
        done (caller.base+dest) = .initialized ret ∧ done callee.base = .moved := by
  unfold call at ran
  split at ran
  · rename_i layouts
    obtain ⟨_, _, separate⟩ := layouts
    obtain ⟨⟨vs,middle⟩, gotArgs, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨entry, entered, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨effect,locals⟩, returned, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨ret,movedReturn⟩, loaded, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨written, stored, ran⟩ := Option.bind_eq_some_iff.mp ran
    change some (effect,written) = some (after,done) at ran
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran)
    obtain ⟨arguments, argsOutside⟩ := collect_refines gotArgs
    obtain ⟨argsView, entryOutside, _⟩ := enter_refines entered
    obtain ⟨_, retOutside⟩ := fetch_refines loaded
    obtain ⟨vacant, result, resultOutside⟩ := init_refines stored
    obtain ⟨location, actualRet, returnStorage⟩ := fetch_move_storage loaded
    obtain ⟨zeroIn, _, _⟩ := locate_iff.mp location
    rw [splice_inside zeroIn] at actualRet
    have retValue : (locals 0).value = some ret := by simp [actualRet,Cell.value]
    have bodyRan := bodySound before _ effect locals ret returned retValue
    rw [← view_localCells, argsView] at bodyRan
    have outsideCallee (addr : Nat) (outside : ¬ callee.contains addr) :
        movedReturn addr = middle addr := by
      have diff : addr ≠ callee.base + operandSlot (.move 0) := by
        intro same
        apply outside
        rw [same]
        exact address_contains zeroIn
      rw [retOutside addr diff, splice_outside outside, entryOutside addr outside]
    have callerView : view caller movedReturn = view caller middle := by
      funext k
      by_cases inside : k < caller.slots
      · simp [view,inside,outsideCallee _ (separate_excludes separate (address_contains inside))]
      · simp [view,inside]
    rw [callerView] at vacant result
    refine ⟨?_, ?_, ret, ?_, ?_, ?_⟩
    · rw [result]
      exact .returned arguments bodyRan vacant
    · intro addr outside other safe
      rw [resultOutside addr other, outsideCallee addr outside, argsOutside addr safe]
    · simp [result]
    · obtain ⟨_, _, storage⟩ := init_storage stored
      simp [storage,setCell]
    · obtain ⟨destination, _, _⟩ := init_storage stored
      obtain ⟨destIn, _, _⟩ := locate_iff.mp destination
      have returnIn : callee.contains callee.base := by simpa using address_contains zeroIn
      have different : callee.base ≠ caller.base+dest := by
        intro same
        rw [same] at returnIn
        exact separate_excludes separate (address_contains destIn) returnIn
      rw [resultOutside _ different, returnStorage]
      simp [setCell]
  · simp at ran

end RegexRel.SourceMatch.Trust.NativeFrame14
