module

public import RegexRel.MatchRelD1Updates
public import RegexRel.MatchRelD1Hash

@[expose] public section
namespace RegexRel.MatchRelD1MirIntern

open RustResidualMatch (findState intern)

variable {K M : Type}

structure Store (K M : Type) where
  ids : M
  states : List K

structure Callees (K M : Type) where
  get : M → K → Option Nat
  insert : M → K → Nat → M
  cloneKey : K → K
  push : List K → K → List K

structure Laws [DecidableEq K] (ops : Callees K M) : Prop where
  inserted : ∀ ids (key query : K) value,
    ops.get (ops.insert ids key value) query = if query = key then some value else ops.get ids query
  cloned : ∀ key, ops.cloneKey key = key
  pushed : ∀ states key, ops.push states key = states ++ [key]

def Rep [DecidableEq K] (ops : Callees K M) (s : Store K M) : Prop :=
  ∀ key, ops.get s.ids key = findState s.states key

inductive Slot where
  | oldLength | cap
  deriving DecidableEq

def Slot.pick (which : Slot) (oldLength cap : Nat) : Nat :=
  match which with
  | .oldLength => oldLength
  | .cap => cap

structure Control where
  inclusive : Bool
  refuseWhen : Bool
  hitReturnsExisting : Bool
  insertValue : Slot
  freshValue : Slot
  deriving DecidableEq

def pinnedControl : Control := ⟨true, true, true, .oldLength, .oldLength⟩

/-- The caller observes the option result and both pieces of storage.
    Allocation, structural key equality and cloning are supplied callees. -/
def Control.run (control : Control) (ops : Callees K M) (old : Store K M)
    (key : K) (cap : Nat) : Option Nat × Store K M :=
  match ops.get old.ids key with
  | some hit => (some (if control.hitReturnsExisting then hit else cap), old)
  | none =>
    let length := old.states.length
    let full := if control.inclusive then decide (cap ≤ length) else decide (cap < length)
    if full = control.refuseWhen then (none, old)
    else
      let states := ops.push old.states (ops.cloneKey key)
      let ids := ops.insert old.ids key (control.insertValue.pick length cap)
      (some (control.freshValue.pick length cap), ⟨ids, states⟩)

def project (out : Option Nat × Store K M) : Option (Nat × List K) :=
  out.1.map (fun id => (id, out.2.states))

theorem findState_append_fresh [DecidableEq K] (states : List K) (key query : K)
    (fresh : findState states key = none) :
    findState (states ++ [key]) query =
      if query = key then some states.length else findState states query := by
  by_cases same : query = key
  · subst query
    simp [findState, List.findIdx?_append, List.findIdx?_singleton, show
      states.findIdx? (fun x => decide (x = key)) = none from fresh]
  · simp [findState, List.findIdx?_append, List.findIdx?_singleton, Ne.symm same]
    exact fun h => (same h).elim

/-- A miss checks the pre-push length. A hit and an exhausted-capacity
    miss return the original map and vector. Fresh insertion preserves
    the map's exact inverse-index relation. -/
theorem pinned_intern_exact [DecidableEq K] (ops : Callees K M) (laws : Laws ops)
    (old : Store K M) (rep : Rep ops old) (key : K) (cap : Nat) :
    let out := pinnedControl.run ops old key cap
    project out = intern old.states key cap ∧ Rep ops out.2 := by
  cases found : findState old.states key with
  | some i =>
    simpa [Control.run, project, pinnedControl, intern, rep key, found] using rep
  | none =>
    by_cases full : cap ≤ old.states.length
    · simpa [Control.run, project, pinnedControl, intern, rep key, found, full] using rep
    · simp only [Control.run, project, pinnedControl, rep key, found, intern, ↓reduceIte,
        decide_eq_true_eq, full, Slot.pick, laws.cloned, laws.pushed, Option.map_some, true_and]
      intro query
      rw [laws.inserted, rep query, findState_append_fresh old.states key query found]

theorem pinned_hit_unchanged [DecidableEq K] (ops : Callees K M) (old : Store K M)
    (rep : Rep ops old) (key : K) (cap id : Nat) (hit : findState old.states key = some id) :
    pinnedControl.run ops old key cap = (some id, old) := by
  simp [Control.run, pinnedControl, rep key, hit]

theorem pinned_refusal_unchanged [DecidableEq K] (ops : Callees K M) (old : Store K M)
    (rep : Rep ops old) (key : K) (cap : Nat) (fresh : key ∉ old.states)
    (full : cap ≤ old.states.length) :
    pinnedControl.run ops old key cap = (none, old) := by
  simp [Control.run, pinnedControl, rep key, (RustResidualMatch.findState_miss ..).mpr fresh, full]

theorem pinned_fresh_exact [DecidableEq K] (ops : Callees K M) (laws : Laws ops) (old : Store K M)
    (rep : Rep ops old) (key : K) (cap : Nat) (fresh : key ∉ old.states)
    (fits : old.states.length < cap) :
    pinnedControl.run ops old key cap =
      (some old.states.length, ⟨ops.insert old.ids key old.states.length, old.states ++ [key]⟩) := by
  simp [Control.run, pinnedControl, Slot.pick, rep key, (RustResidualMatch.findState_miss ..).mpr fresh,
    Nat.not_le_of_gt fits, laws.cloned, laws.pushed]

def functionalCallees [DecidableEq K] : Callees K (K → Option Nat) :=
  ⟨fun ids key => ids key, fun ids key value query => if query = key then some value else ids query,
    id, fun states key => states ++ [key]⟩

theorem functionalLaws [DecidableEq K] : Laws (functionalCallees (K := K)) :=
  ⟨fun _ _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- A collision bucket checks the entire key. Prepending a new row provides
    the same observable lookup as map insertion. -/
def bucketCallees [DecidableEq K] (hash : K → UInt64) :
    Callees K (List (RustResidualCache.Entry K Nat)) :=
  ⟨fun ids key => RustResidualCache.lookup hash key ids,
    fun ids key value => ⟨hash key, key, value⟩ :: ids,
    id, fun states key => states ++ [key]⟩

theorem bucketLaws [DecidableEq K] (hash : K → UInt64) : Laws (bucketCallees hash) := by
  refine ⟨?_, fun _ => rfl, fun _ _ => rfl⟩
  intro ids key query value
  by_cases same : query = key
  · subst query
    simp [bucketCallees, RustResidualCache.lookup]
  · simp [bucketCallees, RustResidualCache.lookup, same, Ne.symm same]

end RegexRel.MatchRelD1MirIntern
