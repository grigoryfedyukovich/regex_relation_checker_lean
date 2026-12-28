module

public import RegexRel.SourceMatch.Trust.NativeUseSearchKey14
public import RegexRel.SourceRelation.Checked.CapturedKeys14
public import RegexRel.SourceRelation.Checked.KeyServices14

/-! The library insertion service supplies its active key addresses.
The derived Hash and Eq bodies project each field from those physical
keys. The product equality skips the right field after a left miss.
The decision depends on membership, independently of hash collisions. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchVisited14

open NativeDomainOwners14 (State)
open NativeUseSearchKey14 (At KeyByte)
open NativeUseSearchSubset14 (subset SubsetAt subset_exact)
open RustSearchMachine (Query Key)
open RustSearchStorage (Store keyEq)
open SourceRelation.Checked.CapturedKeys14 (Program Image EqualityReceipt)
open SourceRelation.Checked

def unary (s : State) (base index : Nat) : Option (List Nat) :=
  if index = 0 then subset s base else none

def product (s : State) (base : Nat) : Nat → Option (List Nat)
  | 0 => subset s base
  | 1 => subset s (base+24)
  | _ => none

def equal (p : Program) (s : State) (a b : Nat) : Query → Option EqualityReceipt
  | .single _ => do
    let x ← unary s a p.uEqL
    let y ← unary s b p.uEqR
    return ⟨decide (x = y),[0,1]⟩
  | .product _ _ _ => do
    let x ← product s a p.pEqLL
    let y ← product s b p.pEqLR
    if x = y then
      guard (p.pEqTrue == 2)
      let x ← product s a p.pEqRL
      let y ← product s b p.pEqRR
      return ⟨decide (x = y),[0,1,2,4]⟩
    else
      guard (p.pEqFalse == 3)
      return ⟨false,[0,1,3,4]⟩

def hash (p : Program) (service : KeyServices14.Service) (s : State) (base : Nat) : Query → Option UInt64
  | .single _ => do
    let ids ← unary s base p.uHash
    return service.hash service.seed ids
  | .product _ _ _ => do
    let first ← product s base p.pHashL
    let second ← product s base p.pHashR
    return service.hash (service.hash service.seed first) second

def hashKey (service : KeyServices14.Service) : (query : Query) → Key query → UInt64
  | .single _, ids => service.hash service.seed ids
  | .product _ _ _, (first,second) => service.hash (service.hash service.seed first) second

theorem hash_exact {rows : List String} (im : Image rows) (service : KeyServices14.Service)
    {query : Query} {s : State} {base : Nat} {key : Key query} (held : At query s base key) :
    hash im.program service s base query = some (hashKey service query key) := by
  rw [im.exactProgram]
  cases query with
  | single g =>
    simp [hash,hashKey,unary,SourceRelation.Checked.CapturedKeys14.canonical,
      subset_exact held]
  | product k l r =>
    obtain ⟨a,b⟩ := key
    obtain ⟨first,second⟩ := held
    simp [hash,hashKey,product,SourceRelation.Checked.CapturedKeys14.canonical,
      subset_exact first,subset_exact second]

theorem unary_equal {rows : List String} (im : Image rows) {g : RustNfaArena.Nfa}
    {s : State} {a b : Nat} {x y : List Nat} (first : SubsetAt s a x) (second : SubsetAt s b y) :
    equal im.program s a b (.single g) =
      SourceRelation.Checked.CapturedKeys14.eqUnary im.program x y := by
  rw [im.exactProgram,SourceRelation.Checked.CapturedKeys14.eq_unary_exact]
  simp [equal,unary,SourceRelation.Checked.CapturedKeys14.canonical,subset_exact first,subset_exact second]

theorem product_left_miss {rows : List String} (im : Image rows)
    {k : RustSearchMachine.ProductQuery} {g h : RustNfaArena.Nfa}
    {s : State} {a b : Nat} {x y : List Nat}
    (first : SubsetAt s a x) (second : SubsetAt s b y) (different : x ≠ y) :
    equal im.program s a b (.product k g h) = some ⟨false,[0,1,3,4]⟩ := by
  rw [im.exactProgram]
  simp [equal,product,SourceRelation.Checked.CapturedKeys14.canonical,
    subset_exact first,subset_exact second,different,guard]

theorem product_equal {rows : List String} (im : Image rows)
    {k : RustSearchMachine.ProductQuery} {g h : RustNfaArena.Nfa}
    {s : State} {a b : Nat} {x y : Key (.product k g h)}
    (first : At (.product k g h) s a x) (second : At (.product k g h) s b y) :
    equal im.program s a b (.product k g h) =
      SourceRelation.Checked.CapturedKeys14.eqProduct im.program x y := by
  obtain ⟨xl,xr⟩ := x
  obtain ⟨yl,yr⟩ := y
  obtain ⟨aLeft,aRight⟩ := first
  obtain ⟨bLeft,bRight⟩ := second
  by_cases same : xl = yl
  · subst yl
    rw [im.exactProgram,SourceRelation.Checked.CapturedKeys14.eq_product_exact]
    simp [equal,product,SourceRelation.Checked.CapturedKeys14.canonical,guard,
      subset_exact aLeft,subset_exact bLeft,subset_exact aRight,subset_exact bRight]
  · rw [product_left_miss im aLeft bLeft same,im.exactProgram,
      SourceRelation.Checked.CapturedKeys14.eq_product_exact]
    simp [same]

theorem equal_bit {rows : List String} (im : Image rows)
    {query : Query} {s : State} {a b : Nat} {x y : Key query}
    (first : At query s a x) (second : At query s b y) :
    (equal im.program s a b query).map EqualityReceipt.bit = some (keyEq query x y) := by
  cases query with
  | single g =>
    rw [unary_equal im first second,im.exactProgram,SourceRelation.Checked.CapturedKeys14.eq_unary_exact]
    rfl
  | product k g h =>
    rw [product_equal im first second,im.exactProgram,SourceRelation.Checked.CapturedKeys14.eq_product_exact]
    rfl

theorem equal_semantic {rows : List String} (im : Image rows)
    {query : Query} {s : State} {a b : Nat} {x y : Key query}
    (first : At query s a x) (second : At query s b y)
    (xValid : RustSearchMachine.Valid query x) (yValid : RustSearchMachine.Valid query y) :
    (equal im.program s a b query).map EqualityReceipt.bit = some true ↔
      RustSearchMachine.meaning query x = RustSearchMachine.meaning query y := by
  rw [equal_bit im first second,Option.some.injEq,RustSearchStorage.complete_key_eq,
    RustSearchMachine.key_eq_iff_state_sets_eq query x y xValid yValid]

inductive Cells (query : Query) (s : State) : List Nat → List (Key query) → Prop where
  | nil : Cells query s [] []
  | cons {address : Nat} {key : Key query} {addresses : List Nat} {keys : List (Key query)} :
      At query s address key → Cells query s addresses keys →
      Cells query s (address::addresses) (key::keys)

theorem cells_frame {query : Query} {s t : State} {addresses : List Nat} {keys : List (Key query)}
    (cells : Cells query s addresses keys)
    (same : ∀ a ∈ addresses, ∀ p, KeyByte query s a p → t.bytes p = s.bytes p) :
    Cells query t addresses keys := by
  induction cells with
  | nil => exact .nil
  | cons first _ ih =>
    exact .cons (NativeUseSearchKey14.key_frame first (fun p within => same _ (by simp) p within))
      (ih (fun a member => same a (List.mem_cons_of_mem _ member)))

theorem cells_append {query : Query} {s : State} {addresses : List Nat} {keys : List (Key query)}
    {a : Nat} {key : Key query} (cells : Cells query s addresses keys) (new : At query s a key) :
    Cells query s (addresses++[a]) (keys++[key]) := by
  induction cells with
  | nil => exact .cons new .nil
  | cons head _ ih => exact .cons head ih

def probe (p : Program) (service : KeyServices14.Service) (s : State) (query : Query) (candidate : Nat)
    (tag : UInt64) : List Nat → Option Bool
  | [] => some false
  | first::rest => do
    let here ← hash p service s first query
    if here = tag then
      let receipt ← equal p s candidate first query
      if receipt.bit then return true else probe p service s query candidate tag rest
    else probe p service s query candidate tag rest

theorem probe_exact {rows : List String} (im : Image rows) (service : KeyServices14.Service)
    {query : Query} {s : State} {candidate : Nat} {key : Key query} {addresses : List Nat}
    {keys : List (Key query)} (known : At query s candidate key) (cells : Cells query s addresses keys) :
    probe im.program service s query candidate (hashKey service query key) addresses =
      some (keys.any (keyEq query key)) := by
  induction cells with
  | nil => rfl
  | @cons address seen addresses keys first _ ih =>
    have reachedHash := hash_exact im service first
    have reachedEquality := equal_bit im known first
    cases eqResult : equal im.program s candidate address query with
    | none => simp [eqResult] at reachedEquality
    | some receipt =>
      have bit : receipt.bit = keyEq query key seen := by simpa [eqResult] using reachedEquality
      by_cases same : key = seen
      · subst seen
        have hit : keyEq query key key = true := (RustSearchStorage.complete_key_eq _ _ _).mpr rfl
        simp [probe,reachedHash,eqResult,bit,hit]
      · have miss : keyEq query key seen = false := Bool.eq_false_iff.mpr
          (fun hit => same ((RustSearchStorage.complete_key_eq _ _ _).mp hit))
        by_cases collision : hashKey service query seen = hashKey service query key <;>
          simp [probe,reachedHash,eqResult,bit,miss,collision,ih]

def lookup (p : Program) (service : KeyServices14.Service) (s : State) (query : Query)
    (candidate : Nat) (addresses : List Nat) : Option Bool := do
  let tag ← hash p service s candidate query
  probe p service s query candidate tag addresses

theorem lookup_exact {rows : List String} (im : Image rows) (service : KeyServices14.Service)
    {query : Query} {s : State} {candidate : Nat} {key : Key query} {addresses : List Nat}
    {keys : List (Key query)} (known : At query s candidate key) (cells : Cells query s addresses keys) :
    lookup im.program service s query candidate addresses = some (keys.any (keyEq query key)) := by
  simp [lookup,hash_exact im service known,probe_exact im service known cells]

def insert (p : Program) (service : KeyServices14.Service) (s : State) (query : Query)
    (candidate : Nat) (addresses : List Nat) : Option (Bool × List Nat) := do
  let seen ← lookup p service s query candidate addresses
  return (!seen,if seen then addresses else addresses++[candidate])

/-- The bucket address sequence is the library service's enumeration.
    Its order need only be a permutation of the logical visited keys. -/
structure VisitedAt (s : State) (query : Query) (addresses : List Nat) (visited : List (Key query)) :
    Prop where
  entries : ∃ keys, Cells query s addresses keys ∧ keys.Perm visited

theorem VisitedAt.frame {query : Query} {s t : State} {addresses : List Nat}
    {visited : List (Key query)} (held : VisitedAt s query addresses visited)
    (same : ∀ a ∈ addresses, ∀ p, KeyByte query s a p → t.bytes p = s.bytes p) :
    VisitedAt t query addresses visited := by
  obtain ⟨keys,cells,perm⟩ := held.entries
  exact ⟨⟨keys,cells_frame cells same,perm⟩⟩

theorem contains_exact {rows : List String} (im : Image rows) (service : KeyServices14.Service)
    {query : Query} {s : State} {candidate : Nat} {key : Key query} {addresses : List Nat}
    {store : Store query} (known : At query s candidate key)
    (visited : VisitedAt s query addresses store.visited) :
    lookup im.program service s query candidate addresses = some (RustSearchStorage.visitedLookup store key) := by
  obtain ⟨keys,cells,perm⟩ := visited.entries
  rw [lookup_exact im service known cells]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [RustSearchStorage.visited_lookup_exact,List.any_eq_true,RustSearchStorage.complete_key_eq,perm.mem_iff]

theorem contains_semantic {rows : List String} (im : Image rows) (service : KeyServices14.Service)
    {query : Query} {s : State} {candidate : Nat} {key : Key query} {addresses : List Nat}
    {store : Store query} (known : At query s candidate key)
    (visited : VisitedAt s query addresses store.visited)
    (valid : RustSearchMachine.Valid query key)
    (admitted : ∀ k ∈ store.visited, RustSearchMachine.Valid query k) :
    lookup im.program service s query candidate addresses = some true ↔
      RustSearchMachine.meaning query key ∈ store.visited.map (RustSearchMachine.meaning query) := by
  rw [contains_exact im service known visited,Option.some.injEq,RustSearchStorage.visited_lookup_exact]
  refine ⟨fun member => List.mem_map_of_mem member,?_⟩
  intro semantic
  obtain ⟨old,member,same⟩ := List.mem_map.mp semantic
  have exactKey := (RustSearchMachine.key_eq_iff_state_sets_eq query old key (admitted old member) valid).mpr same
  exact exactKey ▸ member

theorem insert_exact {rows : List String} (im : Image rows) (service : KeyServices14.Service)
    {query : Query} {s : State} {candidate : Nat} {key : Key query} {addresses : List Nat}
    {store : Store query} (known : At query s candidate key)
    (visited : VisitedAt s query addresses store.visited) :
    ∃ fresh next cells, insert im.program service s query candidate addresses = some (fresh,cells) ∧
      next = (if fresh then store.visited++[key] else store.visited) ∧
      (fresh = true ↔ key ∉ store.visited) ∧ VisitedAt s query cells next := by
  obtain ⟨keys,reached,perm⟩ := visited.entries
  have selected := contains_exact im service known visited
  by_cases seen : key ∈ store.visited
  · have yes := (RustSearchStorage.visited_lookup_exact store key).mpr seen
    exact ⟨false,store.visited,addresses,by simp [insert,selected,yes],rfl,by simp [seen],visited⟩
  · have no : RustSearchStorage.visitedLookup store key = false := Bool.eq_false_iff.mpr
      (fun yes => seen ((RustSearchStorage.visited_lookup_exact store key).mp yes))
    exact ⟨true,store.visited++[key],addresses++[candidate],by simp [insert,selected,no],
      rfl,by simp [seen],⟨⟨keys++[key],cells_append reached known,perm.append_right _⟩⟩⟩

theorem insert_duplicate {rows : List String} (im : Image rows) (service : KeyServices14.Service)
    {query : Query} {s : State} {candidate : Nat} {key : Key query} {addresses : List Nat}
    {store : Store query} (known : At query s candidate key)
    (visited : VisitedAt s query addresses store.visited) (member : key ∈ store.visited) :
    insert im.program service s query candidate addresses = some (false,addresses) := by
  simp [insert,contains_exact im service known visited,
    (RustSearchStorage.visited_lookup_exact _ _).mpr member]

theorem insert_fresh {rows : List String} (im : Image rows) (service : KeyServices14.Service)
    {query : Query} {s : State} {candidate : Nat} {key : Key query} {addresses : List Nat}
    {store : Store query} (known : At query s candidate key)
    (visited : VisitedAt s query addresses store.visited) (new : key ∉ store.visited) :
    insert im.program service s query candidate addresses = some (true,addresses++[candidate]) ∧
      VisitedAt s query (addresses++[candidate]) (store.visited++[key]) := by
  obtain ⟨keys,cells,perm⟩ := visited.entries
  have miss : RustSearchStorage.visitedLookup store key = false :=
    Bool.eq_false_iff.mpr (fun yes => new ((RustSearchStorage.visited_lookup_exact _ _).mp yes))
  exact ⟨by simp [insert,contains_exact im service known visited,miss],
    ⟨⟨keys++[key],cells_append cells known,perm.append_right _⟩⟩⟩

end RegexRel.SourceMatch.Trust.NativeUseSearchVisited14
