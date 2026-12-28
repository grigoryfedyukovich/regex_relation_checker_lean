module

public import RegexRel.SourceRelation.Checked.CallRoute
public import RegexRel.SourceRelation.Checked.Reach11
public import RegexRel.SourceMatch.Trust.MirBorrow14

/-! The six actual derived SubsetKey/ProductKey Clone, Hash and PartialEq
bodies. Field selection, ownership, short-circuiting and the sequence of
calls on one mutable hash state are explicit. Vec clone, equality and
hash are value service contracts; the concrete hash-table probing order
and allocation implementation remain E3/E4. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.CapturedKeys14

open SourceMatch SourceMatch.Trust
open PublicPin (Body Bound)
open MirBorrow14 (Cell Ref fresh borrow read release write)
abbrev Subset := List Nat
abbrev Pair := Subset × Subset

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

structure Program where
  uClone : Nat
  uHash : Nat
  uEqL : Nat
  uEqR : Nat
  pCloneL : Nat
  pCloneR : Nat
  pHashL : Nat
  pHashR : Nat
  pEqLL : Nat
  pEqLR : Nat
  pEqRL : Nat
  pEqRR : Nat
  pEqFalse : Nat
  pEqTrue : Nat
  deriving DecidableEq, Repr

def canonical : Program := ⟨0,0,0,0,0,1,0,1,0,0,1,1,3,2⟩

def addresses : List Nat := [5920,5999,6022,6058,6112,6128]

def readProgram (rows : List String) : Option Program := do
  let [uc,uh,uel,uer,pcl,pcr,phl,phr,pell,pelr,perl,perr,no,yes] ← CallRoute.lines rows.toArray
    [(6065,"        _3 = &((*_1).§: std::vec::Vec<usize>);"),
     (6119,"        _3 = &((*_1).§: std::vec::Vec<usize>);"),
     (6136,"        _3 = &((*_1).§: std::vec::Vec<usize>);"),
     (6137,"        _4 = &((*_2).§: std::vec::Vec<usize>);"),
     (5929,"        _3 = &((*_1).§: std::vec::Vec<usize>);"),
     (5934,"        _5 = &((*_1).§: std::vec::Vec<usize>);"),
     (6008,"        _4 = &((*_1).§: std::vec::Vec<usize>);"),
     (6013,"        _5 = &((*_1).§: std::vec::Vec<usize>);"),
     (6033,"        _4 = &((*_1).§: std::vec::Vec<usize>);"),
     (6034,"        _5 = &((*_2).§: std::vec::Vec<usize>);"),
     (6043,"        _6 = &((*_1).§: std::vec::Vec<usize>);"),
     (6044,"        _7 = &((*_2).§: std::vec::Vec<usize>);"),
     (6039,"        switchInt(move _3) -> [0: bb§, otherwise: bb§];")] | none
  return ⟨uc,uh,uel,uer,pcl,pcr,phl,phr,pell,pelr,perl,perr,no,yes⟩

structure Image (rows : List String) where
  bodies : List Body
  selected : addresses.mapM (Reach11.bodyAt false) = some bodies
  bound : ∀ b ∈ bodies, Bound b rows
  program : Program
  decoded : readProgram rows = some program
  exactProgram : program = canonical

def load (rows : List String) : Option (Image rows) := do
  match s : addresses.mapM (Reach11.bodyAt false) with
  | none => none
  | some bodies =>
    if b : bodies.all (fun body => body.check rows) = true then
      match d : readProgram rows with
      | none => none
      | some program =>
        if e : program = canonical then
          return ⟨bodies,s,fun body mem => Body.check_iff.mp (List.all_eq_true.mp b body mem),program,d,e⟩
        else none
    else none

def unaryField (key : Subset) (slot : Nat) : Option Subset :=
  if slot == 0 then some key else none

def productField (key : Pair) : Nat → Option Subset
  | 0 => some key.1
  | 1 => some key.2
  | _ => none

def readUnary (c : Cell Subset) (r : Ref) (slot : Nat) : Option Subset :=
  (MirBorrow14.read c r).bind (fun value => unaryField value slot)

def readProduct (c : Cell Pair) (r : Ref) (slot : Nat) : Option Subset :=
  (MirBorrow14.read c r).bind (fun value => productField value slot)

def cloneUnary (p : Program) (key : Subset) : Option Subset := do
  let (r,c) ← borrow (fresh 10 key) .shared
  let x ← readUnary c r p.uClone
  let frame := MirFrame14.put MirFrame14.empty 2 (some x)
  let (payload,after) ← MirFrame14.fetch (fun _ => false) frame (.move 2)
  guard (after 2).isNone
  let _ ← release c r
  return payload

def cloneProduct (p : Program) (key : Pair) : Option Pair := do
  let (r,c) ← borrow (fresh 10 key) .shared
  let x ← readProduct c r p.pCloneL
  let y ← readProduct c r p.pCloneR
  let frame := MirFrame14.put (MirFrame14.put MirFrame14.empty 2 (some x)) 4 (some y)
  let ([left,right],after) ← MirFrame14.collect (fun _ => false) frame [.move 2,.move 4] | none
  guard ((after 2).isNone && (after 4).isNone)
  let _ ← release c r
  return (left,right)

theorem clone_unary_exact (key : Subset) : cloneUnary canonical key = some key := rfl

theorem clone_product_exact (key : Pair) : cloneProduct canonical key = some key := by cases key; rfl

structure EqualityReceipt where
  bit : Bool
  blocks : List Nat
  deriving DecidableEq, Repr

def eqUnary (p : Program) (left right : Subset) : Option EqualityReceipt := do
  let (a,l) ← borrow (fresh 10 left) .shared
  let (b,r) ← borrow (fresh 11 right) .shared
  let x ← readUnary l a p.uEqL
  let y ← readUnary r b p.uEqR
  let _ ← release l a
  let _ ← release r b
  return ⟨decide (x = y),[0,1]⟩

def eqProduct (p : Program) (left right : Pair) : Option EqualityReceipt := do
  let (a,l) ← borrow (fresh 10 left) .shared
  let (b,r) ← borrow (fresh 11 right) .shared
  let x ← readProduct l a p.pEqLL
  let y ← readProduct r b p.pEqLR
  if x = y then
    guard (p.pEqTrue == 2)
    let x ← readProduct l a p.pEqRL
    let y ← readProduct r b p.pEqRR
    let _ ← release l a
    let _ ← release r b
    return ⟨decide (x = y),[0,1,2,4]⟩
  else
    guard (p.pEqFalse == 3)
    let _ ← release l a
    let _ ← release r b
    return ⟨false,[0,1,3,4]⟩

theorem eq_unary_exact (left right : Subset) :
    eqUnary canonical left right = some ⟨decide (left = right),[0,1]⟩ := rfl

theorem eq_product_exact (left right : Pair) :
    eqProduct canonical left right =
      some ⟨decide (left = right),if left.1 = right.1 then [0,1,2,4] else [0,1,3,4]⟩ := by
  rcases left with ⟨a,b⟩; rcases right with ⟨c,d⟩
  change (if a = c then some (EqualityReceipt.mk (decide (b=d)) [0,1,2,4]) else some (EqualityReceipt.mk false [0,1,3,4])) = _
  by_cases h : a = c <;> simp [h,Prod.mk.injEq]

/-- The callback is the E3 value effect of Vec::hash on the mutable
hasher. No collision freeness, specific native hash or probe order
is assumed. Both Product fields update the same live owner. -/
def hashUnary (p : Program) (service : H → Subset → H) (seed : H) (key : Subset) : Option H := do
  let (r,c) ← borrow (fresh 10 key) .shared
  let (h,root) ← borrow (fresh 11 seed) .exclusive
  let x ← readUnary c r p.uHash
  let value ← MirBorrow14.read root h
  let root ← write root h (service value x)
  let result ← MirBorrow14.read root h
  let _ ← release c r
  let _ ← release root h
  return result

def hashProduct (p : Program) (service : H → Subset → H) (seed : H) (key : Pair) : Option H := do
  let (r,c) ← borrow (fresh 10 key) .shared
  let (h,root) ← borrow (fresh 11 seed) .exclusive
  let x ← readProduct c r p.pHashL
  let value ← MirBorrow14.read root h
  let root ← write root h (service value x)
  let y ← readProduct c r p.pHashR
  let value ← MirBorrow14.read root h
  let root ← write root h (service value y)
  let result ← MirBorrow14.read root h
  let _ ← release c r
  let _ ← release root h
  return result

theorem hash_unary_exact (service : H → Subset → H) (seed : H) (key : Subset) :
    hashUnary canonical service seed key = some (service seed key) := rfl

theorem hash_product_exact (service : H → Subset → H) (seed : H) (key : Pair) :
    hashProduct canonical service seed key = some (service (service seed key.1) key.2) := rfl

theorem unary_hash_coherent (service : H → Subset → H) (seed : H) (a b : Subset) (row : EqualityReceipt)
    (equal : eqUnary canonical a b = some row) (yes : row.bit = true) :
    hashUnary canonical service seed a = hashUnary canonical service seed b := by
  rw [eq_unary_exact] at equal
  cases equal
  have := of_decide_eq_true yes
  subst b
  rfl

theorem product_hash_coherent (service : H → Subset → H) (seed : H) (a b : Pair) (row : EqualityReceipt)
    (equal : eqProduct canonical a b = some row) (yes : row.bit = true) :
    hashProduct canonical service seed a = hashProduct canonical service seed b := by
  rw [eq_product_exact] at equal
  cases equal
  have := of_decide_eq_true yes
  subst b
  rfl

end RegexRel.SourceRelation.Checked.CapturedKeys14
