import RegexRel.OneReader.ParserGroup
import RegexRel.OneReader.ClosedCatalog

/-! Value-store convention for a synchronous call. Give the callee fresh
local slots below every shifted caller root. Logical roots are translated
under every constructor, keeping pointer address words and paths fixed.
A returned value containing a reference to a dead local is refused. -/
namespace RegexRel.OneReader.ClosedStack
open ValueMemory ClosedImage
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

mutual
def changeRoots (f : Nat → Option Nat) : Val → Option Val
  | .node t xs => (changeList f xs).map (.node t)
  | .ref i p => (f i).map fun j => .ref j p
  | .dynRef t i p => (f i).map fun j => .dynRef t j p
  | .boxPointer t a i p => (f i).map fun j => .boxPointer t a j p
  | .rawPointer k a i p => (f i).map fun j => .rawPointer k a j p
  | v => some v
def changeList (f : Nat → Option Nat) : List Val → Option (List Val)
  | [] => some []
  | v::vs => do return (← changeRoots f v) :: (← changeList f vs)
end

def up (k i : Nat) := some (i+k)
def down (k i : Nat) := if k ≤ i then some (i-k) else none
def push (k : Nat) (v : Val) := (changeRoots (up k) v).getD .released
def pop (k : Nat) (v : Val) := changeRoots (down k) v

mutual
theorem inverse (k : Nat) (v : Val) :
    ∃ u, changeRoots (up k) v = some u ∧ changeRoots (down k) u = some v := by
  cases v with
  | node t xs =>
    obtain ⟨ys,a,b⟩ := inverse_list k xs
    exact ⟨.node t ys,by simp [changeRoots,a],by simp [changeRoots,b]⟩
  | _ => simp [changeRoots,up,down]

theorem inverse_list (k : Nat) (vs : List Val) :
    ∃ us, changeList (up k) vs = some us ∧ changeList (down k) us = some vs := by
  cases vs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons x xs =>
    obtain ⟨y,a,b⟩ := inverse k x
    obtain ⟨ys,c,d⟩ := inverse_list k xs
    exact ⟨y::ys,by simp [changeList,a,c],by simp [changeList,b,d]⟩
end

@[simp] theorem pop_push (k : Nat) (v : Val) : pop k (push k v) = some v := by
  obtain ⟨_,a,b⟩ := inverse k v
  simpa [pop,push,a] using b

/-- The callee also owns the logical scratch locations used by the
parser services. In particular the new_uninit call writes a slot outside
the numbered MIR locals. Slot 200 belongs to the checked character cast. Slot 201 is the allocation cell of the interval constructors. Neither can overlap the caller. -/
def width (b : Body) : Nat :=
  1 + max 201 (max ParserGroup.allocation ((b.locals.map Prod.fst).foldr Nat.max 0))

theorem cast_private (b : Body) : 200 < width b := by
  unfold width
  omega

theorem interval_private (b : Body) : 201 < width b := by
  unfold width
  omega

theorem scratch_private (b : Body) : ParserGroup.allocation < width b := by
  unfold width
  omega

def enter (k : Nat) (args : List Val) (s : Store) : Store := fun i =>
  if i < k then
    if i = 0 then .released else push k (args[i-1]?.getD .released)
  else push k (s (i-k))

def parent (k : Nat) (t : Store) : Store := fun i =>
  (pop k (t (i+k))).getD .released

def finish (k : Nat) (t : Store) : Option (Val × Store) := do
  let v ← pop k (t 0)
  return (v,parent k t)

theorem parent_enter (k : Nat) (args : List Val) (s : Store) :
    parent k (enter k args s) = s := by
  funext i
  have h : ¬ i + k < k := by omega
  simp [parent,enter,h]

theorem scratch_available (b : Body) (args : List Val) (s : Store)
    (short : args.length < ParserGroup.allocation) :
    enter (width b) args s ParserGroup.allocation = .released := by
  have h : args[ParserGroup.allocation-1]? = none := List.getElem?_eq_none (by omega)
  simp only [enter,ite_eq_left (scratch_private b),h]
  rfl

theorem parent_write (k i : Nat) (v : Val) (s : Store) :
    parent k (s.set (i+k) (push k v)) = (parent k s).set i v := by
  funext j
  by_cases same : j = i <;> simp [parent,Store.set,same]

theorem parent_local (k i : Nat) (lt : i < k) (v : Val) (s : Store) :
    parent k (s.set i v) = parent k s := by
  funext j
  have ne : j+k ≠ i := by omega
  simp [parent,Store.set,ne]

theorem argument {k i : Nat} {args : List Val} {v : Val} (s : Store)
    (lt : i+1 < k) (given : args[i]? = some v) :
    enter k args s (i+1) = push k v := by simp [enter,lt,given]

theorem refuses_escape (k i : Nat) (lt : i < k) (p : List Nat) (s : Store) :
    finish k (s.set 0 (.ref i p)) = none := by
  simp [finish,pop,changeRoots,Store.set,down,Nat.not_le.mpr lt]

end RegexRel.OneReader.ClosedStack
