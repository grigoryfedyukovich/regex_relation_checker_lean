module

public import RegexRel.MatchRelD3Memo

@[expose] public section
namespace RegexRel.MatchRelD3MirDag

open RustPartialDag (Dag)
open RustResidualAlgebra (Reg)

structure Image where
  memoEpsTag : Nat
  leafEpsTag : Nat
  discardTag : Nat
  composeEpsTag : Nat
  leftFresh : Bool
  rightFresh : Bool
  groupFresh : Bool
  thenFresh : Bool

/-- Rust exposes one address for an Rc node and a separate address for
an Rc child vector. The representation assumes distinct live allocations
have distinct pointer identities in the HashSet key domain. -/
inductive Address where
  | node (id : Nat)
  | group (id : Nat)
  deriving DecidableEq

def Address.id : Address → Nat
  | .node i | .group i => i

/-- Inline vector elements are traversed directly. The group allocation
ranks below its owner node and above every inline child. -/
def Address.rank : Address → Nat
  | .node i => 2 * i + 1
  | .group i => 2 * i

structure State where
  epsilon : Finset Address
  tailed : Finset (Address × Reg)
  seen : Finset Reg

def empty : State := ⟨∅,∅,∅⟩

def tag : Reg → Nat
  | .null => 0
  | .eps => 1
  | .atom _ => 2
  | .concat _ => 3
  | .alt _ => 4
  | .star _ => 5

/-- Model HashSet::insert's Boolean result and the table mutation. The
epsilon case uses the bare pointer; the other case retains the full tail. -/
def visit (image : Image) (ptr : Address) (tail : Reg) (s : State) : Bool × State :=
  if tag tail = image.memoEpsTag then
    (decide (ptr ∉ s.epsilon),{s with epsilon := insert ptr s.epsilon})
  else
    (decide ((ptr,tail) ∉ s.tailed),{s with tailed := insert (ptr,tail) s.tailed})

theorem visit_keeps_survivors (image : Image) (ptr : Address) (tail : Reg) (s : State) :
    (visit image ptr tail s).2.seen = s.seen := by
  unfold visit
  split <;> rfl

def entered (image : Image) (follow : Bool) (ptr : Address) (tail : Reg)
    (s : State) (body : State → State) : State :=
  let (fresh,marked) := visit image ptr tail s
  if fresh = follow then body marked else marked

/-- Execute the checked RawForm walk on a decreasing allocation graph.
The root and inline vector elements are read directly. Rc children are
gated by the completed pointer-and-tail key written on entry. -/
def execute (image : Image) (combine : Reg → Reg → Reg) (g : Dag)
    (i : Nat) (tail : Reg) (s : State) : State :=
  match g i with
  | .empty => s
  | .leaf r _ =>
    let applied := if tag tail = image.leafEpsTag then r else combine r tail
    if tag applied = image.discardTag then s else {s with seen := insert applied s.seen}
  | .union left right =>
    let l := entered image image.leftFresh (.node left.val) tail s
      (execute image combine g left.val tail)
    entered image image.rightFresh (.node right.val) tail l
      (execute image combine g right.val tail)
  | .many children =>
    entered image image.groupFresh (.group i) tail s (fun marked =>
      children.foldl (fun st j => execute image combine g j.val tail st) marked)
  | .thenAll child pending _ =>
    let next := if tag tail = image.composeEpsTag then pending else combine pending tail
    entered image image.thenFresh (.node child.val) next s
      (execute image combine g child.val next)
termination_by i
decreasing_by all_goals exact Fin.isLt _

end RegexRel.MatchRelD3MirDag
