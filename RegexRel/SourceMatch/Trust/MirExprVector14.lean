module

public import RegexRel.SourceMatch.Trust.ParserSequence13
public import RegexRel.SourceMatch.Trust.MirVectorLoans14

/-! Typed normal-return sequence vector operations. The recursive parser's
ordered child list is published by Vec::push calls into a live logical
vector, represented in reverse. Separate shared last and len calls end
their loans before pop or ownership move. This does not model physical
capacity growth or the interleaving of those allocations with parsing. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirExprVector14

open RustAstAdapter (Expr)
open MirBorrow14 (Cell borrow read write release active push handle fresh)
open MirVectorLoans14 (append appended moveOut moved)

abbrev Vec := Cell (List Expr)

def pushAll : List Expr → Vec → Option Vec
  | [],v => some v
  | x::xs,v => do
    let after ← append v x
    pushAll xs after

def built (v : Vec) (old xs : List Expr) : Vec :=
  {v with contents := some (xs.reverse ++ old), next := v.next+xs.length}

theorem push_exact (v : Vec) (old xs : List Expr) (free : v.loans = [])
    (contents : v.contents = some old) :
    pushAll xs v = some (built v old xs) := by
  induction xs generalizing v old with
  | nil =>
    cases v
    simp_all [pushAll,built]
  | cons x xs ih =>
    rw [pushAll,MirVectorLoans14.append_exact v old x free contents]
    simp only [Bind.bind,Option.bind_some]
    rw [ih (appended v old x) (x::old) free rfl]
    simp [built,appended,List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

def initialized (owner : Nat) (xs : List Expr) : Vec :=
  built (fresh owner []) [] xs

def create (owner : Nat) (xs : List Expr) : Option Vec :=
  pushAll xs (fresh owner [])

theorem create_exact (owner : Nat) (xs : List Expr) :
    create owner xs = some (initialized owner xs) :=
  push_exact _ [] xs rfl rfl

def inspected (v : Vec) : Vec := {v with next := v.next+1}

def last (v : Vec) : Option (Vec × Option Expr) := do
  let (r,held) ← borrow v .shared
  let xs ← read held r
  let after ← release held r
  return (after,xs.head?)

def len (v : Vec) : Option (Vec × Nat) := do
  let (r,held) ← borrow v .shared
  let xs ← read held r
  let after ← release held r
  return (after,xs.length)

theorem last_exact (v : Vec) (xs : List Expr) (free : v.loans = [])
    (contents : v.contents = some xs) :
    last v = some (inspected v,xs.head?) := by
  simp [last,borrow,MirBorrow14.read,release,active,push,handle,free,contents,inspected]

theorem len_exact (v : Vec) (xs : List Expr) (free : v.loans = [])
    (contents : v.contents = some xs) :
    len v = some (inspected v,xs.length) := by
  simp [len,borrow,MirBorrow14.read,release,active,push,handle,free,contents,inspected]

def popped (v : Vec) (xs : List Expr) : Vec :=
  {v with contents := some xs.tail, next := v.next+1}

def pop (v : Vec) : Option (Vec × Option Expr) := do
  let (r,held) ← borrow v .exclusive
  let xs ← read held r
  let after ← write held r xs.tail
  let unlocked ← release after r
  return (unlocked,xs.head?)

theorem pop_exact (v : Vec) (xs : List Expr) (free : v.loans = [])
    (contents : v.contents = some xs) :
    pop v = some (popped v xs,xs.head?) := by
  simp [pop,borrow,MirBorrow14.read,write,release,active,push,handle,free,contents,popped]

def takeAll (v : Vec) : Option (Vec × List Expr) := do
  let (dead,rs) ← moveOut v
  return (dead,rs.reverse)

theorem move_exact (v : Vec) (xs : List Expr) (free : v.loans = [])
    (contents : v.contents = some xs.reverse) :
    takeAll v = some (moved v,xs) := by
  simp [takeAll,MirVectorLoans14.move_exact v xs.reverse free contents,List.reverse_reverse]

theorem initialized_contents (owner : Nat) (xs : List Expr) :
    (initialized owner xs).contents = some xs.reverse := by
  simp [initialized,built,fresh]

theorem initialized_free (owner : Nat) (xs : List Expr) :
    (initialized owner xs).loans = [] := rfl

theorem last_published (v : Vec) (xs : List Expr) (free : v.loans = [])
    (contents : v.contents = some xs.reverse) :
    last v = some (inspected v,xs.getLast?) := by
  rw [last_exact v xs.reverse free contents,List.head?_reverse]

theorem len_published (v : Vec) (xs : List Expr) (free : v.loans = [])
    (contents : v.contents = some xs.reverse) :
    len v = some (inspected v,xs.length) := by
  rw [len_exact v xs.reverse free contents,List.length_reverse]

theorem pop_published (v : Vec) (xs : List Expr) (free : v.loans = [])
    (contents : v.contents = some xs.reverse) :
    pop v = some (popped v xs.reverse,xs.getLast?) := by
  rw [pop_exact v xs.reverse free contents,List.head?_reverse]

theorem last_borrowed (v : Vec) (kind : MirBorrow14.Kind) :
    last (push v kind) = none := by simp [last,borrow,push]

theorem len_borrowed (v : Vec) (kind : MirBorrow14.Kind) :
    len (push v kind) = none := by simp [len,borrow,push]

theorem pop_borrowed (v : Vec) (kind : MirBorrow14.Kind) :
    pop (push v kind) = none := by simp [pop,borrow,push]

theorem moved_unreadable (v : Vec) : last (moved v) = none := by
  simp [last,borrow,moved]

theorem moved_no_pop (v : Vec) : pop (moved v) = none := by simp [pop,borrow,moved]

end RegexRel.SourceMatch.Trust.MirExprVector14
