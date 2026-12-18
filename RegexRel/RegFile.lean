module

public import RegexRel.MirContract

@[expose] public section
namespace RegexRel.RegFile

open RustNfaArena
open RustNfaMatch (Key)

inductive Val where
  | word (n : Nat)
  | bit (b : Bool)
  | pair (sum : Nat) (overflow : Bool)
  | key (v : Key)
  | keys (s : Finset Key)
  | scalar (c : Scalar)
  | graph (g : Nfa) (slots : Nat)
  | config (cap : Nat)
  | ptr (exclusive : Bool) (place : Nat)
  | slice (place : Nat)
  | timer (next : Nat)
  | duration (ns : Nat)
  | limit
  | absent
  | report (visited generated millis : Nat)

abbrev Store := Nat → Option Val
def empty : Store := fun _ => none
def write (s : Store) (dst : Nat) (v : Val) : Store :=
  fun i => if i = dst then some v else s i
def clear (s : Store) (dst : Nat) : Store :=
  fun i => if i = dst then none else s i

inductive Arg where
  | copy (place : Nat)
  | take (place : Nat)
  deriving DecidableEq

/-- A move consumes a local. The separate referent of a moved reference
remains initialized. This file models storage effects on the selected path. -/
def fetch (s : Store) : Arg → Option (Val × Store)
  | .copy i => (s i).map fun v => (v,s)
  | .take i => (s i).map fun v => (v,clear s i)

def borrow (s : Store) (dst src : Nat) (exclusive : Bool) : Option Store :=
  (s src).map fun _ => write s dst (.ptr exclusive src)

def deref (s : Store) : Val → Option Val
  | .ptr _ i | .slice i => s i
  | _ => none

def replace (s : Store) (v : Val) : Val → Option Store
  | .ptr true dst => (s dst).map fun _ => write s dst v
  | _ => none

theorem read_write (s : Store) (i : Nat) (v : Val) : write s i v i = some v := by
  simp [write]

theorem frame {i j : Nat} (ne : i ≠ j) (s : Store) (v : Val) :
    write s j v i = s i ∧ clear s j i = s i := by simp [write,clear,ne]

theorem consume {s : Store} {i v} (got : s i = some v) :
    fetch s (.take i) = some (v,clear s i) ∧ fetch (clear s i) (.take i) = none ∧
    fetch s (.copy i) = some (v,s) := by simp [fetch,got,clear]

theorem pointer {s : Store} {i j v} (ne : i ≠ j) (got : s i = some v) (isMut : Bool) :
    ∃ s' p s'', borrow s j i isMut = some s' ∧ fetch s' (.take j) = some (p,s'') ∧
      s'' j = none ∧ deref s'' p = some v ∧ s'' i = some v := by
  refine ⟨write s j (.ptr isMut i),.ptr isMut i,clear (write s j (.ptr isMut i)) j,?_⟩
  simp [borrow,fetch,write,clear,ne,deref,got]

theorem shared (s : Store) (v : Val) (i : Nat) : replace s v (.ptr false i) = none := rfl

theorem exclusive {s : Store} {i old} (got : s i = some old) (v : Val) :
    replace s v (.ptr true i) = some (write s i v) := by simp [replace,got]

end RegexRel.RegFile
