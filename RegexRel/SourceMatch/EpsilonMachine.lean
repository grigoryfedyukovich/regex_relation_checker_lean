module

public import RegexRel.MatchRelA4ClosureArrays
public import RegexRel.RustNfaStep

/-!
# Checked block paths for the pinned epsilon worklist

Blocks have function-local numbers. A path stores the blocks entered after
its entry, including its exit. The interpreter constructs a path with every
result. A failed read or push keeps the path up to the failing operation.
The allocation and iteration services are interpreted over Lean arrays and
lists. Slots are a resource envelope, fuel bounds successful pops, and neither
test is an additional source branch.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Epsilon

open RustNfaArena (Nfa)
open MatchRelA4ClosureStorage (Live arrayPop)

/-- Switch destinations follow the displayed discriminant order, including
the invalid-discriminant edge to bb7. Both 7 and 29 are sinks. -/
def edges : Nat → List Nat
  | 0 => [1] | 1 => [2] | 2 => [3] | 3 => [4] | 4 => [5] | 5 => [6]
  | 6 => [9, 8, 7] | 7 => [] | 8 => [10] | 9 => [13] | 10 => [11, 5]
  | 11 => [12] | 12 => [5] | 13 => [14] | 14 => [15, 24, 7] | 15 => [16]
  | 16 => [17] | 17 => [18] | 18 => [19] | 19 => [13, 20, 7] | 20 => [21]
  | 21 => [22, 18] | 22 => [23] | 23 => [18] | 24 => [25] | 25 => [26]
  | 26 => [27] | 27 => [28] | 28 => [29] | _ => []

def entryEdges : Nat → List Nat
  | 0 => [1] | _ => []

def keepEdges : Nat → List Nat
  | 0 => [1] | _ => []

def follows (pc : Nat) : List Nat → Option Nat
  | [] => some pc
  | next :: more => if next ∈ edges pc then follows next more else none

theorem follows_append (pc : Nat) (xs ys : List Nat) :
    follows pc (xs ++ ys) = (follows pc xs).bind (fun k => follows k ys) := by
  induction xs generalizing pc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, follows]
    split
    · exact ih x
    · rfl

structure Segment (pc exit : Nat) where
  entered : List Nat
  legal : follows pc entered = some exit

variable {pc mid exit : Nat} {α β : Type}

def Segment.chain (x : Segment pc mid) (y : Segment mid exit) : Segment pc exit :=
  ⟨x.entered ++ y.entered, by rw [follows_append, x.legal, Option.bind_some, y.legal]⟩

inductive Fault where
  | bitmap (index : Nat)
  | row (index : Nat)
  | stack (size : Nat)
  | popBudget
  deriving DecidableEq, Repr

inductive Run (pc exit : Nat) (α : Type) where
  | ok (segment : Segment pc exit) (value : α)
  | stop (atBlock : Nat) (segment : Segment pc atBlock) (cause : Fault)

def Run.result : Run pc exit α → Option α
  | .ok _ a => some a
  | .stop _ _ _ => none

def Run.trace : Run pc exit α → List Nat
  | .ok s _ => s.entered
  | .stop _ s _ => s.entered

def Run.fault : Run pc exit α → Option (Nat × Fault)
  | .ok _ _ => none
  | .stop k _ e => some (k,e)

def Run.prepend (s : Segment pc mid) : Run mid exit α → Run pc exit α
  | .ok t a => .ok (s.chain t) a
  | .stop k t e => .stop k (s.chain t) e

def Run.andThen (r : Run pc mid α) (f : α → Run mid exit β) : Run pc exit β :=
  match r with
  | .ok s a => (f a).prepend s
  | .stop k s e => .stop k s e

theorem Run.prepend_result (s : Segment pc mid) (r : Run mid exit α) :
    (r.prepend s).result = r.result := by cases r <;> rfl

theorem Run.bind_result (r : Run pc mid α) (f : α → Run mid exit β) :
    (r.andThen f).result = r.result.bind (fun a => (f a).result) := by
  cases r with
  | stop => rfl
  | ok s a => exact (f a).prepend_result s

theorem Run.success {r : Run pc exit α} {a : α} (h : r.result = some a) :
    follows pc r.trace = some exit ∧ r.fault = none := by
  cases r with
  | ok s => exact ⟨s.legal, rfl⟩
  | stop => contradiction

theorem Run.failure {r : Run pc exit α} (h : r.result = none) :
    ∃ k e, follows pc r.trace = some k ∧ r.fault = some (k, e) := by
  cases r with
  | ok => contradiction
  | stop k s e => exact ⟨k,e,s.legal,rfl⟩

end RegexRel.SourceMatch.Epsilon
