module

public import RegexRel.MatchRelC3SeenWorker
public import RegexRel.SourceMatch.NfaPin

/-!
# Rust timed worker, straight-line block paths

A successful iteration is represented by its branch and the values crossing
the calls. Expanding an action recovers the numbered blocks of the pinned
`nfa_match_input`. Only the success edge of a checked addition continues.
An `Option` from the UTF-8 iterator has no third discriminant (bb11).
-/

@[expose] public section
namespace RegexRel.SourceMatch.Timed

open RustNfaMatch (Key Stop)

inductive Read where
  | poll (ns : Nat)
  | terminal (ns : Nat)
  deriving DecidableEq, Repr

inductive Action where
  | done (ns : Nat) (accepted : Bool)
  | timeout (ch : Scalar) (poll terminal : Nat)
  | limit (ch : Scalar) (next : Key) (poll terminal : Nat)
  | pass (ch : Scalar) (next : Key) (inserted : Bool) (poll : Nat)
  deriving DecidableEq

def Action.reads : Action → List Read
  | .done ns _ => [.terminal ns]
  | .timeout _ p t | .limit _ _ p t => [.poll p, .terminal t]
  | .pass _ _ _ p => [.poll p]

def Action.taken : Action → Option Scalar
  | .done .. => none
  | .timeout c .. | .limit c .. | .pass c .. => some c

def Action.stepped : Action → Option Key
  | .limit _ k .. | .pass _ k .. => some k
  | _ => none

def Action.installed : Action → Option Key
  | .pass _ k true _ => some k
  | _ => none

def Action.reason : Action → Option Stop
  | .done _ answer => some (.decided answer)
  | .timeout .. => some .timeout
  | .limit _ k .. => some (.stateLimit k)
  | .pass .. => none

/-- bb9 is the entry of each iteration. The final block here is followed
by bb9 on a back edge and by bb49 on the return path. -/
def Action.blocks : Action → List Nat
  | .done _ true => [9,10,13,35,36,37,38,39,40,41,42,45,46]
  | .done _ false => [9,10,13,35,36,37,38,43,44,45,46]
  | .timeout .. => [9,10,12,14,15,16,17,18,19,47,48]
  | .limit .. => [9,10,12,14,15,20,21,22,23,24,25,26,27,28,29,30,47,48]
  | .pass _ _ false _ => [9,10,12,14,15,20,21,22,23,24,33,34]
  | .pass _ _ true _ => [9,10,12,14,15,20,21,22,23,24,25,26,31,32,33,34]

def preludeBlocks : List Nat := [0,1,2,3,4,5,6,7,8]

def blocks (trace : List Action) := preludeBlocks ++ trace.flatMap Action.blocks ++ [49]

/-- Accept exactly a walk in the pinned worker's normal edge table. -/
def follows : List Nat → Bool
  | i :: j :: rest =>
    (NfaPin.succ 7 i).contains j && follows (j :: rest)
  | _ => true

theorem entry_edges : follows (preludeBlocks ++ [9]) = true := by decide +kernel

theorem action_edges (a : Action) :
    follows (a.blocks ++ [if a.reason.isSome then 49 else 9]) = true := by
  cases a with
  | done ns b => cases b <;> rfl
  | timeout | limit => rfl
  | pass _ _ b _ => cases b <;> rfl

/-- Composing paths with a common endpoint preserves every edge. -/
theorem follows_join (left right : List Nat) (i : Nat)
    (before : follows (left ++ [i]) = true) (after : follows (i :: right) = true) :
    follows (left ++ i :: right) = true := by
  induction left with
  | nil => exact after
  | cons a l ih =>
    cases l with
    | nil => exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp before).1, after⟩
    | cons b l =>
      exact Bool.and_eq_true_iff.mpr
        ⟨(Bool.and_eq_true_iff.mp before).1, ih (Bool.and_eq_true_iff.mp before).2⟩

end RegexRel.SourceMatch.Timed
