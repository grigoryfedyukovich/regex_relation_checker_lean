module

public import RegexRel.MatchRelA4Wired

@[expose] public section
namespace RegexRel.MatchRelA4StepDecode

open RustNfaArena RustNfaClosure MatchRelA1Image MatchRelA1Execute

/-- Parameters of the admitted nested-iterator MIR shape. The extractor checks
    the initialization, iterator, call, branch, mutation and return blocks. -/
structure Plan where
  initialSeen : Bool
  writtenSeen : Bool
  testSeenOnHit : Bool
  pushOnSeen : Bool
  deriving DecidableEq, Repr

def standard : Plan := ⟨false, true, true, false⟩

/-- The indexed read guards the write, and the write precedes the push.
    Pending stores the Vec contents in reverse insertion order. -/
def Plan.visit (p : Plan) (capacity id : Nat) (work : Worklist) : Option Worklist := do
  let wasSeen ← work.marks[id]?
  if wasSeen == p.pushOnSeen then
    if work.pending.length < capacity then
      some ⟨work.marks.set id p.writtenSeen, id :: work.pending⟩
    else none
  else some work

def Plan.scanRow (p : Plan) (lookup : RawImage) (capacity : Nat) (scalar : Scalar) :
    List Transition → Worklist → Option Worklist
  | [], work => some work
  | edge :: more, work => do
    let hit ← (run 7 lookup edge.label.val scalar).toOption
    if hit == p.testSeenOnHit then
      let updated ← p.visit capacity edge.target work
      p.scanRow lookup capacity scalar more updated
    else p.scanRow lookup capacity scalar more work

def Plan.scanSubset (p : Plan) (lookup : RawImage) (nfa : Nfa) (capacity : Nat) (scalar : Scalar) :
    List Nat → Worklist → Option Worklist
  | [], work => some work
  | id :: more, work => do
    let state ← readState nfa.states id
    let collected ← p.scanRow lookup capacity scalar state.transitions work
    p.scanSubset lookup nfa capacity scalar more collected

def Plan.targets (p : Plan) (lookup : RawImage) (nfa : Nfa) (capacity : Nat)
    (subset : List Nat) (scalar : Scalar) : Option (List Nat) :=
  (p.scanSubset lookup nfa capacity scalar subset
    ⟨List.replicate nfa.states.length p.initialSeen, []⟩).map fun work => work.pending.reverse

abbrev ClosureCall := Nfa → Nat → List Nat → Option (List Nat)

def Plan.run (p : Plan) (lookup : RawImage) (close : ClosureCall) (nfa : Nfa) (capacity : Nat)
    (subset : List Nat) (scalar : Scalar) : Option (List Nat) :=
  (p.targets lookup nfa capacity subset scalar).bind (close nfa capacity)

theorem standard_visit (capacity id : Nat) (work : Worklist) :
    standard.visit capacity id work = mark capacity id work := by
  cases item : work.marks[id]? with
  | none => simp [Plan.visit, item, mark]
  | some seen => cases seen <;> simp [Plan.visit, standard, item, mark]

theorem standard_rows (lookup : RawImage) (capacity : Nat) (scalar : Scalar) (edges : List Transition) :
    standard.scanRow lookup capacity scalar edges = MatchRelA4.evalRow lookup capacity scalar edges := by
  induction edges with
  | nil => rfl
  | cons edge more ih =>
    funext work
    rw [Plan.scanRow, MatchRelA4.evalRow]
    cases (run 7 lookup edge.label.val scalar).toOption with
    | none => rfl
    | some hit =>
      cases hit
      · exact congrFun ih work
      · change (standard.visit capacity edge.target work).bind
          (standard.scanRow lookup capacity scalar more) = _
        rw [standard_visit, ih]
        rfl

theorem standard_subset (lookup : RawImage) (nfa : Nfa) (capacity : Nat) (scalar : Scalar) (subset : List Nat) :
    standard.scanSubset lookup nfa capacity scalar subset =
      MatchRelA4.evalRows lookup nfa capacity scalar subset := by
  induction subset with
  | nil => rfl
  | cons id more ih =>
    funext work
    simp only [Plan.scanSubset, MatchRelA4.evalRows, standard_rows, ih]

theorem standard_run (lookup : RawImage) (nfa : Nfa) (capacity : Nat)
    (subset : List Nat) (scalar : Scalar) :
    standard.run lookup RustNfaSubset.closureSubset nfa capacity subset scalar =
      MatchRelA4.evalMove lookup nfa capacity subset scalar := by
  unfold Plan.run Plan.targets MatchRelA4.evalMove
  rw [standard_subset]
  rfl

theorem run_call_congr (p : Plan) (lookup : RawImage) (close other : ClosureCall)
    (nfa : Nfa) (capacity : Nat) (subset : List Nat) (scalar : Scalar)
    (contract : ∀ seeds, close nfa capacity seeds = other nfa capacity seeds) :
    p.run lookup close nfa capacity subset scalar = p.run lookup other nfa capacity subset scalar := by
  unfold Plan.run
  rw [funext contract]


end RegexRel.MatchRelA4StepDecode
