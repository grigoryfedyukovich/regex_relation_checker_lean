module

public import RegexRel.RustNfaSubset

@[expose] public section
namespace RegexRel.MatchRelA4Closure

open RustNfaArena (Nfa readState)
open RustNfaClosure (Worklist)

/-- Operands from the checked initialization, two mark-and-push branches,
and filter-map closure. The extraction checks the loops and projections
before lowering them to these operations. -/
structure Program where
  initialBit : Bool
  seedSkipWhen : Bool
  seedWrite : Bool
  targetSkipWhen : Bool
  targetWrite : Bool
  keepWhen : Bool
  deriving DecidableEq

def offer (skipWhen write : Bool) (capacity id : Nat) (work : Worklist) : Option Worklist := do
  let marked ← work.marks[id]?
  if marked == skipWhen then return work
  else if work.pending.length < capacity then
    return ⟨work.marks.set id write,id :: work.pending⟩
  else none

def scan (skipWhen write : Bool) (capacity : Nat) :
    List Nat → Worklist → Option Worklist
  | [], work => some work
  | id :: later, work => (offer skipWhen write capacity id work).bind
      (scan skipWhen write capacity later)

/-- A list head represents the top of the Rust vector stack. Fuel is a
logical bound on successful pops. Exhausting it with work remaining
makes the modeled run fail. -/
def drain (program : Program) (g : Nfa) (capacity : Nat) : Nat → Worklist → Option Worklist
  | 0, work => if work.pending.isEmpty then some work else none
  | fuel + 1, work =>
    match work.pending with
    | [] => some work
    | id :: later => do
      let state ← readState g.states id
      let next ← scan program.targetSkipWhen program.targetWrite capacity state.epsilon
        {work with pending := later}
      drain program g capacity fuel next

def collect (keepWhen : Bool) : Nat → List Bool → List Nat
  | _, [] => []
  | base, bit :: later =>
    if bit == keepWhen then base :: collect keepWhen (base + 1) later
    else collect keepWhen (base + 1) later

/-- Execute the decoded closure using list models of the generic iterator,
vector and reference effects. Invalid indexing and insufficient modeled
capacity return failure. -/
def execute (program : Program) (g : Nfa) (capacity : Nat) (seeds : List Nat) :
    Option (List Nat) := do
  let count := g.states.length
  let seeded ← scan program.seedSkipWhen program.seedWrite capacity seeds
    ⟨List.replicate count program.initialBit,[]⟩
  let closed ← drain program g capacity count seeded
  return collect program.keepWhen 0 closed.marks

theorem offer_matches_mark (capacity id : Nat) (work : Worklist) :
    offer true true capacity id work = RustNfaClosure.mark capacity id work := by
  unfold offer RustNfaClosure.mark
  cases h : work.marks[id]? with
  | none => rfl
  | some flag => cases flag <;> rfl

theorem scan_matches_scan (capacity : Nat) (ids : List Nat) (work : Worklist) :
    scan true true capacity ids work = RustNfaClosure.scan capacity ids work := by
  induction ids generalizing work with
  | nil => rfl
  | cons id later ih =>
    rw [scan, RustNfaClosure.scan, offer_matches_mark]
    exact congrArg ((RustNfaClosure.mark capacity id work).bind) (funext ih)

theorem drain_matches_drain (program : Program) (g : Nfa) (capacity fuel : Nat) (work : Worklist)
    (skip : program.targetSkipWhen = true) (write : program.targetWrite = true) :
    drain program g capacity fuel work = RustNfaClosure.drain g capacity fuel work := by
  induction fuel generalizing work with
  | zero => rfl
  | succ fuel ih =>
    rw [drain, RustNfaClosure.drain]
    cases h : work.pending with
    | nil => rfl
    | cons id later => simp only [skip,write,scan_matches_scan,ih]

end RegexRel.MatchRelA4Closure
