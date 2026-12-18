module

public import RegexRel.MirTrace
public import RegexRel.SliceBackend

@[expose] public section
namespace RegexRel.MirLocals

open MirBlocks MirTrace RustNfaArena RustNfaMatch
open SliceBackend (Table intern)
open RustPublicParsedMatch (sourceWord)

structure Context where
  g : Nfa
  slots : Nat
  debug : Bool
  subject : String
  cap : Nat
  deadline : Nat
  nanos : Nat → Nat

def maxWord : Nat := 2^64 - 1
def ms (c : Context) (i : Nat) := c.nanos i / 1000000

/-- Projected BackendResult together with instrumented read and iterator counts.
The rejected subset on a state limit is auxiliary trace data. -/
structure Raw where
  status : Stop
  witness : Option String
  relation : Option String
  visited : Nat
  generated : Nat
  analysisMs : Nat
  reads : Nat
  remaining : Nat

structure Regs where
  cur : Key := []
  seen : Table := ∅
  rest : List Scalar := []
  item : Option Scalar := none
  nextKey : Key := []
  cloned : Key := []
  generated : Nat := 0
  sum : Nat := 0
  count : Nat := 0
  reads : Nat := 0
  elapsed : Nat := 0
  flag : Bool := false
  status : Stop := .timeout
  witness : Option String := none
  relation : Option String := none
  out : Option Raw := none

def frame (w : List Scalar) (cur : Key) (t : Table) (i : Nat) : Regs :=
  {cur := cur,seen := t,rest := w,generated := i,reads := i}

def halt (o : Raw) : State Regs := (49,{out := some o})

def pull (r : Regs) : Regs := {r with item := r.rest.head?, rest := r.rest.tail}

def probe (c : Context) (r : Regs) : Regs :=
  {r with elapsed := c.nanos r.reads,reads := r.reads+1}

def add (r : Regs) : Option Regs :=
  if r.generated < maxWord then some {r with sum := r.generated+1} else none

def pack (r : Regs) : Raw :=
  ⟨r.status,r.witness,r.relation,r.count,r.generated,r.elapsed,r.reads,r.rest.length⟩

/-- Live-register semantics for the recognized blocks. Calls use the checked
NFA fragments. Borrow creation, dereference and destruction abstract from
allocation, addresses and destructor failures. Scratch registers die at bb34. -/
def act (c : Context) (op : Op) (r : Regs) : Option Regs :=
  match op with
  | .now | .deadline | .intoIter | .setIter | .deref => some r
  | .start => (SliceReplay.original.initial c.g c.slots).map fun key => {r with cur := key}
  | .empty => some {r with seen := ∅}
  | .copyCurrent => some {r with cloned := r.cur}
  | .intern => some {r with seen := intern r.seen r.cloned}
  | .chars => some {r with generated := 0, rest := sourceWord c.subject}
  | .read => some (pull r)
  | .elapsed => some (probe c r)
  | .compare => some {r with flag := decide (c.deadline * 1000000 ≤ r.elapsed)}
  | .timeout => some {r with status := .timeout, count := r.seen.size}
  | .millis => some {r with elapsed := r.elapsed / 1000000}
  | .pack => some {r with out := some (pack r)}
  | .checked => add r
  | .zero => some {r with sum := r.generated}
  | .commitCount => some {r with generated := r.sum}
  | .moveKey => do
    let a ← r.item
    let key ← SliceReplay.original.move c.g c.slots r.cur a
    return {r with nextKey := key}
  | .contains => some {r with flag := r.seen.contains r.nextKey}
  | .size => some {r with count := r.seen.size}
  | .limit => some {r with status := .stateLimit r.nextKey,count := r.seen.size}
  | .copyNext => some {r with cloned := r.nextKey}
  | .dropCurrent => some {r with cur := []}
  | .replaceKey => some {cur := r.nextKey,seen := r.seen,rest := r.rest, generated := r.generated,reads := r.reads}
  | .accept => (SliceReplay.original.finalTest c.debug c.g r.cur).map fun b => {r with flag := b}
  | .found => some {r with status := .decided true}
  | .witness => some {r with witness := some c.subject}
  | .relation => some {r with relation := some "in_language",count := r.seen.size}
  | .exhausted => some {r with status := .decided false,count := r.seen.size}
  | .dropTable => some {r with seen := ∅}
  | .dropKey => some {out := r.out}

def test (c : Context) (p : Test) (r : Regs) : Bool :=
  match p with
  | .more => r.item.isSome
  | .flag => r.flag
  | .full => decide (c.cap ≤ r.count)

def machine (c : Context) : MirTrace.Machine Regs := ⟨MirBlocks.code,act c,test c⟩

theorem time_test (c : Context) (i : Nat) :
    c.deadline * 1000000 ≤ c.nanos i ↔ c.deadline ≤ ms c i :=
  (Nat.le_div_iff_mul_le (by decide : 0 < 1000000)).symm

theorem iterator (r : Regs) :
    (pull r).item.toList ++ (pull r).rest = r.rest ∧
    (pull r).generated = r.generated ∧ (pull r).reads = r.reads := by
  unfold pull
  cases r.rest <;> exact ⟨rfl,rfl,rfl⟩

theorem overflow (r : Regs) :
    add r = none ↔ maxWord ≤ r.generated := by simp [add]

theorem room {w : List Scalar} {i : Nat} (a : Scalar)
    (fits : i + (a :: w).length ≤ maxWord) : i < maxWord := by
  rw [List.length_cons] at fits
  omega

theorem increment (r : Regs) (fits : r.generated < maxWord) :
    ∃ t, (act c .checked r).bind (act c .commitCount) = some t ∧
      t.generated = r.generated+1 ∧ t.reads = r.reads ∧ t.rest = r.rest := by
  exact ⟨{r with sum := r.generated+1,generated := r.generated+1},
    by simp [act,add,fits],rfl,rfl,rfl⟩

end RegexRel.MirLocals
