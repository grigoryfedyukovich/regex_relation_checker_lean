module

public import RegexRel.MatchRelA4ClosureRefine

@[expose] public section
namespace RegexRel.MatchRelA4ClosureStorage

open RustNfaArena (Nfa readState)
open RustNfaClosure (Worklist)
open MatchRelA4Closure (Program collect)

structure Calls (Marks Stack : Type) where
  fill : Nat → Bool → Marks
  read : Marks → Nat → Option Bool
  write : Marks → Nat → Bool → Marks
  empty : Stack
  size : Stack → Nat
  push : Stack → Nat → Stack
  pop : Stack → Option (Nat × Stack)
  indices : Bool → Marks → List Nat

/-- The stack projection puts the last inserted element first. The
    capacity check belongs to the executor. These call laws describe
    successful allocation, Vec indexing and the ascending iterator. -/
structure Laws {Marks Stack : Type} (calls : Calls Marks Stack) where
  marks : Marks → List Bool
  stack : Stack → List Nat
  fillExact : ∀ count bit, marks (calls.fill count bit) = List.replicate count bit
  readExact : ∀ flags id, calls.read flags id = (marks flags)[id]?
  writeExact : ∀ flags id bit, marks (calls.write flags id bit) = (marks flags).set id bit
  emptyExact : stack calls.empty = []
  sizeExact : ∀ pending, calls.size pending = (stack pending).length
  pushExact : ∀ pending id, stack (calls.push pending id) = id :: stack pending
  popExact : ∀ pending, (calls.pop pending).map (fun out => (out.1, stack out.2)) =
    match stack pending with | [] => none | id :: rest => some (id, rest)
  indicesExact : ∀ keep flags, calls.indices keep flags = collect keep 0 (marks flags)

structure Live (Marks Stack : Type) where
  flags : Marks
  pending : Stack

abbrev Live.view {Marks Stack : Type} {calls : Calls Marks Stack} (laws : Laws calls) (s : Live Marks Stack) :
    Worklist :=
  ⟨laws.marks s.flags, laws.stack s.pending⟩

def offer {Marks Stack : Type} (calls : Calls Marks Stack)
    (skipWhen write : Bool) (capacity id : Nat) (s : Live Marks Stack) : Option (Live Marks Stack) := do
  let marked ← calls.read s.flags id
  if marked == skipWhen then return s
  else if calls.size s.pending < capacity then
    return ⟨calls.write s.flags id write, calls.push s.pending id⟩
  else none

def scan {Marks Stack : Type} (calls : Calls Marks Stack) (skipWhen write : Bool) (capacity : Nat) :
    List Nat → Live Marks Stack → Option (Live Marks Stack)
  | [], s => some s
  | id :: rest, s => (offer calls skipWhen write capacity id s).bind
      (scan calls skipWhen write capacity rest)

theorem offer_exact {Marks Stack : Type} (calls : Calls Marks Stack) (laws : Laws calls)
    (skipWhen write : Bool) (capacity id : Nat) (s : Live Marks Stack) :
    (offer calls skipWhen write capacity id s).map (Live.view laws) =
      MatchRelA4Closure.offer skipWhen write capacity id (s.view laws) := by
  simp only [offer, MatchRelA4Closure.offer, laws.readExact, laws.sizeExact]
  cases loaded : (laws.marks s.flags)[id]? with
  | none => rfl
  | some bit =>
    by_cases marked : bit = skipWhen <;> by_cases room : (laws.stack s.pending).length < capacity <;>
      simp [Live.view, marked, room, laws.writeExact, laws.pushExact]

theorem scan_exact {Marks Stack : Type} (calls : Calls Marks Stack) (laws : Laws calls)
    (skipWhen write : Bool) (capacity : Nat) (states : List Nat) (s : Live Marks Stack) :
    (scan calls skipWhen write capacity states s).map (Live.view laws) =
      MatchRelA4Closure.scan skipWhen write capacity states (s.view laws) := by
  induction states generalizing s with
  | nil => rfl
  | cons id rest ih =>
    rw [scan, MatchRelA4Closure.scan, ← offer_exact calls laws]
    cases offer calls skipWhen write capacity id s with
    | none => rfl
    | some added => exact ih added

def drain {Marks Stack : Type} (calls : Calls Marks Stack) (program : Program) (g : Nfa)
    (capacity : Nat) : Nat → Live Marks Stack → Option (Live Marks Stack)
  | 0, s => if calls.size s.pending = 0 then some s else none
  | fuel + 1, s =>
    match calls.pop s.pending with
    | none => some s
    | some (id, rest) => do
      let state ← readState g.states id
      let next ← scan calls program.targetSkipWhen program.targetWrite capacity state.epsilon
        {s with pending := rest}
      drain calls program g capacity fuel next

theorem drain_exact {Marks Stack : Type} (calls : Calls Marks Stack) (laws : Laws calls)
    (program : Program) (g : Nfa) (capacity fuel : Nat) (s : Live Marks Stack) :
    (drain calls program g capacity fuel s).map (Live.view laws) =
      MatchRelA4Closure.drain program g capacity fuel (s.view laws) := by
  induction fuel generalizing s with
  | zero =>
    simp only [drain, MatchRelA4Closure.drain, laws.sizeExact, Live.view]
    cases pending : laws.stack s.pending <;> simp [pending]
  | succ fuel ih =>
    have popView := laws.popExact s.pending
    rw [drain, MatchRelA4Closure.drain]
    cases popped : calls.pop s.pending with
    | none =>
      rw [popped] at popView
      cases pending : laws.stack s.pending with
      | nil => simp [Live.view, pending]
      | cons id rest => simp [pending] at popView
    | some next =>
      obtain ⟨id, pending⟩ := next
      rw [popped] at popView
      cases kept : laws.stack s.pending with
      | nil => simp [kept] at popView
      | cons first rest =>
        have same : id = first ∧ laws.stack pending = rest := by simpa [kept] using popView
        obtain ⟨rfl, tail⟩ := same
        simp only [kept]
        cases read : readState g.states id with
        | none => rfl
        | some state =>
          have scanned := scan_exact calls laws program.targetSkipWhen program.targetWrite capacity
            state.epsilon {s with pending := pending}
          rw [show (Live.view laws {s with pending := pending}) =
            (⟨laws.marks s.flags, rest⟩ : Worklist) by simp [Live.view, tail]] at scanned
          change ((scan calls _ _ _ _ _).bind (drain calls program g capacity fuel)).map _ =
            (MatchRelA4Closure.scan _ _ _ _ _).bind (MatchRelA4Closure.drain program g capacity fuel)
          rw [← scanned]
          cases scan calls program.targetSkipWhen program.targetWrite capacity state.epsilon
              {s with pending := pending} with
          | none => rfl
          | some updated => exact ih updated

def execute {Marks Stack : Type} (calls : Calls Marks Stack) (program : Program) (g : Nfa)
    (capacity : Nat) (seeds : List Nat) : Option (List Nat) := do
  let count := g.states.length
  let seeded ← scan calls program.seedSkipWhen program.seedWrite capacity seeds
    ⟨calls.fill count program.initialBit, calls.empty⟩
  let final ← drain calls program g capacity count seeded
  return calls.indices program.keepWhen final.flags

theorem execute_exact {Marks Stack : Type} (calls : Calls Marks Stack) (laws : Laws calls)
    (program : Program) (g : Nfa) (capacity : Nat) (seeds : List Nat) :
    execute calls program g capacity seeds = MatchRelA4Closure.execute program g capacity seeds := by
  let first : Live Marks Stack := ⟨calls.fill g.states.length program.initialBit, calls.empty⟩
  have init : first.view laws = ⟨List.replicate g.states.length program.initialBit, []⟩ := by
    simp [first, Live.view, laws.fillExact, laws.emptyExact]
  unfold execute MatchRelA4Closure.execute
  dsimp only
  rw [← init, ← scan_exact calls laws]
  change (scan calls _ _ _ _ first).bind _ = ((scan calls _ _ _ _ first).map _).bind _
  cases scan calls program.seedSkipWhen program.seedWrite capacity seeds first with
  | none => rfl
  | some seeded =>
    dsimp only [bind, Option.bind, Option.map]
    rw [← drain_exact calls laws]
    cases drain calls program g capacity g.states.length seeded with
    | none => rfl
    | some final => exact congrArg some (laws.indicesExact _ final.flags)

end RegexRel.MatchRelA4ClosureStorage
