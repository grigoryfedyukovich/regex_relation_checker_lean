module

public import RegexRel.SourceMatch.Trust.ArrayPublicMatch

/-! Read adjacent windows of the same subset passed to binary search.
The callback's bounds are relative to the two-element window. An index
beyond that window cannot read a later element of the underlying subset. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.PackedAccept

open PackedArena (Graph)
open Accepting (Callback Outcome)

def read (ids : Array Nat) (base index : Nat) : Option Nat :=
  if index < 2 then ids[base + index]? else none

def compare (cb : Callback) (ids : Array Nat) (base : Nat) : Except Edges.AcceptFault Bool := do
  let some first := read ids base cb.left | .error .firstIndex
  let some next := read ids base cb.right | .error .secondIndex
  return decide (first < next)

def scan (cb : Callback) (ids : Array Nat) (base : Nat) :
    Nat → Except Edges.AcceptFault (Nat × Bool)
  | 0 => .ok (0,true)
  | remain + 1 => do
    let pass ← compare cb ids base
    if pass then
      let (count, ok) ← scan cb ids (base + 1) remain
      return (count + 1, ok)
    else return (1,false)

theorem compare_eq (cb : Callback) (ids : Array Nat) (base a b : Nat)
    (first : ids[base]? = some a) (next : ids[base + 1]? = some b) :
    compare cb ids base = cb.run [a,b] := by
  have hit : ∀ j, read ids base j = ([a,b] : List Nat)[j]? := by
    intro j
    match j with
    | 0 => simpa [read] using first
    | 1 => simpa [read] using next
    | j + 2 => simp [read]
  simp only [compare, Accepting.Callback.run, hit]
  rfl

theorem scan_eq (cb : Callback) (ids : Array Nat) (base : Nat) (rest : List Nat)
    (window : ∀ j < rest.length, ids[base + j]? = rest[j]?) :
    scan cb ids base (rest.length - 1) = Accepting.scan cb rest := by
  induction rest generalizing base with
  | nil => rfl
  | cons a tail ih =>
    cases tail with
    | nil => rfl
    | cons b rest =>
      have first : ids[base]? = some a := by simpa using window 0 (by simp)
      have next : ids[base + 1]? = some b := by simpa using window 1 (by simp)
      have remaining : ∀ j < (b :: rest).length, ids[(base + 1) + j]? = (b :: rest)[j]? := by
        intro j h
        simpa [Nat.add_assoc, Nat.add_comm 1 j, List.getElem?_cons_succ] using
          window (j + 1) (by simpa using h)
      rw [show (a :: b :: rest).length - 1 = ((b :: rest).length - 1) + 1 by simp,
        scan, compare_eq cb ids base a b first next, ih (base + 1) remaining]
      rfl

theorem scan_array (cb : Callback) (ids : List Nat) :
    scan cb ids.toArray 0 (ids.length - 1) = Accepting.scan cb ids :=
  scan_eq cb ids.toArray 0 ids (by intros; simp)

def run (plan : Accepting.Plan) (cb : Callback) (ids : Array Nat) (needle : Nat) : Outcome :=
  if plan.windowWidth = 2 then
    match scan cb ids 0 (ids.size - 1) with
    | .error reason => .failure reason
    | .ok (n, ordered) =>
      let pc := if ordered then plan.whenTrue else plan.whenFalse
      if pc = 3 then .panic n plan.message
      else if pc = 5 ∧ plan.needleField = 2 then
        match MatchRelA4AcceptArrays.search ids needle with
        | none => .failure .searchRead
        | some (.ok _) => .returned n true
        | some (.error _) => .returned n false
      else .failure .searchRead
  else .failure .firstIndex

theorem run_exact (plan : Accepting.Plan) (cb : Callback) (ids : List Nat) (needle : Nat) :
    run plan cb ids.toArray needle =
      Accepting.run plan cb Accepting.arraySearch ⟨[],0,needle⟩ ids := by
  simp only [run, Accepting.run, List.size_toArray, scan_array, Accepting.arraySearch]
  rfl

def accept {mir : String} (c : EdgeRoute.Certificate mir) (g : Graph) (ids : List Nat) :
    Option Bool :=
  (run c.graph.methods.accept.plan c.graph.methods.accept.callback ids.toArray g.exit).bit

theorem accept_exact {mir : String} (c : EdgeRoute.Certificate mir) (g : Graph) (ids : List Nat) :
    accept c g ids = ArrayPublicMatch.accept c g ids := by
  simp only [accept, ArrayPublicMatch.accept, Accepting.method, run_exact]

end RegexRel.SourceMatch.Trust.PackedAccept
