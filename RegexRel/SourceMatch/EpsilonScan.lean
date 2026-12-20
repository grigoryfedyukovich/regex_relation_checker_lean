module

public import RegexRel.SourceMatch.EpsilonMachine

/-!
# Both mark-and-push loops

The seed iterator yields owned IDs. The slice iterator yields shared
references to IDs in the same row until it is exhausted. Immutability of
the row justifies using the same value for reads in blocks 20, 22 and 23.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Epsilon

open MatchRelA4ClosureStorage (Live arrays)

abbrev Frame := Live (Array Bool) (Array Nat)

inductive Site where
  | seed
  | target
  deriving DecidableEq, Repr

def Site.next : Site → Nat
  | .seed => 5 | .target => 18

def Site.index : Site → Nat
  | .seed => 8 | .target => 20

def Site.push : Site → Nat
  | .seed => 12 | .target => 23

/-- Exhausting the owned iterator drops it at bb9. The borrowed slice
iterator has no drop terminator. -/
def exhausted : (p : Site) → Segment p.next 13
  | .seed => ⟨[6,9,13], rfl⟩
  | .target => ⟨[19,13], rfl⟩

def present : (p : Site) → Segment p.next p.index
  | .seed => ⟨[6,8], rfl⟩
  | .target => ⟨[19,20], rfl⟩

def duplicate : (p : Site) → Segment p.index p.next
  | .seed => ⟨[10,5], rfl⟩
  | .target => ⟨[21,18], rfl⟩

def mark : (p : Site) → Segment p.index p.push
  | .seed => ⟨[10,11,12], rfl⟩
  | .target => ⟨[21,22,23], rfl⟩

def repeatLoop : (p : Site) → Segment p.push p.next
  | .seed => ⟨[5], rfl⟩
  | .target => ⟨[18], rfl⟩

/-- The shared borrow ends before the mutable borrow. Only a successful
read of false enables writing the same cell and then pushing the same ID. -/
def visit (p : Site) (slots id : Nat) (w : Frame) : Run p.next p.next Frame :=
  match w.flags[id]? with
  | none => .stop p.index (present p) (.bitmap id)
  | some true => .ok ((present p).chain (duplicate p)) w
  | some false =>
    let changed := w.flags.setIfInBounds id true
    let written := (present p).chain (mark p)
    if w.pending.size < slots then
      .ok (written.chain (repeatLoop p)) ⟨changed, w.pending.push id⟩
    else .stop p.push written (.stack w.pending.size)

theorem visit_eq (p : Site) (slots id : Nat) (w : Frame) :
    (visit p slots id w).result = MatchRelA4ClosureStorage.offer arrays true true slots id w := by
  unfold visit MatchRelA4ClosureStorage.offer
  simp only [arrays]
  cases read : w.flags[id]? with
  | none => rfl
  | some b =>
    cases b
    · by_cases room : w.pending.size < slots <;> simp [room, Run.result]
    · rfl

theorem fresh_writes (p : Site) {slots id : Nat} {w : Frame}
    (unseen : w.flags[id]? = some false) (room : w.pending.size < slots) :
    id < w.flags.size ∧ ∃ w', (visit p slots id w).result = some w' ∧
      w'.flags.size = w.flags.size ∧ w'.flags[id]? = some true ∧
      w'.pending = w.pending.push id ∧ w'.pending.size ≤ slots ∧
      ∀ j, j ≠ id → w'.flags[j]? = w.flags[j]? := by
  have bound := (Array.getElem?_eq_some_iff.mp unseen).1
  refine ⟨bound, ⟨w.flags.setIfInBounds id true, w.pending.push id⟩, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · simp [visit, unseen, room, Run.result]
  · simp
  · simp [Array.setIfInBounds, bound]
  · simpa using Nat.succ_le_of_lt room
  · intro j neq
    simp [Array.setIfInBounds, bound, Ne.symm neq]

theorem seen_skips (p : Site) {slots id : Nat} {w : Frame}
    (seen : w.flags[id]? = some true) :
    (visit p slots id w).result = some w ∧
    p.push ∉ (visit p slots id w).trace := by
  cases p <;> simp [visit, seen, Run.result, Run.trace, present, duplicate, Segment.chain, Site.push]

theorem bad_index (p : Site) {slots id : Nat} {w : Frame} (bad : w.flags.size ≤ id) :
    (visit p slots id w).fault = some (p.index, .bitmap id) := by
  simp [visit, Array.getElem?_eq_none bad, Run.fault]

/-- The tail of the input represents the residual iterator after next(). -/
def scan (p : Site) (slots : Nat) : List Nat → Frame → Run p.next 13 Frame
  | [], w => .ok (exhausted p) w
  | id :: more, w => (visit p slots id w).andThen (scan p slots more)

theorem scan_eq (p : Site) (slots : Nat) (ids : List Nat) (w : Frame) :
    (scan p slots ids w).result = MatchRelA4ClosureStorage.scan arrays true true slots ids w := by
  induction ids generalizing w with
  | nil => rfl
  | cons id more ih =>
    rw [scan, Run.bind_result, visit_eq, MatchRelA4ClosureStorage.scan]
    exact congrArg (Option.bind _) (funext ih)

end RegexRel.SourceMatch.Epsilon
