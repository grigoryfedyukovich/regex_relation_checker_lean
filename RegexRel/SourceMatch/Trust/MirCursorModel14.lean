module

public import RegexRel.SourceMatch.Trust.MirCursorAdmission14

/-! Strengthen the local cursor proofs to the existing UTF-8 stream model.
Repeated parser calls may reuse the same exclusive receiver. Each shared
child loan is retired, the parent retains its identity, and the next
observable item and cursor position follow the stream model. No caller can
supply an arbitrary returned item or cursor increment. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirCursorModel14

open MirBorrow14 (Cell Ref Kind read active)
open MirCursor14 (Cursor)
open RustParserStream (Entry)

def Related (s : Cursor cfg) : Prop := s.entries = RustParserStream.charIndices s.input

theorem initial_related (input : String) (data : cfg) :
    Related (MirCursor14.initial input data) := rfl

theorem peek_model (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg)
    (live : read c r = some s) (shared : r.loan.kind = .shared) (related : Related s) :
    MirCursor14.peekBody c (MirCursor14.peekArgs r) =
      some (.optionalEntry (RustParserStream.peek s.input s.pos)) := by
  rw [MirCursor14.peek_exact c r s live shared]
  simp [RustParserStream.peek,Related] at related ⊢
  rw [related]

theorem ahead_model (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg) (d : Nat)
    (live : read c r = some s) (shared : r.loan.kind = .shared) (related : Related s) :
    MirCursor14.aheadBody c (MirCursor14.aheadArgs r d) =
      if s.pos+d < 2^64 then some (.optionalEntry (RustParserStream.peekN s.input s.pos d)) else none := by
  rw [MirCursor14.ahead_exact c r s d live shared]
  simp [Related] at related
  rw [related]
  rfl

theorem offset_model (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg)
    (live : read c r = some s) (shared : r.loan.kind = .shared) (related : Related s) :
    MirOffset14.body c (MirCursor14.peekArgs r) =
      some (.index (RustParserStream.currentOffset s.input s.pos)) := by
  rw [MirOffset14.offset_exact c r s live shared]
  simp [Related] at related
  rw [related]
  rfl

def advance (s : Cursor cfg) : Cursor cfg :=
  {s with pos := (RustParserStream.bump s.input s.pos).2}

def updated (c : Cell (Cursor cfg)) (s : Cursor cfg) : Cell (Cursor cfg) :=
  {c with next := c.next+1, contents := some (advance s)}

def trace (s : Cursor cfg) : List Nat :=
  if (RustParserStream.peek s.input s.pos).isSome then [0,1,2,3,4,5] else [0,1,2,5]

theorem advance_related (s : Cursor cfg) (related : Related s) : Related (advance s) := related

theorem advance_same_input (s : Cursor cfg) :
    (advance s).input = s.input ∧ (advance s).entries = s.entries ∧ (advance s).config = s.config :=
  ⟨rfl,rfl,rfl⟩

theorem read_updated (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg)
    (live : read c r = some s) : read (updated c s) r = some (advance s) := by
  have issued : active c r = true := by
    unfold MirBorrow14.read at live
    split at live
    · assumption
    · contradiction
  have same : active (updated c s) r = active c r := rfl
  rw [MirBorrow14.read,same,issued]
  rfl

theorem update_valid (c : Cell (Cursor cfg)) (s : Cursor cfg) (valid : MirBorrow14.Valid c) :
    MirBorrow14.Valid (updated c s) := by
  constructor
  · intro l member
    exact Nat.lt_succ_of_lt (valid.1 l member)
  · exact valid.2

/-- The old child's token cannot be reused when a later cursor operation
    starts. The parent loan and epoch stay fixed across all successful
    calls; only the next free token advances. -/
theorem update_retains_identity (c : Cell (Cursor cfg)) (s : Cursor cfg) :
    (updated c s).owner = c.owner ∧ (updated c s).epoch = c.epoch ∧
    (updated c s).loans = c.loans ∧ (updated c s).next = c.next+1 :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- No overflow can occur on a successful read from a representable
    UTF-8 index: the next scalar index is at most the scalar count. -/
theorem bump_model (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg)
    (live : read c r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.toList.length < 2^64) :
    MirBump14.body c (MirBump14.parentArgs r) =
      some ⟨updated c s,(RustParserStream.bump s.input s.pos).1,trace s⟩ := by
  have content : c.contents = some s := by
    unfold MirBorrow14.read at live
    split at live
    · exact live
    · contradiction
  rw [MirBump14.body_exact c r s live exclusive]
  have index : s.entries[s.pos]? = RustParserStream.peek s.input s.pos := by
    rw [show s.entries = RustParserStream.charIndices s.input from related]
    rfl
  rw [index]
  cases got : RustParserStream.peek s.input s.pos with
  | none => simp [updated,advance,trace,RustParserStream.bump,got,content]
  | some e =>
    have inside := (RustParserStream.bump_success s.input s.pos e got).2.1
    have fits : s.pos+1 < 18446744073709551616 := by
      change s.input.toList.length < 18446744073709551616 at width
      omega
    simp [updated,advance,trace,RustParserStream.bump,got,fits]

structure Run (cfg : Type) where
  cell : Cell (Cursor cfg)
  items : List (Option Entry)

def run (r : Ref) : Nat → Cell (Cursor cfg) → Option (Run cfg)
  | 0,c => some ⟨c,[]⟩
  | n+1,c => do
    let one ← MirBump14.body c (MirBump14.parentArgs r)
    let rest ← run r n one.cell
    return ⟨rest.cell,one.item::rest.items⟩

def expected (s : Cursor cfg) : Nat → List (Option Entry) × Cursor cfg
  | 0 => ([],s)
  | n+1 =>
    let rest := expected (advance s) n
    ((RustParserStream.bump s.input s.pos).1::rest.1,rest.2)
termination_by n => n

theorem expected_preserves (s : Cursor cfg) (n : Nat) :
    (expected s n).2.input = s.input ∧ (expected s n).2.entries = s.entries ∧
      (expected s n).2.config = s.config := by
  induction n generalizing s with
  | zero => simp [expected]
  | succ n ih =>
    simpa [expected,advance] using ih (advance s)

def finalCell (c : Cell (Cursor cfg)) (s : Cursor cfg) (n : Nat) : Cell (Cursor cfg) :=
  {c with next := c.next+n,contents := some (expected s n).2}

/-- Every finite sequence of calls to the checked local operation
    refines the pure stream steps, including repeated calls after EOF.
    The original mutable receiver survives the entire sequence and no
    suspended child handle appears in the final loan stack. -/
theorem run_exact (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg) (n : Nat)
    (live : read c r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.toList.length < 2^64) :
    run r n c = some ⟨finalCell c s n,(expected s n).1⟩ := by
  induction n generalizing c s with
  | zero =>
    have contents : c.contents = some s := by
      unfold MirBorrow14.read at live
      split at live
      · exact live
      · contradiction
    simp [run,finalCell,expected,← contents]
  | succ n ih =>
    rw [run,bump_model c r s live exclusive related width]
    have nextWidth : (advance s).input.toList.length < 2^64 := width
    have next := ih (updated c s) (advance s) (read_updated c r s live)
      (advance_related s related) nextWidth
    change (run r n (updated c s)).bind (fun rest => some (⟨rest.cell,(RustParserStream.bump s.input s.pos).1::rest.items⟩ : Run cfg)) = _
    rw [next]
    simp [finalCell,expected,updated,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem run_preserves_receiver (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg) (n : Nat)
    (live : read c r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.toList.length < 2^64) :
    ∃ result, run r n c = some result ∧
      read result.cell r = some (expected s n).2 ∧ result.cell.next = c.next+n ∧
      result.cell.loans = c.loans ∧ result.cell.epoch = c.epoch := by
  refine ⟨⟨finalCell c s n,(expected s n).1⟩,run_exact c r s n live exclusive related width,?_,rfl,rfl,rfl⟩
  have issued : active c r = true := by
    unfold MirBorrow14.read at live
    split at live
    · assumption
    · contradiction
  have same : active (finalCell c s n) r = active c r := rfl
  rw [MirBorrow14.read,same,issued]
  rfl

end RegexRel.SourceMatch.Trust.MirCursorModel14
