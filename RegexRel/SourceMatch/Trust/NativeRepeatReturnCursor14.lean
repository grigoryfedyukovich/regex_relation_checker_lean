module

public import RegexRel.SourceMatch.Trust.NativeRepeatReturn14
public import RegexRel.SourceMatch.Trust.MirClassCursor14

/-! Slot 1 supplies the same exclusive receiver returned by the atom.
The repetition peek borrows a shared child, reads through it, and releases
it. The entire carried state remains available to the next block. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeRepeatReturnCursor14

open NativeRepeatReturn14 (Look Ready Image onLook reduced)
open NativeFrame14 (Stack Region)
open MirBorrow14 (Cell Ref read)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related)
open MirClassCursor14 (inspected)
open RustParserStream (Entry)

abbrev State (cfg carry : Type) := Cell (Cursor cfg) × carry

def project (item : Option Entry) : Look :=
  item.map fun e => (e.offset,e.character)

def peek : NativeRepeatReturn14.Peek (State cfg carry) Ref := fun (c,v) r => do
  let out ← MirClassCursor14.peek c r
  return ((out.cell,v),project out.item)

theorem peek_exact (c : Cell (Cursor cfg)) (r : Ref) (cursor : Cursor cfg) (v : carry)
    (live : read c r = some cursor) (exclusive : r.loan.kind = .exclusive) (related : Related cursor) :
    peek (c,v) r = some ((inspected c,v),project (RustParserStream.peek cursor.input cursor.pos)) := by
  simp [peek,MirClassCursor14.peek_exact c r cursor live exclusive related]

theorem peek_restores (c : Cell (Cursor cfg)) (r : Ref) (cursor : Cursor cfg)
    (live : read c r = some cursor) (exclusive : r.loan.kind = .exclusive) :
    read (inspected c) r = some cursor ∧ read (inspected c) (MirBorrow14.handle c .shared) = none ∧
      (inspected c).next = c.next+1 ∧ (inspected c).loans = c.loans := by
  have on : MirBorrow14.active c r = true := by
    unfold MirBorrow14.read at live
    split at live
    · assumption
    · contradiction
  have head := (of_decide_eq_true on).2.2
  have diff : r.loan ≠ (MirBorrow14.handle c .shared).loan := by
    intro eq
    have kind := congrArg MirBorrow14.Loan.kind eq
    simp [MirBorrow14.handle,exclusive] at kind
  refine ⟨(MirClassCursor14.read_inspected c r).trans live,?_,rfl,rfl⟩
  simp [MirBorrow14.read,MirBorrow14.active,inspected,head,diff]

/-- The checked continuation consumes the result already in slot 4. The
live cursor supplies the lookahead and stays at the atom's terminal scalar. -/
theorem returned (im : Image lines) {cap : Nat} {f : Region}
    {s : Stack (NativeRepeatReturn14.Value Ref err)} {r : Ref} {x : NativeRepeatReturn14.Expr}
    (h : Ready cap f s r (.ok x)) (c : Cell (Cursor cfg)) (cursor : Cursor cfg) (v : carry)
    (live : read c r = some cursor) (exclusive : r.loan.kind = .exclusive) (related : Related cursor) :
    im.resume cap f s (c,v) peek =
      some (onLook f s x (inspected c,v) (project (RustParserStream.peek cursor.input cursor.pos))) ∧
    read (inspected c) r = some cursor ∧ read (inspected c) (MirBorrow14.handle c .shared) = none := by
  have run := NativeRepeatReturn14.returned h _ _ peek _ (peek_exact c r cursor v live exclusive related)
  have restores := peek_restores c r cursor live exclusive
  exact ⟨run,restores.1,restores.2.1⟩

theorem residual (im : Image lines) {cap : Nat} {f : Region}
    {s : Stack (NativeRepeatReturn14.Value Ref err)} {r : Ref} {e : err}
    (h : Ready cap f s r (.error e)) (c : Cell (Cursor cfg)) (v : carry) :
    im.resume cap f s (c,v) peek = some ⟨59,(c,v),reduced f s e⟩ :=
  NativeRepeatReturn14.residual h (c,v) peek

end RegexRel.SourceMatch.Trust.NativeRepeatReturnCursor14
