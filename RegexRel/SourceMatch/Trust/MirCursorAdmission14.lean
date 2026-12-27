module

public import RegexRel.SourceMatch.Trust.MirIntervalAdmission14
public import RegexRel.SourceMatch.Trust.MirBump14
public import RegexRel.SourceMatch.Trust.MirOffset14

/-! The six method/callback layouts checked here are the complete selected
cursor bodies, including every local operand, field projection, primitive
call, first-party call, branch, overflow assertion and return. Local
execution is given by MirCursor14, MirBump14 and MirOffset14. Their
standard-library operations use logical value contracts. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirCursorAdmission14

open PublicPin (Body Bound)
open MirIntervalAdmission14 (blockShape select)
open MirBorrow14 (Cell Ref read Kind)
open MirCursor14 (Cursor)

structure Template where
  body : Body
  blocks : List (List String × String)

def ctor : Template := ⟨PublicPin.pin53936,[
  ([], "_4 = core::str::<impl str>::char_indices(copy _1) -> [return: bb1, unwind unreachable];"),
  ([], "_3 = <CharIndices<'_> as Iterator>::collect::<Vec<(usize, char)>>(move _4) -> [return: bb2, unwind unreachable];"),
  (["_0 = Parser::<'_> { input: copy _1, chars: move _3, pos: const 0_usize, config: copy _2 };"],"return;")]⟩

def peek : Template := ⟨PublicPin.pin53957,[
  (["_4 = &((*_1).1: std::vec::Vec<(usize, char)>);"],"_3 = <Vec<(usize, char)> as Deref>::deref(move _4) -> [return: bb1, unwind unreachable];"),
  (["_5 = copy ((*_1).2: usize);"],"_2 = core::slice::<impl [(usize, char)]>::get::<usize>(copy _3, move _5) -> [return: bb2, unwind unreachable];"),
  ([],"_0 = std::option::Option::<&(usize, char)>::copied(move _2) -> [return: bb3, unwind unreachable];"),
  ([],"return;")]⟩

def ahead : Template := ⟨PublicPin.pin53984,[
  (["_5 = &((*_1).1: std::vec::Vec<(usize, char)>);"],"_4 = <Vec<(usize, char)> as Deref>::deref(move _5) -> [return: bb1, unwind unreachable];"),
  (["_7 = copy ((*_1).2: usize);","_8 = AddWithOverflow(copy _7, copy _2);"],
    r###"assert(!move (_8.1: bool), "attempt to compute `{} + {}`, which would overflow", move _7, copy _2) -> [success: bb2, unwind unreachable];"###),
  (["_6 = move (_8.0: usize);"],"_3 = core::slice::<impl [(usize, char)]>::get::<usize>(copy _4, move _6) -> [return: bb3, unwind unreachable];"),
  ([],"_0 = std::option::Option::<&(usize, char)>::copied(move _3) -> [return: bb4, unwind unreachable];"),
  ([],"return;")]⟩

def bump : Template := ⟨PublicPin.pin54020,[
  (["_2 = &(*_1);"],"_0 = Parser::<'_>::peek(move _2) -> [return: bb1, unwind unreachable];"),
  (["_4 = &_0;"],"_3 = std::option::Option::<(usize, char)>::is_some(move _4) -> [return: bb2, unwind unreachable];"),
  ([],"switchInt(move _3) -> [0: bb5, otherwise: bb3];"),
  (["_5 = AddWithOverflow(copy ((*_1).2: usize), const 1_usize);"],
    r###"assert(!move (_5.1: bool), "attempt to compute `{} + {}`, which would overflow", copy ((*_1).2: usize), const 1_usize) -> [success: bb4, unwind unreachable];"###),
  (["((*_1).2: usize) = move (_5.0: usize);"],"goto -> bb5;"),
  ([],"return;")]⟩

def offset : Template := ⟨PublicPin.pin54060,[
  ([],"_3 = Parser::<'_>::peek(copy _1) -> [return: bb1, unwind unreachable];"),
  ([],"_2 = std::option::Option::<(usize, char)>::map::<usize, {closure@src/parser.rs:112:18: 112:31}>(move _3, const ZeroSized: {closure@src/parser.rs:112:18: 112:31}) -> [return: bb2, unwind unreachable];"),
  (["_5 = no_retag copy ((*_1).0: &str);"],"_4 = core::str::<impl str>::len(copy _5) -> [return: bb3, unwind unreachable];"),
  ([],"_0 = std::option::Option::<usize>::unwrap_or(move _2, move _4) -> [return: bb4, unwind unreachable];"),
  ([],"return;")]⟩

def callback : Template := ⟨PublicPin.pin54090,[
  (["_0 = copy (_2.0: usize);"],"return;")]⟩

def templates : List Template := [ctor,peek,ahead,bump,offset,callback]

def check (rows : List String) (t : Template) : Bool :=
  (select t.body Fix04.PublicPin.pinBodies).any fun b =>
    b.check rows && b.blocks.map blockShape == t.blocks

structure Image (rows : List String) : Type where
  checked : templates.all (check rows) = true

def load (rows : List String) : Option (Image rows) :=
  if h : templates.all (check rows) = true then some ⟨h⟩ else none

def BoundTemplate (rows : List String) (t : Template) : Prop :=
  ∃ b, select t.body Fix04.PublicPin.pinBodies = some b ∧
    Bound b rows ∧ b.blocks.map blockShape = t.blocks

theorem Image.bound (im : Image rows) (t : Template) (member : t ∈ templates) :
    BoundTemplate rows t := by
  have h := List.all_eq_true.mp im.checked t member
  unfold check at h
  cases got : select t.body Fix04.PublicPin.pinBodies with
  | none => simp [got] at h
  | some b =>
    simp only [got,Option.any_some,Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨b,got,PublicPin.Body.check_iff.mp h.1,h.2⟩

theorem Image.new_execution (im : Image rows) (input : String) (data : cfg) :
    BoundTemplate rows ctor ∧
      MirCursor14.newBody (MirCursor14.createArgs input data) = some (.parser (MirCursor14.initial input data)) :=
  ⟨im.bound ctor (by simp [templates]),MirCursor14.new_exact input data⟩

theorem Image.peek_execution (im : Image rows) (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg)
    (live : read c r = some s) (shared : r.loan.kind = .shared) :
    BoundTemplate rows peek ∧
      MirCursor14.peekBody c (MirCursor14.peekArgs r) = some (.optionalEntry s.entries[s.pos]?) :=
  ⟨im.bound peek (by simp [templates]),MirCursor14.peek_exact c r s live shared⟩

theorem Image.ahead_execution (im : Image rows) (c : Cell (Cursor cfg)) (r : Ref)
    (s : Cursor cfg) (distance : Nat) (live : read c r = some s) (shared : r.loan.kind = .shared) :
    BoundTemplate rows ahead ∧ MirCursor14.aheadBody c (MirCursor14.aheadArgs r distance) =
      if s.pos+distance < 2^64 then some (.optionalEntry s.entries[s.pos+distance]?) else none :=
  ⟨im.bound ahead (by simp [templates]),MirCursor14.ahead_exact c r s distance live shared⟩

theorem Image.bump_execution (im : Image rows) (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg)
    (live : read c r = some s) (exclusive : r.loan.kind = .exclusive) :
    BoundTemplate rows bump ∧ BoundTemplate rows peek ∧
    MirBump14.body c (MirBump14.parentArgs r) =
      match s.entries[s.pos]? with
      | none => some ⟨{c with next := c.next+1},none,[0,1,2,5]⟩
      | some e =>
        if s.pos+1 < 2^64 then
          some ⟨{c with next := c.next+1,contents := some {s with pos := s.pos+1}},some e,[0,1,2,3,4,5]⟩
        else none :=
  ⟨im.bound bump (by simp [templates]),im.bound peek (by simp [templates]),MirBump14.body_exact c r s live exclusive⟩

theorem Image.offset_execution (im : Image rows) (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg)
    (live : read c r = some s) (shared : r.loan.kind = .shared) :
    BoundTemplate rows offset ∧ BoundTemplate rows peek ∧ BoundTemplate rows callback ∧
      MirOffset14.body c (MirCursor14.peekArgs r) =
        some (.index ((s.entries[s.pos]?.map RustParserStream.Entry.offset).getD s.input.utf8ByteSize)) :=
  ⟨im.bound offset (by simp [templates]),im.bound peek (by simp [templates]),im.bound callback (by simp [templates]),
    MirOffset14.offset_exact c r s live shared⟩

end RegexRel.SourceMatch.Trust.MirCursorAdmission14
