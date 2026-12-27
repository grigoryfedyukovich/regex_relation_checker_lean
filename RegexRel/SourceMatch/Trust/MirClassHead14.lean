module

public import RegexRel.SourceMatch.Trust.MirClassCursor14

/-! Class entry and loop-head decisions use the actual typed cursor
observations. The negation prefix starts after the opening bracket;
the captured caret decision alone can consume the next scalar. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirClassHead14

open MirBorrow14 (Cell Ref read)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related updated advance)
open MirClassCursor14 (Decision peek take inspected)
open ClassExec12 (optionTag)
open ClassCode12 (boolBranch)
open RustParserStream (Entry)

def marker (code : ClassCode12.Negation) (item : Option Entry) : Bool :=
  let tag := code.peek.target (optionTag item)
  let tag := if tag = 3 then
    match item with | some e => code.marker.target e.character.toNat | none => 30
    else tag
  boolBranch code.bump (tag == 4) == 6

def negate {mir : String} (i : ClassAdmission12.Image (Artifact.rows mir)) (route : ClassRoute.Image mir)
    (c : Cell (Cursor cfg)) (r : Ref) : Option (Decision cfg) := do
  guard (route.program.negPeek = 1)
  let observed ← peek c r
  if marker i.code.negation observed.item then
    guard (route.program.negBump = 7)
    let consumed ← take observed.cell r
    return ⟨consumed.cell,true⟩
  else return ⟨observed.cell,false⟩

theorem marker_exact (s : String) (start : Nat) :
    marker ClassCode12.Negation.canonical (RustParserStream.peek s (start+1)) =
      ClassLoop.negated ClassLoop.control s start := by
  rw [← ClassExec12.negated_exact]
  rfl

theorem negate_exact {mir : String} (i : ClassAdmission12.Image (Artifact.rows mir)) (route : ClassRoute.Image mir)
    (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg) (start : Nat)
    (live : read c r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64) (position : s.pos = start+1) :
    negate i route c r =
      let chosen := ClassLoop.negated ClassLoop.control s.input start
      some ⟨if chosen then
        {c with next := c.next+2,contents := some {s with pos := start+2}}
        else inspected c,chosen⟩ := by
  unfold negate
  rw [MirClassCursor14.peek_exact c r s live exclusive related,route.expected,i.canonical]
  simp only [Bind.bind,Option.bind_some]
  have taken := MirClassCursor14.take_exact (inspected c) r s
    ((MirClassCursor14.read_inspected c r).trans live) exclusive related width
  rw [← marker_exact,← position]
  cases found : RustParserStream.peek s.input s.pos with
  | none => rfl
  | some e =>
    rw [found] at taken
    by_cases selected : marker ClassCode12.Negation.canonical (some e) = true
    · change (if marker ClassCode12.Negation.canonical (some e) then (do
          guard (ClassRoute.canonical.negBump = 7)
          let consumed ← take (inspected c) r
          return (⟨consumed.cell,true⟩ : Decision cfg))
        else some ⟨inspected c,false⟩) = _
      rw [selected,taken]
      have foundAt : RustParserStream.peek s.input (start+1) = some e := position ▸ found
      simp [ClassRoute.canonical,inspected,updated,advance,RustParserStream.bump,foundAt,position,Nat.add_assoc]
    · simp [show ClassAdmission12.Code.canonical.negation = ClassCode12.Negation.canonical from rfl,
        selected,inspected,ClassRoute.canonical,guard]

structure HeadResult (cfg : Type) where
  cell : Cell (Cursor cfg)
  edge : Nat

def head {mir : String} (i : ClassAdmission12.Image (Artifact.rows mir))
    (c : Cell (Cursor cfg)) (r : Ref) (seen : Bool) : Option (HeadResult cfg) := do
  let observed ← peek c r
  return ⟨observed.cell,ClassExec12.head i.code.head seen observed.item⟩

theorem head_exact {mir : String} (i : ClassAdmission12.Image (Artifact.rows mir))
    (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg) (seen : Bool)
    (live : read c r = some s) (exclusive : r.loan.kind = .exclusive) (related : Related s) :
    head i c r seen = some ⟨inspected c,
      ClassLoop.head ClassLoop.control seen (RustParserStream.peek s.input s.pos)⟩ := by
  unfold head
  rw [MirClassCursor14.peek_exact c r s live exclusive related,i.canonical]
  simp only [Bind.bind,Option.bind_some]
  rw [show ClassAdmission12.Code.canonical.head = ClassCode12.Head.canonical from rfl,
      ClassExec12.head_exact]
  rfl

end RegexRel.SourceMatch.Trust.MirClassHead14
