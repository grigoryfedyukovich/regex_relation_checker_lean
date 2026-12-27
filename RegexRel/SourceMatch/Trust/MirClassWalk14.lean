module

public import RegexRel.SourceMatch.Trust.MirClassHead14
public import RegexRel.SourceMatch.Trust.MirClassItem14

/-! Execute the finite class walk on one live parser owner. Each
successful syntax-item call hands its actual updated receiver to
the next loop iteration. The closing bracket is also consumed by
the typed bump. The existing captured token-meaning and diagnostic
contract remains explicit; this does not model native allocation. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirClassWalk14

open MirBorrow14 (Cell Ref read)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related updated advance)
open MirClassCursor14 (inspected take)
open MirClassItem14 (finalCell)
open RustParserClass (ClassWalk)
open RegexSourceLanguage (Policy)
open ParserSites (Result bad incomplete abortAt)
open RustParserStream (sourceSpan)

structure WalkResult where
  cell : Cell (Cursor Policy)
  walked : ClassWalk

def walk {mir : String} (i : ClassAdmission12.Image (Artifact.rows mir)) (route : ClassRoute.Image mir)
    (esc : EscapeCursor13.Image (Artifact.rows mir)) (r : Ref) (start : Nat) :
    Nat → Bool → Cell (Cursor Policy) → Option (Result WalkResult)
  | 0,_,c => do
    let s ← read c r
    return .error (bad .unterminatedClass (sourceSpan s.input start s.pos) "unterminated character class")
  | n+1,seen,c => do
    let s ← read c r
    let current ← MirClassHead14.head i c r seen
    match current.edge with
    | 17 => return .error (bad .unterminatedClass (sourceSpan s.input start s.pos) "unterminated character class")
    | 19 =>
      match take current.cell r with
      | none => return .error (abortAt s.input s.pos)
      | some last => return .ok ⟨last.cell,⟨[],last.next⟩⟩
    | 27 =>
      match MirClassItem14.item i route esc current.cell r seen with
      | none => return .error (incomplete s.config s.input (!seen) s.pos)
      | some next =>
        match ClassExec12.interpret i.code.range s.config s.input (!seen) s.pos next.next next.item with
        | .error hit => return .error ⟨⟨hit.why,sourceSpan s.input s.pos next.next⟩,hit.output⟩
        | .ok cls =>
          let rest ← walk i route esc r start n true next.cell
          return rest.map (fun tail => ⟨tail.cell,⟨(next.item,cls)::tail.walked.entries,tail.walked.stop⟩⟩)
    | _ => return .error (abortAt s.input s.pos)

/-- The full finite walk has the same syntax result or diagnostic as
the admitted class loop. On successful return, its caller retains
the original parser identity and the actual stopping position. -/
theorem walk_exact {mir : String} (i : ClassAdmission12.Image (Artifact.rows mir)) (route : ClassRoute.Image mir)
    (esc : EscapeCursor13.Image (Artifact.rows mir)) (r : Ref) (start fuel : Nat)
    (seen : Bool) (c : Cell (Cursor Policy)) (s : Cursor Policy)
    (live : read c r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64) :
    ∃ n, walk i route esc r start fuel seen c =
      some ((ClassLoop.walk ClassLoop.control s.config s.input start fuel seen s.pos).map
        (fun result => ⟨finalCell c s n result.stop,result⟩)) := by
  induction fuel generalizing seen c s with
  | zero =>
    exact ⟨0,by simp [walk,live,ClassLoop.walk,Except.map]⟩
  | succ fuel ih =>
    rw [walk,live,MirClassHead14.head_exact i c r s seen live exclusive related,ClassLoop.walk]
    simp only [Bind.bind,Option.bind_some]
    have readHead : read (inspected c) r = some s := (MirClassCursor14.read_inspected c r).trans live
    cases found : RustParserStream.peek s.input s.pos with
    | none => exact ⟨0,rfl⟩
    | some e =>
      rw [ClassLoop.head_present]
      by_cases closing : (seen && e.character == ']') = true
      · rw [ite_eq_left closing]
        have took := MirClassCursor14.take_exact (inspected c) r s readHead exclusive related width
        rw [found] at took
        refine ⟨2,?_⟩
        rw [took]
        simp [finalCell,inspected,updated,advance,RustParserStream.bump,found,Nat.add_assoc,Except.map]
      · rw [ite_eq_right closing]
        obtain ⟨n,ran⟩ := MirClassItem14.item_exact i route esc (inspected c) r s seen readHead exclusive related width
        rw [ran]
        cases parsed : ClassLoop.item ClassLoop.control s.input seen s.pos with
        | none => exact ⟨0,rfl⟩
        | some pair =>
          obtain ⟨tok,k⟩ := pair
          simp only [Option.map_some]
          change ∃ j, (match ClassExec12.interpret i.code.range s.config s.input (!seen) s.pos k tok with
            | .error hit => some (Except.error ⟨⟨hit.why,sourceSpan s.input s.pos k⟩,hit.output⟩ : Result WalkResult)
            | .ok cls => (walk i route esc r start fuel true (finalCell (inspected c) s n k)).bind
                (fun (rest : Result WalkResult) => some (rest.map (fun (tail : WalkResult) => (⟨tail.cell,⟨(tok,cls)::tail.walked.entries,tail.walked.stop⟩⟩ : WalkResult))))) = _
          rw [i.canonical,show ClassAdmission12.Code.canonical.range = ClassCode12.Range.canonical from rfl,
            ClassExec12.interpret_exact]
          cases meaning : ClassLoop.interpret ClassLoop.control s.config s.input (!seen) s.pos k tok with
          | error hit => exact ⟨0,rfl⟩
          | ok cls =>
            let next := finalCell (inspected c) s n k
            let sk := {s with pos := k}
            have liveNext : read next r = some sk := MirClassItem14.read_final _ r s n k readHead
            obtain ⟨m,recursive⟩ := ih true next sk liveNext related width
            dsimp only
            -- Do not rewrite the certificate in the recursive call: only
            -- the interpreted range operand has a canonical projection.
            change ∃ j, ((walk i route esc r start fuel true next).bind
              (fun (rest : Result WalkResult) => some (rest.map (fun (tail : WalkResult) =>
                (⟨tail.cell,⟨(tok,cls)::tail.walked.entries,tail.walked.stop⟩⟩ : WalkResult))))) = _
            rw [recursive]
            refine ⟨1+n+m,?_⟩
            cases result : ClassLoop.walk ClassLoop.control s.config s.input start fuel true k with
            | error err => rfl
            | ok more => simp [result,finalCell,next,inspected,sk,Nat.add_assoc,Except.map]

end RegexRel.SourceMatch.Trust.MirClassWalk14
