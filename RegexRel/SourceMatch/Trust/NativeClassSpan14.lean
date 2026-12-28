module

public import RegexRel.SourceMatch.Trust.NativeClassWalk14

/-! A successful scan exits by consuming the ASCII closing bracket. The
cursor is a scalar index, whereas the expression span uses byte offsets. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassSpan14

open NativeClassWalk14 (scan)
open NativeClassScan14 (edge InputCell)
open MirBorrow14 (Ref read)
open MirClassCursor14 (inspected)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related advance updated)
open RustParserStream (peek currentOffset)
open RegexSourceLanguage (Policy)
open MatchRelB2MirEndpoint (Address)

theorem closing {mir : String} (i : ClassAdmission12.Image (Artifact.rows mir))
    (route : ClassRoute.Image mir) (esc : EscapeCursor13.Image (Artifact.rows mir))
    {a : Address} {r : Ref} {start fuel owner : Nat} {seen : Bool}
    {c last : InputCell} {s : Cursor Policy} {stop : Nat}
    (live : read c r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64)
    (ran : (scan i route esc a r start fuel owner seen c).exit = some (.ok (last,stop))) :
    currentOffset s.input (stop-1) + 1 = currentOffset s.input stop ∧
      currentOffset s.input stop < 2^64 ∧
      read last r = some {s with pos := stop} ∧
      ∃ e, peek s.input (stop-1) = some e ∧ e.character = ']' := by
  induction fuel generalizing owner seen c s with
  | zero => simp [scan,NativeClassWalk14.endOfFuel,live,NativeClassScan14.missing] at ran
  | succ n ih =>
    rw [scan] at ran
    simp only [edge,live,MirClassHead14.head_exact i c r s seen live exclusive related,Id.run,Pure.pure] at ran
    have liveHead : read (inspected c) r = some s :=
      (MirClassCursor14.read_inspected c r).trans live
    cases head : peek s.input s.pos with
    | none =>
      simp [head,ClassLoop.head,ClassLoop.control,NativeClassScan14.missing] at ran
    | some e =>
      rw [head,ClassLoop.head_present] at ran
      by_cases closing : (seen && e.character == ']') = true
      · have char : e.character = ']' := eq_of_beq (Bool.and_eq_true_iff.mp closing).2
        have take := MirClassCursor14.take_exact (inspected c) r s liveHead exclusive related width
        rw [head] at take
        simp only [closing,ite_true,take,Option.map_some] at ran
        change some (Except.ok (updated (inspected c) s,s.pos+1) : ParserSites.Result (InputCell × Nat)) = some (Except.ok (last,stop)) at ran
        have pair := Except.ok.inj (Option.some.inj ran)
        simp only [Prod.mk.injEq] at pair
        obtain ⟨lastEq,stopEq⟩ := pair
        subst last
        subst stop
        have offsets := RustParserStream.bump_success s.input s.pos e head
        have endpoint := offsets.2.2.2.1
        rw [offsets.2.2.1,char,show ']'.utf8Size = 1 by decide] at endpoint
        refine ⟨by simpa using endpoint.symm,
          (RustParserStream.offset_bounded _ _).trans_lt width,?_,e,by simpa using head,char⟩
        simpa [advance,RustParserStream.bump,head] using
          MirCursorModel14.read_updated (inspected c) r s liveHead
      · simp only [closing] at ran
        obtain ⟨delta,item⟩ := MirClassItem14.item_exact i route esc (inspected c) r s seen
          liveHead exclusive related width
        rw [item] at ran
        cases parsed : ClassLoop.item ClassLoop.control s.input seen s.pos with
        | none => simp [parsed] at ran
        | some pair =>
          obtain ⟨token,k⟩ := pair
          simp only [parsed,Option.map_some] at ran
          cases meaning : ClassExec12.interpret i.code.range s.config s.input (!seen) s.pos k token with
          | error fault => simp [meaning] at ran
          | ok cls =>
            simp only [meaning] at ran
            cases decoded : NativeClassScan14.decode a owner s.config s.input (!seen) s.pos k cls token with
            | none => simp [decoded] at ran
            | some x =>
              simp only [decoded,NativeClassWalk14.Scan.cons] at ran
              let next := MirClassItem14.finalCell (inspected c) s delta k
              let after : Cursor Policy := {s with pos := k}
              have readNext : read next r = some after :=
                MirClassItem14.read_final _ r s delta k liveHead
              exact ih (s := after) readNext (show Related after from related) width ran

end RegexRel.SourceMatch.Trust.NativeClassSpan14
