module

public import RegexRel.SourceMatch.Trust.NativeClassNext14

/-! A successful returned class cannot retreat before its opening bracket.
Each captured member advances and the final bracket bumps once. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeQuantRunClassSpan14

open NativeClassScan14 (InputCell)
open NativeClassWalk14 (scan)
open NativeClassReplay14 (Caller Ready)
open NativeClassReserve14 (quick)
open NativeClassDeliver14 (Delivered)
open MirBorrow14 (read Ref)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related)
open MirClassCursor14 (inspected)
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy)
open RustParserStream (peek Entry)

theorem scan_progress {mir : String} (i : ClassAdmission12.Image (Artifact.rows mir))
    (route : ClassRoute.Image mir) (esc : EscapeCursor13.Image (Artifact.rows mir))
    {a : Address} {r : Ref} {start fuel owner : Nat} {seen : Bool}
    {c last : InputCell} {s : Cursor Policy} {stop : Nat}
    (live : read c r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64)
    (ran : (scan i route esc a r start fuel owner seen c).exit = some (.ok (last,stop))) :
    s.pos < stop := by
  induction fuel generalizing owner seen c s with
  | zero => simp [scan,NativeClassWalk14.endOfFuel,live,NativeClassScan14.missing] at ran
  | succ n ih =>
    rw [scan] at ran
    simp only [NativeClassScan14.edge,live,MirClassHead14.head_exact i c r s seen live exclusive related,Id.run,Pure.pure] at ran
    have liveHead : read (inspected c) r = some s := (MirClassCursor14.read_inspected c r).trans live
    cases head : peek s.input s.pos with
    | none => simp [head,ClassLoop.head,ClassLoop.control,NativeClassScan14.missing] at ran
    | some e =>
      rw [head,ClassLoop.head_present] at ran
      by_cases closing : (seen && e.character == ']') = true
      · have take := MirClassCursor14.take_exact (inspected c) r s liveHead exclusive related width
        rw [head] at take
        simp only [closing,ite_true,take,Option.map_some] at ran
        change some (Except.ok (MirCursorModel14.updated (inspected c) s,s.pos+1) :
          ParserSites.Result (InputCell × Nat)) = some (Except.ok (last,stop)) at ran
        have same := congrArg Prod.snd (Except.ok.inj (Option.some.inj ran))
        change s.pos+1 = stop at same
        omega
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
              rw [ClassLoop.item_exact,MatchRelB2MirClassRefine.item_exact] at parsed
              have advanced := (RustParserClass.item_progress s.input s.pos k token parsed).1
              let after : Cursor Policy := {s with pos := k}
              have readNext : read (MirClassItem14.finalCell (inspected c) s delta k) r = some after :=
                MirClassItem14.read_final _ r s delta k liveHead
              exact advanced.trans (ih (s := after) readNext (show Related after from related) width ran)

theorem walk_progress (im : NativeClassReplay14.Image raw manifest) (m : MirPaid14.Meter) (a : Address)
    (r : Ref) (start owner : Nat) (cell : InputCell) (c : Caller) (s : Cursor Policy)
    {last : InputCell} {stop : Nat} {d : Delivered} (invert : Bool) (ready : Ready c)
    (live : read cell r = some s) (exclusive : r.loan.kind = .exclusive) (related : Related s)
    (width : s.input.utf8ByteSize < 2^64) (space : quick c.limit (s.input.toList.length+1) < 2^63)
    (ran : (NativeClassParser14.walk im m a r start (s.input.toList.length+1) owner cell c s invert).output =
      .ok (some (.ok last stop d))) : s.pos < stop := by
  rw [NativeClassParser14.walk] at ran
  obtain ⟨out,success,finished⟩ := NativeClassOutcome14.normal ran
  have room := NativeClassReserve14.sufficient im a r start _ owner false cell c space
  have fits := NativeClassReserve14.fit im a r start _ owner false cell c room
  obtain ⟨edge,_,_⟩ := NativeClassExit14.returned im a r start _ owner false cell m c ready fits success
  rw [NativeClassEnd14.finish] at finished
  cases e : out.exit with
  | none => rw [e] at finished; cases finished
  | some result =>
    rw [e] at finished
    cases result with
    | error fault =>
      cases clean : NativeClassAbort14.run c.cap c.f out.machine <;> rw [clean] at finished <;> cases finished
    | ok pair =>
      obtain ⟨after,endPos⟩ := pair
      dsimp only at finished
      obtain ⟨_,_,same⟩ := NativeClassOutcome14.normal finished
      cases same
      exact scan_progress im.parser im.sets.norm.classes.sh.esc.cls im.esc
        live exclusive related width (edge.symm.trans e)

theorem parse_progress (im : NativeClassReplay14.Image raw manifest) (m : MirPaid14.Meter) (a : Address)
    (r : Ref) (start owner : Nat) (cell : InputCell) (c : Caller) (s : Cursor Policy)
    {last : InputCell} {stop : Nat} {d : Delivered} (ready : Ready c)
    (live : read cell r = some s) (exclusive : r.loan.kind = .exclusive) (related : Related s)
    (width : s.input.utf8ByteSize < 2^64) (position : s.pos = start+1)
    (space : quick c.limit (s.input.toList.length+1) < 2^63)
    (ran : (NativeClassParser14.run im m a r start owner cell c).output =
      .ok (some (.ok last stop d))) : start < stop := by
  rw [NativeClassParser14.run,live,MirPaid14.lift_some,MirClassHead14.negate_exact im.parser im.sets.norm.classes.sh.esc.cls
    cell r s start live exclusive related width position,MirPaid14.lift_some] at ran
  cases inv : ClassLoop.negated ClassLoop.control s.input start
  · have rd := (MirClassCursor14.read_inspected cell r).trans live
    simp only [inv,Bool.false_eq_true,ite_false,MirPaid14.lift_some,rd] at ran
    have stepped := walk_progress im m a r start owner _ c s false ready rd exclusive related width space ran
    omega
  · let next := MirClassItem14.finalCell cell s 2 (start+2)
    let after := {s with pos := start+2}
    have rd : read next r = some after := MirClassItem14.read_final cell r s 2 (start+2) live
    simp only [inv,ite_true] at ran
    change (MirPaid14.bind (MirPaid14.lift (read next r)) _).output = _ at ran
    rw [rd,MirPaid14.lift_some] at ran
    have stepped := walk_progress im m a r start owner next c after true ready rd exclusive related width space ran
    change start+2 < stop at stepped
    omega

theorem returned_progress (im : NativeAtomClass14.Image raw manifest) (m : MirPaid14.Meter)
    (a : Address) (r : Ref) (owner : Nat) (cell : InputCell) (c : Caller) (s : Cursor Policy)
    {last : InputCell} {stop : Nat} {d : Delivered} (ready : Ready c)
    (live : read cell r = some s) (exclusive : r.loan.kind = .exclusive) (related : Related s)
    (width : s.input.utf8ByteSize < 2^64) {e : Entry}
    (found : peek s.input s.pos = some e) (bracket : e.character = '[')
    (space : quick c.limit (s.input.toList.length+1) < 2^63)
    (ran : (NativeAtomClass14.run im m a r owner cell c).output = .ok (some (.ok last stop d))) :
    s.pos < stop := by
  obtain ⟨first,after,_⟩ := NativeAtomClass14.routed im r cell s live exclusive related width found bracket
  rw [NativeAtomClass14.run,first,MirPaid14.lift_some] at ran
  exact parse_progress im.cls.parser m a r s.pos owner _ c {s with pos := s.pos+1}
    ready after exclusive related width rfl space ran

end RegexRel.SourceMatch.Trust.NativeQuantRunClassSpan14
