module

public import RegexRel.SourceMatch.Trust.NativeClassLimit14

/-! A successful atom returns the same receiver and the new allocation
frontier. In particular the next atom need not assume an independent
UTF-8 input, configuration, cursor loan, or free suffix. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassNext14

open NativeClassReplay14 (Caller Ready Image)
open NativeClassDeliver14 (Delivered)
open NativeClassScan14 (InputCell)
open NativeClassReserve14 (quick)
open NativeClassParser14 (walk run)
open NativeClassEnd14 (ReturnedClass finish)
open NativeClassOutcome14 (normal)
open MirPaid14 (Meter)
open MirBorrow14 (Ref read)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related)
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy)
open RustParserStream (Entry peek)

variable (im : Image raw manifest) (m : Meter) (a : Address) (r : Ref)
  (start owner : Nat) (cell : InputCell) (c : Caller) (s : Cursor Policy)
  {last : InputCell} {stop : Nat} {d : Delivered}

theorem walked (invert : Bool) (ready : Ready c) (live : read cell r = some s)
    (exclusive : r.loan.kind = .exclusive) (related : Related s)
    (width : s.input.utf8ByteSize < 2^64)
    (space : quick c.limit (s.input.toList.length+1) < 2^63)
    (ran : (walk im m a r start (s.input.toList.length+1) owner cell c s invert).output =
      .ok (some (.ok last stop d))) :
    read last r = some {s with pos := stop} ∧ d.limit ≤ quick c.limit (s.input.toList.length+1) := by
  rw [walk] at ran
  obtain ⟨out,success,finished⟩ := normal ran
  have room := NativeClassReserve14.sufficient im a r start _ owner false cell c space
  have fits := NativeClassReserve14.fit im a r start _ owner false cell c room
  obtain ⟨edge,⟨v,hist⟩,_⟩ := NativeClassExit14.returned im a r start _ owner false cell m c
    ready fits success
  rw [finish] at finished
  cases e : out.exit with
  | none => rw [e] at finished; cases finished
  | some item =>
    rw [e] at finished
    cases item with
    | error fault =>
      cases clean : NativeClassAbort14.run c.cap c.f out.machine <;>
        rw [clean] at finished <;> cases finished
    | ok pair =>
      obtain ⟨after,endPos⟩ := pair
      dsimp only at finished
      obtain ⟨delivered,returned,done⟩ := normal finished
      cases done
      have closing := NativeClassSpan14.closing im.parser im.sets.norm.classes.sh.esc.cls
        im.esc live exclusive related width (edge.symm.trans e)
      exact ⟨closing.2.2.1,(NativeClassLimit14.gate hist.valid.read returned).trans_le
        (NativeClassLimit14.bounds im a r start _ owner false cell m c ready space success
          hist.valid.read _ _)⟩

theorem parsed (ready : Ready c) (live : read cell r = some s)
    (exclusive : r.loan.kind = .exclusive) (related : Related s)
    (width : s.input.utf8ByteSize < 2^64) (position : s.pos = start+1)
    (space : quick c.limit (s.input.toList.length+1) < 2^63)
    (ran : (run im m a r start owner cell c).output = .ok (some (.ok last stop d))) :
    read last r = some {s with pos := stop} ∧ d.limit ≤ quick c.limit (s.input.toList.length+1) := by
  rw [run,live,MirPaid14.lift_some,MirClassHead14.negate_exact im.parser im.sets.norm.classes.sh.esc.cls
    cell r s start live exclusive related width position,MirPaid14.lift_some] at ran
  cases inv : ClassLoop.negated ClassLoop.control s.input start
  · have rd := (MirClassCursor14.read_inspected cell r).trans live
    simp only [inv,Bool.false_eq_true,ite_false,MirPaid14.lift_some,rd] at ran
    exact walked im m a r start owner _ c s false ready rd exclusive related width space ran
  · let next := MirClassItem14.finalCell cell s 2 (start+2)
    let after := {s with pos := start+2}
    have rd : read next r = some after := MirClassItem14.read_final cell r s 2 (start+2) live
    simp only [inv,ite_true] at ran
    change (MirPaid14.bind (MirPaid14.lift (read next r)) _).output = _ at ran
    rw [rd,MirPaid14.lift_some] at ran
    exact walked im m a r start owner next c after true ready rd exclusive related width space ran

theorem returned (image : NativeAtomClass14.Image raw manifest)
    (ready : Ready c) (live : read cell r = some s)
    (exclusive : r.loan.kind = .exclusive) (related : Related s)
    (width : s.input.utf8ByteSize < 2^64)
    {e : Entry} (atOpen : peek s.input s.pos = some e) (bracket : e.character = '[')
    (space : quick c.limit (s.input.toList.length+1) < 2^63)
    (ran : (NativeAtomClass14.run image m a r owner cell c).output = .ok (some (.ok last stop d))) :
    read last r = some {s with pos := stop} ∧ d.limit ≤ quick c.limit (s.input.toList.length+1) := by
  obtain ⟨first,after,_⟩ := NativeAtomClass14.routed image r cell s live exclusive related width atOpen bracket
  rw [NativeAtomClass14.run,first,MirPaid14.lift_some] at ran
  exact parsed image.cls.parser m a r s.pos owner _ c {s with pos := s.pos+1}
    ready after exclusive related width rfl space ran

end RegexRel.SourceMatch.Trust.NativeClassNext14
