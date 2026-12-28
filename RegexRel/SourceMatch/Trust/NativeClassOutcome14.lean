module

public import RegexRel.SourceMatch.Trust.NativeClassParser14

/-! Invert a completed parser run to recover the machine before the
final drop, the actual exit and the return path, without assuming any
intermediate machine or publication. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassOutcome14

open NativeClassReplay14 (Caller Ready Image execute plan)
open NativeClassWalk14 (Returned Physical)
open NativeClassExit14 (Live)
open NativeClassTail14 (vacant)
open NativeClassParser14 (walk run)
open NativeClassEnd14 (ReturnedClass finish closeByte)
open NativeClassScan14 (InputCell)
open NativeClassReserve14 (room quick)
open MirPaid14 (Exec Meter)
open MirCursor14 (Cursor)
open MirBorrow14 (read Ref)
open MirCursorModel14 (Related)
open MirPaidClassUnion14 (State)
open RustParserStream (currentOffset)
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy)

theorem normal {x : Exec α} {f : α → Exec β} {result : β}
    (ran : (MirPaid14.bind x f).output = .ok (some result)) :
    ∃ a, x.output = .ok (some a) ∧ (f a).output = .ok (some result) := by
  rcases x with ⟨xs,h|v⟩
  · contradiction
  · cases v with
    | none => cases ran
    | some a => exact ⟨a,rfl,ran⟩

def Exit (c : Caller) (r : Ref) (input : String) (start : Nat) (mode : Alphabet)
    (invert : Bool) (out : Returned) (v : State) : ReturnedClass → Prop
  | .error fault cleaned =>
    out.exit = some (.error fault) ∧ NativeClassAbort14.Effect c.f c.kept out.machine cleaned
  | .ok last stop d =>
    out.exit = some (.ok (last,stop)) ∧
    currentOffset input (stop-1) + 1 = currentOffset input stop ∧
    currentOffset input stop < 2^64 ∧
    (∃ after, read last r = some after ∧ after.pos = stop ∧ after.input = input) ∧
    NativeClassDeliver14.Post c out.machine (currentOffset input start)
      (currentOffset input (stop-1)) (!invert) mode v.words d

variable (im : Image raw manifest) (m : Meter) (a : Address) (r : Ref) (start fuel owner : Nat)
  (cell : InputCell) (c : Caller) (s : Cursor Policy)

theorem exit (invert : Bool) (ready : Ready c) (slots : vacant c)
    (live : read cell r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64)
    (space : room im a r start fuel owner false cell c) {result : ReturnedClass}
    (ran : (walk im m a r start fuel owner cell c s invert).output = .ok (some result)) :
    ∃ out v, (execute im a r start fuel owner false cell m c).output = .ok (some out) ∧
      Live c (plan im a r start fuel owner false cell).ops out.machine v ∧
      Exit c r s.input start s.config.alphabet invert out v result := by
  rw [walk] at ran
  obtain ⟨out,success,finished⟩ := normal ran
  have fit := NativeClassReserve14.fit im a r start fuel owner false cell c space
  obtain ⟨edge,⟨v,hist⟩,_⟩ := NativeClassExit14.returned im a r start fuel owner false cell m c
    ready fit success
  refine ⟨out,v,success,hist,?_⟩
  rw [finish] at finished
  cases e : out.exit with
  | none => rw [e] at finished; cases finished
  | some item =>
    rw [e] at finished
    cases item with
    | error fault =>
      obtain ⟨cleaned,done,effect⟩ := NativeClassAbort14.succeeds hist.valid
      simp only [done,Option.map_some,MirPaid14.lift,Journal.Receipt.pure,
        Except.ok.injEq,Option.some.injEq] at finished
      subst result
      exact ⟨e,effect⟩
    | ok pair =>
      obtain ⟨last,stop⟩ := pair
      obtain ⟨byte,endFits,final,_⟩ := NativeClassSpan14.closing im.parser im.sets.norm.classes.sh.esc.cls
        im.esc live exclusive related width (edge.symm.trans e)
      have locals := NativeClassTail14.locals_ready im a r start fuel owner false cell m c ready fit slots success
      have enough := NativeClassReserve14.publication im a r start fuel owner false cell m c ready space
        success hist.valid.read s.config.alphabet (!invert)
      dsimp only at finished
      obtain ⟨d,returned,lastResult⟩ := normal finished
      have post := NativeClassCompare14.returned m start hist locals (byte.trans_lt endFits) enough
        (start := currentOffset s.input start) returned
      cases lastResult
      exact ⟨e,byte,endFits,⟨_,final,rfl,rfl⟩,post.1⟩

def Reached (input : String) (mode : Alphabet) (result : ReturnedClass) : Prop :=
  ∃ head out v, room im a r start (input.toList.length+1) owner false head c ∧
    (execute im a r start (input.toList.length+1) owner false head m c).output = .ok (some out) ∧
    Live c (plan im a r start (input.toList.length+1) owner false head).ops out.machine v ∧
    Exit c r input start mode (ClassLoop.negated ClassLoop.control input start) out v result

theorem reached (ready : Ready c) (slots : vacant c)
    (live : read cell r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64) (position : s.pos = start+1)
    (space : quick c.limit (s.input.toList.length+1) < 2^63) {result : ReturnedClass}
    (ran : (run im m a r start owner cell c).output = .ok (some result)) :
    Reached im m a r start owner c s.input s.config.alphabet result := by
  rw [run,live,MirPaid14.lift_some,MirClassHead14.negate_exact im.parser im.sets.norm.classes.sh.esc.cls
    cell r s start live exclusive related width position,MirPaid14.lift_some] at ran
  unfold Reached
  cases inv : ClassLoop.negated ClassLoop.control s.input start
  · have rd := (MirClassCursor14.read_inspected cell r).trans live
    simp only [inv,Bool.false_eq_true,ite_false,MirPaid14.lift_some,rd] at ran
    have valid := NativeClassReserve14.sufficient im a r start _ owner false (MirClassCursor14.inspected cell) c space
    obtain ⟨out,v,good,history,final⟩ := exit im m a r start _ owner _ c s false ready slots
      rd exclusive related width valid ran
    exact ⟨_,out,v,valid,good,history,final⟩
  · let next := MirClassItem14.finalCell cell s 2 (start+2)
    let after := {s with pos := start+2}
    have rd : read next r = some after := MirClassItem14.read_final cell r s 2 (start+2) live
    simp only [inv,ite_true] at ran
    change (MirPaid14.bind (MirPaid14.lift (read next r)) _).output = _ at ran
    rw [rd,MirPaid14.lift_some] at ran
    have valid := NativeClassReserve14.sufficient im a r start _ owner false next c space
    obtain ⟨out,v,good,history,final⟩ := exit im m a r start _ owner next c after true ready slots
      rd exclusive related width valid ran
    exact ⟨next,out,v,valid,good,history,final⟩

end RegexRel.SourceMatch.Trust.NativeClassOutcome14
