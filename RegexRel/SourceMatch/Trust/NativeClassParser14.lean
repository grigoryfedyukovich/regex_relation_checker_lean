module

public import RegexRel.SourceMatch.Trust.NativeClassEnd14
public import RegexRel.SourceMatch.Trust.NativeClassReserve14

/-! Replace the typed member unions and both typed publication branches
in the same caller. This leaves cursor and token decoding at the typed
boundary. The final observation includes the entire paid journal. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassParser14

open NativeClassReplay14 (Image Caller Ready execute plan)
open NativeClassEnd14 (ReturnedClass finish model view closeByte)
open NativeClassScan14 (InputCell)
open NativeClassWalk14 (bind_assoc)
open NativeClassReserve14 (room quick)
open NativeClassTail14 (vacant)
open MirPaid14 (Exec Meter lift)
open MirPaidClassWalk14 (Entered)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related)
open MirBorrow14 (Ref read)
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy)
open ParserSites (Result)

theorem bind_same (x : Exec α) (f g : α → Exec β)
    (eq : ∀ a, x.output = .ok (some a) → f a = g a) :
    MirPaid14.bind x f = MirPaid14.bind x g := by
  rcases x with ⟨paid,h|v⟩
  · rfl
  · cases v with
    | none => rfl
    | some a =>
      change (f a).prepend paid = (g a).prepend paid
      rw [eq a rfl]

variable (im : Image raw manifest) (m : Meter) (a : Address) (r : Ref) (start fuel owner : Nat)
  (cell : InputCell) (c : Caller) (s : Cursor Policy)

def walk (invert : Bool) : Exec ReturnedClass :=
  MirPaid14.bind (execute im a r start fuel owner false cell m c) (finish m c s start invert)

theorem walk_eq (invert : Bool) (ready : Ready c) (slots : vacant c)
    (live : read cell r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64)
    (space : room im a r start fuel owner false cell c) :
    MirPaid14.bind (walk im m a r start fuel owner cell c s invert) view =
      MirPaid14.bind (MirPaidClassWalk14.walk m im.parser im.sets.norm.classes.sh.esc.cls im.esc
        im.native.member.code.program a r start fuel owner false ⟨[],0⟩ cell)
        (model m im.native.member.code.program start owner s.config.alphabet invert) := by
  have fit := NativeClassReserve14.fit im a r start fuel owner false cell c space
  rw [walk,← NativeClassReplay14.walk_eq im a r start fuel owner false cell m c ready fit,
    bind_assoc,bind_assoc]
  apply bind_same
  intro out success
  obtain ⟨edge,⟨v,hist⟩,_⟩ := NativeClassExit14.returned im a r start fuel owner false cell m c
    ready fit success
  have locals := NativeClassTail14.locals_ready im a r start fuel owner false cell m c ready fit slots success
  have close := NativeClassReserve14.publication im a r start fuel owner false cell m c ready space
    success hist.valid.read s.config.alphabet (!invert)
  apply NativeClassEnd14.terminal m im.native.member.code start owner s invert hist locals _ close
  intro last stop closed
  have ec := edge.symm.trans closed
  obtain ⟨byte,lastFits,_,_⟩ := NativeClassSpan14.closing im.parser im.sets.norm.classes.sh.esc.cls im.esc
    live exclusive related width ec
  exact byte.trans_lt lastFits

def run : Exec ReturnedClass :=
  MirPaid14.bind (lift (read cell r)) fun before =>
  MirPaid14.bind (lift (MirClassHead14.negate im.parser im.sets.norm.classes.sh.esc.cls cell r)) fun head =>
  MirPaid14.bind (lift (read head.cell r)) fun after =>
    walk im m a r start (before.input.toList.length+1) owner head.cell c after head.chosen

def complete (m : Meter) (code : ClassCompilation.Program) (start owner : Nat)
    (mode : Alphabet) : Result Entered → Exec (Result NativeClassEnd14.View)
  | .error fault => MirPaid14.pure (.error fault)
  | .ok e => model m code start owner mode e.invert (.ok e.result)

def reference (mode : Alphabet) :=
  MirPaid14.bind (MirPaidClassWalk14.afterOpen m im.parser im.sets.norm.classes.sh.esc.cls im.esc
    im.native.member.code.program a r start owner cell)
      (complete m im.native.member.code.program start owner mode)

theorem trace (ready : Ready c) (slots : vacant c)
    (live : read cell r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64) (position : s.pos = start+1)
    (space : quick c.limit (s.input.toList.length+1) < 2^63) :
    MirPaid14.bind (run im m a r start owner cell c) view =
      reference im m a r start owner cell s.config.alphabet := by
  rw [run,reference,MirPaidClassWalk14.afterOpen,live,MirPaid14.lift_some,MirPaid14.lift_some,
    MirClassHead14.negate_exact im.parser im.sets.norm.classes.sh.esc.cls cell r s start
      live exclusive related width position]
  cases inv : ClassLoop.negated ClassLoop.control s.input start
  · have rd := (MirClassCursor14.read_inspected cell r).trans live
    simp only [Bool.false_eq_true,ite_false,MirPaid14.lift_some,rd]
    rw [walk_eq im m a r start _ owner _ c s false ready slots rd exclusive related width
      (NativeClassReserve14.sufficient _ _ _ _ _ _ _ _ _ space),bind_assoc]
    apply bind_same
    intro item _
    cases item <;> rfl
  · let next := MirClassItem14.finalCell cell s 2 (start+2)
    let after := {s with pos := start+2}
    have rd : read next r = some after := MirClassItem14.read_final cell r s 2 (start+2) live
    simp only [ite_true,MirPaid14.lift_some]
    change MirPaid14.bind (MirPaid14.bind (lift (read next r)) _) _ = _
    rw [rd,MirPaid14.lift_some]
    change MirPaid14.bind (walk im m a r start (s.input.toList.length+1) owner next c after true) view = _
    rw [walk_eq im m a r start _ owner next c after true ready slots rd exclusive related width
      (NativeClassReserve14.sufficient _ _ _ _ _ _ _ _ _ space),bind_assoc]
    apply bind_same
    intro item _
    cases item <;> rfl

end RegexRel.SourceMatch.Trust.NativeClassParser14
