module

public import RegexRel.SourceMatch.Trust.NativeClassRefusalReplay14
public import RegexRel.SourceMatch.Trust.NativeClassRefusalPublish14

/-! A first paid refusal in the pinned class arm retains the actual heap
at its gate. Typed cursor selection drives the same replay and publication
as before. The exposed receipt has the original cut and accepted prefix. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassRefusal14

open NativeClassReplay14 (Caller Ready Image execute plan)
open NativeClassRefusalMember14 (Cut AtGate)
open NativeClassEnd14 (ReturnedClass)
open NativeClassReserve14 (room quick)
open NativeClassScan14 (InputCell)
open NativeCensusRegistry14 (Exact)
open MatchRelB2MirEndpoint (Address)
open MirBorrow14 (Ref read)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related updated)
open RegexSourceLanguage (Policy)
open RustParserStream (Entry peek currentOffset)
open MirPaid14 (Meter)

def AtMember {im : Image raw manifest} (m : Meter) (a : Address) (r : Ref)
    (start fuel owner : Nat) (cell : InputCell) (c : Caller) (paid : List ParserClassTimeline.Cut)
    (halt : Journal.Halt) : Prop :=
  ∃ pre x rest w, (plan im a r start fuel owner false cell).ops = pre ++ x :: rest ∧
    NativeClassExit14.prefixRun m start c pre = ⟨paid,.ok (some w)⟩ ∧
    execute im a r start fuel owner false cell m c = ⟨paid,.error halt⟩ ∧
    ∃ cut : Cut c w x, AtGate c w x cut ∧ NativeClassRefusalMember14.Valid c w x cut ∧
      NativeClassStep14.advance m start c.cap c.f w x c.kept = ⟨[],.error halt⟩

def AtPublication {im : Image raw manifest} (m : Meter) (a : Address) (r : Ref)
    (start fuel owner : Nat) (cell : InputCell) (c : Caller) (s : Cursor Policy) (invert : Bool)
    (paid : List ParserClassTimeline.Cut) (halt : Journal.Halt) : Prop :=
  ∃ prior pub out v last stop,
    paid = prior ++ pub ∧
    execute im a r start fuel owner false cell m c = ⟨prior,.ok (some out)⟩ ∧
    out.exit = some (.ok (last,stop)) ∧
    NativeClassGates14.run m start c out.machine (currentOffset s.input start)
      (NativeClassEnd14.closeByte s stop) s.config.alphabet (!invert) = ⟨pub,.error halt⟩ ∧
    NativeClassCensusReplay14.Complete c (plan im a r start fuel owner false cell).ops out.machine v ∧
    NativeClassRefusalPublish14.Receipt m start c out.machine s.config.alphabet (!invert) v.words pub halt

def Stopped {im : Image raw manifest} (m : Meter) (a : Address) (r : Ref)
    (start fuel owner : Nat) (cell : InputCell) (c : Caller) (s : Cursor Policy) (invert : Bool)
    (paid : List ParserClassTimeline.Cut) (halt : Journal.Halt) : Prop :=
  AtMember (im := im) m a r start fuel owner cell c paid halt ∨
    AtPublication (im := im) m a r start fuel owner cell c s invert paid halt

theorem walk {im : Image raw manifest} {m : Meter} {a : Address} {r : Ref} {start fuel owner : Nat}
    {cell : InputCell} {c : Caller} {s : Cursor Policy} {invert : Bool} {halt : Journal.Halt}
    (ready : Ready c) (exactly : Exact c.u.owners c.kept)
    (space : room im a r start fuel owner false cell c)
    (ran : (NativeClassParser14.walk im m a r start fuel owner cell c s invert).output = .error halt) :
    Stopped (im := im) m a r start fuel owner cell c s invert
      (NativeClassParser14.walk im m a r start fuel owner cell c s invert).admitted halt := by
  have fit := NativeClassReserve14.fit im a r start fuel owner false cell c space
  unfold NativeClassParser14.walk at ran ⊢
  cases walk : (execute im a r start fuel owner false cell m c).output with
  | error denied =>
    have same : denied = halt := by simpa [MirPaid14.bind,Journal.Receipt.bind,walk] using ran
    subst denied
    obtain ⟨pre,x,rest,paid,w,steps,prefixRun,stopped,cut⟩ :=
      NativeClassRefusalReplay14.denied ready exactly fit walk
    rw [stopped]
    exact .inl ⟨pre,x,rest,w,steps,prefixRun,stopped,cut⟩
  | ok next =>
    cases next with
    | none =>
      simp only [MirPaid14.bind,Journal.Receipt.bind,walk,Journal.Receipt.prepend] at ran
      cases ran
    | some out =>
      let execution := execute im a r start fuel owner false cell m c
      have prefixEq : execution = ⟨execution.admitted,.ok (some out)⟩ :=
        congrArg (Journal.Receipt.mk execution.admitted) walk
      have finished : (NativeClassEnd14.finish m c s start invert out).output = .error halt := by
        simpa [MirPaid14.bind,Journal.Receipt.bind,Journal.Receipt.prepend,walk] using ran
      obtain ⟨v, complete⟩ := NativeClassCensusReplay14.returned ready exactly fit walk
      unfold NativeClassEnd14.finish at finished
      cases edge : out.exit with
      | none => rw [edge] at finished; cases finished
      | some terminal =>
        rw [edge] at finished
        cases terminal with
        | error _ => cases finished
        | ok pair =>
          obtain ⟨last,stop⟩ := pair
          let publication := NativeClassGates14.run m start c out.machine
            (currentOffset s.input start) (NativeClassEnd14.closeByte s stop)
            s.config.alphabet (!invert)
          have stopped : publication.output = .error halt := by
            cases o : publication.output with
            | error f => simpa [publication,MirPaid14.bind,Journal.Receipt.bind,o] using finished
            | ok delivered =>
              cases delivered <;> simp [publication,MirPaid14.bind,Journal.Receipt.bind,
                MirPaid14.lift,MirPaid14.pure,Journal.Receipt.pure,Journal.Receipt.prepend,o] at finished
          have enough := NativeClassReserve14.publication im a r start fuel owner false cell m c
            ready space walk complete.live.valid.read s.config.alphabet (!invert)
          have receipt := NativeClassRefusalPublish14.denied complete enough stopped
          have pubEq : publication = ⟨publication.admitted,.error halt⟩ :=
            congrArg (Journal.Receipt.mk publication.admitted) stopped
          have endEq : NativeClassEnd14.finish m c s start invert out =
              ⟨publication.admitted,.error halt⟩ := by
            rw [NativeClassEnd14.finish,edge]
            change MirPaid14.bind publication _ = _
            rw [pubEq]
            rfl
          have admitted : (MirPaid14.bind execution (NativeClassEnd14.finish m c s start invert)).admitted =
              execution.admitted ++ publication.admitted := by
            rw [MirPaid14.bind, Journal.Receipt.bind]
            have head : execution.output = .ok (some out) := walk
            rw [head]
            change ((NativeClassEnd14.finish m c s start invert out).prepend execution.admitted).admitted = _
            rw [endEq]
            rfl
          rw [admitted]
          exact .inr ⟨execution.admitted,publication.admitted,out,v,last,stop,rfl,prefixEq,edge,pubEq,
            complete,receipt⟩

theorem parser {im : Image raw manifest} {m : Meter} {a : Address} {r : Ref} {start owner : Nat}
    {cell : InputCell} {c : Caller} {s : Cursor Policy} {halt : Journal.Halt}
    (ready : Ready c) (exactly : Exact c.u.owners c.kept)
    (live : read cell r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64) (position : s.pos = start+1)
    (space : quick c.limit (s.input.toList.length+1) < 2^63)
    (ran : (NativeClassParser14.run im m a r start owner cell c).output = .error halt) :
    ∃ head after invert, read head r = some after ∧
      NativeClassParser14.run im m a r start owner cell c =
        NativeClassParser14.walk im m a r start (s.input.toList.length+1) owner head c after invert ∧
      Stopped (im := im) m a r start (s.input.toList.length+1) owner head c after invert
        (NativeClassParser14.run im m a r start owner cell c).admitted halt := by
  have routed := MirClassHead14.negate_exact im.parser im.sets.norm.classes.sh.esc.cls
    cell r s start live exclusive related width position
  cases inv : ClassLoop.negated ClassLoop.control s.input start
  · have readHead := (MirClassCursor14.read_inspected cell r).trans live
    have actual : NativeClassParser14.run im m a r start owner cell c =
        NativeClassParser14.walk im m a r start (s.input.toList.length+1) owner
          (MirClassCursor14.inspected cell) c s false := by
      simp [NativeClassParser14.run, live, routed, inv, readHead]
    have bound := NativeClassReserve14.sufficient im a r start _ owner false
      (MirClassCursor14.inspected cell) c space
    exact ⟨_,s,false,readHead,actual,actual.symm ▸ walk ready exactly bound
      ((congrArg Journal.Receipt.output actual).symm.trans ran)⟩
  · let head := MirClassItem14.finalCell cell s 2 (start+2)
    let after := {s with pos := start+2}
    have readHead : read head r = some after := MirClassItem14.read_final cell r s 2 (start+2) live
    have actual : NativeClassParser14.run im m a r start owner cell c =
        NativeClassParser14.walk im m a r start (s.input.toList.length+1) owner head c after true := by
      rw [NativeClassParser14.run, live, MirPaid14.lift_some, routed]
      simp only [inv,ite_true,MirPaid14.lift_some]
      change MirPaid14.bind (MirPaid14.lift (read head r)) _ = _
      rw [readHead,MirPaid14.lift_some]
      rfl
    have bound := NativeClassReserve14.sufficient im a r start _ owner false head c space
    exact ⟨head,after,true,readHead,actual,actual.symm ▸ walk ready exactly bound
      ((congrArg Journal.Receipt.output actual).symm.trans ran)⟩

theorem atom {im : NativeAtomClass14.Image raw manifest} {m : Meter} {a : Address}
    {r : Ref} {owner : Nat} {cell : InputCell} {c : Caller} {s : Cursor Policy} {halt : Journal.Halt}
    (ready : Ready c) (exactly : Exact c.u.owners c.kept)
    (live : read cell r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64)
    {e : Entry} (atOpen : peek s.input s.pos = some e) (bracket : e.character = '[')
    (space : quick c.limit (s.input.toList.length+1) < 2^63)
    (ran : (NativeAtomClass14.run im m a r owner cell c).output = .error halt) :
    ∃ head after invert, read head r = some after ∧
      NativeAtomClass14.run im m a r owner cell c =
        NativeClassParser14.walk im.cls.parser m a r s.pos (s.input.toList.length+1) owner head c after invert ∧
      Stopped (im := im.cls.parser) m a r s.pos (s.input.toList.length+1) owner head c after invert
        (NativeAtomClass14.run im m a r owner cell c).admitted halt := by
  obtain ⟨route, after, _⟩ := NativeAtomClass14.routed im r cell s live exclusive related width atOpen bracket
  rw [NativeAtomClass14.run, route, MirPaid14.lift_some, NativeClassPinned14.run] at ran ⊢
  exact parser (s := {s with pos := s.pos+1}) ready exactly after exclusive related width rfl space ran

end RegexRel.SourceMatch.Trust.NativeClassRefusal14
