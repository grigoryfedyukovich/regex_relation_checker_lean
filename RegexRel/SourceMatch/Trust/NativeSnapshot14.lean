module

public import RegexRel.SourceMatch.Trust.NativeSnapshotReplay14
public import RegexRel.SourceMatch.Trust.NativeSnapshotPublish14

/-! A halted pinned class returns the executable snapshot of an actual
refused gate, with the complete Vec census and original journal prefix.
The capture follows the same cursor bump and negation selection. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeSnapshot14

open NativeClassReplay14 (Caller Image Ready)
open NativeClassEnd14 (ReturnedClass)
open NativeClassReserve14 (room quick)
open NativeClassRefusalCapture14 (Snapshot Observed replay)
open NativeClassRefusal14 (Stopped)
open NativeSnapshotMember14 (Census)
open NativeCensusRegistry14 (Exact)
open NativeClassScan14 (InputCell)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related updated)
open MirBorrow14 (Ref read)
open MirPaid14 (Meter)
open MatchRelB2MirEndpoint (Address)
open RustParserStream (Entry peek currentOffset)
open RegexSourceLanguage (Policy)

def walk (im : Image raw manifest) (m : Meter) (a : Address) (r : Ref) (start fuel owner : Nat)
    (cell : InputCell) (c : Caller) (s : Cursor Policy) (invert : Bool) : Observed ReturnedClass :=
  NativeClassRefusalCapture14.bind (replay im a r start fuel owner cell m c)
    (NativeClassRefusalCapture14.finish m c s start invert)

theorem walk_receipt (im : Image raw manifest) (m : Meter) (a : Address) (r : Ref) (start fuel owner : Nat)
    (cell : InputCell) (c : Caller) (s : Cursor Policy) (invert : Bool) :
    (walk im m a r start fuel owner cell c s invert).receipt =
      NativeClassParser14.walk im m a r start fuel owner cell c s invert := by
  simp only [walk, NativeClassParser14.walk, NativeClassRefusalCapture14.bind_receipt,
    NativeClassRefusalCapture14.replay_receipt, NativeClassRefusalCapture14.finish_receipt]

theorem refused_walk {im : Image raw manifest} {m : Meter} {a : Address} {r : Ref}
    {start fuel owner : Nat} {cell : InputCell} {c : Caller} {s : Cursor Policy} {invert : Bool}
    {halt : Journal.Halt}
    (ready : Ready c) (exactly : Exact c.u.owners c.kept)
    (space : room im a r start fuel owner false cell c)
    (ran : (NativeClassParser14.walk im m a r start fuel owner cell c s invert).output = .error halt) :
    ∃ snap : Snapshot, (walk im m a r start fuel owner cell c s invert).live = some snap ∧ Census snap ∧
      Stopped (im := im) m a r start fuel owner cell c s invert
        (NativeClassParser14.walk im m a r start fuel owner cell c s invert).admitted halt := by
  have stopped := NativeClassRefusal14.walk ready exactly space ran
  have proven : ∃ snap : Snapshot,
      (walk im m a r start fuel owner cell c s invert).live = some snap ∧ Census snap := by
    rcases stopped with member | publication
    · obtain ⟨_,_,_,_,_,_,stoppedReplay,_⟩ := member
      have denied : (NativeClassReplay14.execute im a r start fuel owner false cell m c).output =
          .error halt := congrArg Journal.Receipt.output stoppedReplay
      have bound := NativeClassReserve14.fit im a r start fuel owner false cell c space
      obtain ⟨_,_,_,_,_,_,_,_,cut,_,census,captured,_⟩ := NativeSnapshotReplay14.denied ready exactly bound denied
      have outcome : (replay im a r start fuel owner cell m c).receipt.output = .error halt := by
        rw [NativeClassRefusalCapture14.replay_receipt]
        exact denied
      exact ⟨NativeSnapshotMember14.snapshot cut, by simpa [walk, NativeClassRefusalCapture14.bind, outcome] using captured,
        census.1⟩
    · obtain ⟨_,_,out,v,last,stop,_,replayed,edge,halted,live,_⟩ := publication
      have enough := NativeClassReserve14.publication im a r start fuel owner false cell m c
        ready space (congrArg Journal.Receipt.output replayed) live.live.valid.read s.config.alphabet (!invert)
      obtain ⟨snap,captured,census,_⟩ :=
        NativeSnapshotPublish14.denied live enough (congrArg Journal.Receipt.output halted)
      have outcome : (replay im a r start fuel owner cell m c).receipt.output = .ok (some out) := by
        rw [NativeClassRefusalCapture14.replay_receipt,replayed]
      have refused : (NativeClassRefusalCapture14.publish m start c out.machine (currentOffset s.input start)
          (NativeClassEnd14.closeByte s stop) s.config.alphabet (!invert)).receipt.output = .error halt := by
        rw [NativeClassRefusalCapture14.publish_receipt,halted]
      exact ⟨snap, by simpa [walk, NativeClassRefusalCapture14.bind, outcome,
        NativeClassRefusalCapture14.finish, edge, refused] using captured, census⟩
  obtain ⟨snap, observed, census⟩ := proven
  exact ⟨snap,observed,census,stopped⟩

private theorem parser {im : Image raw manifest} {m : Meter} {a : Address} {r : Ref} {start owner : Nat}
    {cell : InputCell} {c : Caller} {s : Cursor Policy} {halt : Journal.Halt}
    (ready : Ready c) (exactly : Exact c.u.owners c.kept)
    (live : read cell r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64) (position : s.pos = start+1)
    (space : quick c.limit (s.input.toList.length+1) < 2^63)
    (ran : (NativeClassParser14.run im m a r start owner cell c).output = .error halt) :
    ∃ snap head after invert, (NativeClassRefusalCapture14.parser im m a r start owner cell c).live = some snap ∧
      Census snap ∧
      Stopped (im := im) m a r start (s.input.toList.length+1) owner head c after invert
        (NativeClassParser14.run im m a r start owner cell c).admitted halt := by
  have route := MirClassHead14.negate_exact im.parser im.sets.norm.classes.sh.esc.cls cell r s start
    live exclusive related width position
  cases inv : ClassLoop.negated ClassLoop.control s.input start
  · let head := MirClassCursor14.inspected cell
    have readHead : read head r = some s := (MirClassCursor14.read_inspected cell r).trans live
    have capture : NativeClassRefusalCapture14.parser im m a r start owner cell c =
        walk im m a r start (s.input.toList.length+1) owner head c s false := by
      simp [NativeClassRefusalCapture14.parser, NativeClassRefusalCapture14.bind, NativeClassRefusalCapture14.plain,
        head, live, route, inv, readHead, MirPaid14.lift, Journal.Receipt.pure, Journal.Receipt.prepend, walk]
    have actual := congrArg Observed.receipt capture
    rw [NativeClassRefusalCapture14.parser_receipt, walk_receipt] at actual
    rw [actual] at ran ⊢
    have bound := NativeClassReserve14.sufficient im a r start _ owner false head c space
    obtain ⟨snap, observed, census, stopped⟩ := refused_walk ready exactly bound ran
    exact ⟨snap,head,s,false,capture.symm ▸ observed,census,stopped⟩
  · let head := MirClassItem14.finalCell cell s 2 (start+2)
    let after := {s with pos := start+2}
    have readHead : read head r = some after := MirClassItem14.read_final cell r s 2 (start+2) live
    have chosen : MirClassHead14.negate im.parser im.sets.norm.classes.sh.esc.cls cell r =
        some ⟨head,true⟩ := by
      rw [route]
      simp only [inv,ite_true]
      rfl
    have capture : NativeClassRefusalCapture14.parser im m a r start owner cell c =
        walk im m a r start (s.input.toList.length+1) owner head c after true := by
      simp [NativeClassRefusalCapture14.parser, NativeClassRefusalCapture14.bind, NativeClassRefusalCapture14.plain,
        live, chosen, readHead, MirPaid14.lift, Journal.Receipt.pure, Journal.Receipt.prepend, walk]
    have actual := congrArg Observed.receipt capture
    rw [NativeClassRefusalCapture14.parser_receipt, walk_receipt] at actual
    rw [actual] at ran ⊢
    have bound := NativeClassReserve14.sufficient im a r start _ owner false head c space
    obtain ⟨snap, observed, census, stopped⟩ := refused_walk ready exactly bound ran
    exact ⟨snap,head,after,true,capture.symm ▸ observed,census,stopped⟩

/-- The executable snapshot itself has the certified census at the first
refusal of a class selected by the pinned atom dispatcher. -/
theorem atom {im : NativeAtomClass14.Image raw manifest} {m : Meter} {a : Address}
    {r : Ref} {owner : Nat} {cell : InputCell} {c : Caller} {s : Cursor Policy} {halt : Journal.Halt}
    (ready : Ready c) (exactly : Exact c.u.owners c.kept)
    (live : read cell r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64)
    {e : Entry} (atOpen : peek s.input s.pos = some e) (bracket : e.character = '[')
    (space : quick c.limit (s.input.toList.length+1) < 2^63)
    (ran : (NativeAtomClass14.run im m a r owner cell c).output = .error halt) :
    ∃ snap head after invert, (NativeClassRefusalCapture14.atom im m a r owner cell c).live = some snap ∧
      Census snap ∧
      Stopped (im := im.cls.parser) m a r s.pos (s.input.toList.length+1) owner head c after invert
        (NativeAtomClass14.run im m a r owner cell c).admitted halt := by
  obtain ⟨route, after, _⟩ := NativeAtomClass14.routed im r cell s live exclusive related width atOpen bracket
  rw [NativeAtomClass14.run, route, MirPaid14.lift_some, NativeClassPinned14.run] at ran ⊢
  have width' : ({s with pos := s.pos+1} : Cursor Policy).input.utf8ByteSize < 2^64 := width
  obtain ⟨snap,head,final,invert,observed,census,stopped⟩ :=
    parser (s := {s with pos := s.pos+1}) ready exactly after exclusive related width' rfl space ran
  exact ⟨snap,head,final,invert, by simpa [NativeClassRefusalCapture14.atom, route,
    NativeClassRefusalCapture14.bind, NativeClassRefusalCapture14.plain, MirPaid14.lift,
    Journal.Receipt.pure, Journal.Receipt.prepend] using observed,census,stopped⟩

end RegexRel.SourceMatch.Trust.NativeSnapshot14
