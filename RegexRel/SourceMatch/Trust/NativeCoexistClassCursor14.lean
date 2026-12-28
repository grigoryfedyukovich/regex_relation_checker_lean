module

public import RegexRel.SourceMatch.Trust.NativeCoexistClass14
public import RegexRel.SourceMatch.Trust.NativeCoexistCursor14
public import RegexRel.SourceMatch.Trust.NativeQuantRunClassSpan14

/-! The admitted class span determines how many byte-backed bumps reach
the returned cursor. Its result vector and every retained vector stay
readable while these bumps write the receiver word. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCoexistClassCursor14

open NativeClassReplay14 (Caller Image Ready)
open NativeCoexist14 (Lower LayoutFits)
open NativeCoexistCursor14 (advance advance_exact)
open NativeClassScan14 (InputCell)
open MirBorrow14 (read Ref)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related)
open RegexSourceLanguage (Policy)
open RustParserStream (Entry peek currentOffset)

private theorem walk_stop {raw manifest} {im : Image raw manifest} {m addr receiver start owner cell}
    {c : Caller} {s : Cursor Policy} {invert last stop d}
    (ready : Ready c) (live : read cell receiver = some s) (exclusive : receiver.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64)
    (space : NativeClassReserve14.quick c.limit (s.input.toList.length+1) < 2^63)
    (ran : (NativeClassParser14.walk im m addr receiver start (s.input.toList.length+1) owner cell c s invert).output =
      .ok (some (.ok last stop d))) :
    stop ≤ s.entries.length := by
  have progress := NativeQuantRunClassSpan14.walk_progress im m addr receiver start owner cell c s
    invert ready live exclusive related width space ran
  unfold NativeClassParser14.walk at ran
  obtain ⟨out,executed,finished⟩ := NativeClassOutcome14.normal ran
  have room := NativeClassReserve14.sufficient im addr receiver start _ owner false cell c space
  have fits := NativeClassReserve14.fit im addr receiver start _ owner false cell c room
  obtain ⟨edge,_,_⟩ := NativeClassExit14.returned im addr receiver start _ owner false cell m c ready fits executed
  unfold NativeClassEnd14.finish at finished
  cases terminal : out.exit with
  | none => rw [terminal] at finished; cases finished
  | some payload =>
    rw [terminal] at finished
    cases payload with
    | error fault =>
      cases result : NativeClassAbort14.run c.cap c.f out.machine <;> rw [result] at finished <;> cases finished
    | ok pair =>
      obtain ⟨last',endPos⟩ := pair
      obtain ⟨_,_,same⟩ := NativeClassOutcome14.normal finished
      have stopEq : endPos = stop := by cases same; rfl
      obtain ⟨_,_,_,_,peeked,_⟩ := NativeClassSpan14.closing im.parser im.sets.norm.classes.sh.esc.cls
        im.esc live exclusive related width (edge.symm.trans terminal)
      have position : endPos-1 < s.entries.length := by
        change s.entries = RustParserStream.charIndices s.input at related
        rw [related]
        exact (List.getElem?_eq_some_iff.mp peeked).1
      omega

private theorem parser_stop {raw manifest} {im : Image raw manifest} {m addr receiver start owner cell}
    {c : Caller} {s : Cursor Policy} {last stop d}
    (ready : Ready c) (live : read cell receiver = some s) (exclusive : receiver.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64) (position : s.pos = start+1)
    (space : NativeClassReserve14.quick c.limit (s.input.toList.length+1) < 2^63)
    (ran : (NativeClassParser14.run im m addr receiver start owner cell c).output =
      .ok (some (.ok last stop d))) :
    stop ≤ s.entries.length := by
  rw [NativeClassParser14.run,live,MirPaid14.lift_some,MirClassHead14.negate_exact im.parser
    im.sets.norm.classes.sh.esc.cls cell receiver s start live exclusive related width position,
    MirPaid14.lift_some] at ran
  cases inv : ClassLoop.negated ClassLoop.control s.input start
  · have rd := (MirClassCursor14.read_inspected cell receiver).trans live
    simp only [inv,Bool.false_eq_true,ite_false,MirPaid14.lift_some,rd] at ran
    exact walk_stop ready rd exclusive related width space ran
  · let next := MirClassItem14.finalCell cell s 2 (start+2)
    let after := {s with pos := start+2}
    have rd : read next receiver = some after := MirClassItem14.read_final cell receiver s 2 (start+2) live
    simp only [inv,ite_true] at ran
    change (MirPaid14.bind (MirPaid14.lift (read next receiver)) _).output = _ at ran
    rw [rd,MirPaid14.lift_some] at ran
    exact walk_stop (s := after) ready rd exclusive related width space ran

theorem atom_stop {raw manifest} {im : NativeAtomClass14.Image raw manifest} {m addr receiver owner cell}
    {c : Caller} {s : Cursor Policy} {last stop d}
    (ready : Ready c) (live : read cell receiver = some s) (exclusive : receiver.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64)
    {e : Entry} (atOpen : peek s.input s.pos = some e) (bracket : e.character = '[')
    (space : NativeClassReserve14.quick c.limit (s.input.toList.length+1) < 2^63)
    (ran : (NativeAtomClass14.run im m addr receiver owner cell c).output = .ok (some (.ok last stop d))) :
    stop ≤ s.entries.length := by
  obtain ⟨route,after,_⟩ :=
    NativeAtomClass14.routed im receiver cell s live exclusive related width atOpen bracket
  rw [NativeAtomClass14.run,route,MirPaid14.lift_some,NativeClassPinned14.run] at ran
  exact parser_stop (s := {s with pos := s.pos+1}) ready after exclusive related width rfl space ran

/-- Read the actual cursor and result vector in the same byte heap after
a successful class call. The native bump count comes from the stop index
returned by the typed class scan. -/
theorem atom {raw manifest} {im : NativeAtomClass14.Image raw manifest} {limit : Nat}
    {m addr receiver owner cell} {c : Caller} {s : Cursor Policy} {last stop d}
    {native : NativeReceiverBytes14.State} {address parent a l t}
    (bytes : native.bytes = c.u.bytes)
    (fit : LayoutFits limit address l t s) (enclosed : limit ≤ c.limit) (lower : Lower limit c.u.owners)
    (nativeReady : NativeReceiverBytes14.Ready native address parent a l t s)
    (typedReceiver : NativeLoan14.projectRef parent = receiver)
    (ready : Ready c) (exactly : NativeCensusRegistry14.Exact c.u.owners c.kept)
    (slots : NativeClassTail14.vacant c)
    (live : read cell receiver = some s) (exclusive : receiver.loan.kind = .exclusive)
    {e : Entry} (atOpen : peek s.input s.pos = some e) (bracket : e.character = '[')
    (space : NativeClassReserve14.quick c.limit (s.input.toList.length+1) < 2^63)
    (ran : (NativeAtomClass14.run im m addr receiver owner cell c).output = .ok (some (.ok last stop d))) :
    ∃ out, advance address parent (stop-s.pos) {native with bytes := d.out.state.bytes} = some out ∧
      NativeReceiverBytes14.Ready out address parent {a with nextLoan := a.nextLoan+(stop-s.pos)} l t
        {s with pos := stop} ∧
      NativeCensus14.Valid out.bytes d.out.state.owners (d.result :: c.kept) d.limit ∧
      (∀ p, NativeNormalize14.read out.bytes d.out.state.owners p =
        NativeNormalize14.read d.out.state.bytes d.out.state.owners p) ∧
      read last (NativeLoan14.projectRef parent) = some {s with pos := stop} ∧
      NativeReceiverBytesLayout14.readOffset out.bytes l address = some (currentOffset s.input stop) := by
  have related := nativeReady.readable.stable.stream
  have width := nativeReady.readable.stable.width
  have framed := NativeCoexistClass14.atom (im := im) (m := m) (addr := addr) (owner := owner)
    lower enclosed live exclusive related width atOpen bracket
  have ranObs : (NativeClassRefusalCapture14.atom im m addr receiver owner cell c).receipt.output =
      .ok (some (.ok last stop d)) := by rw [NativeClassRefusalCapture14.atom_receipt]; exact ran
  have frame := framed.returned _ ranObs
  have current := NativeCoexist14.ready fit (show NativeCoexist14.Keeps limit native.bytes d.out.state.bytes
    from bytes.symm ▸ frame.bytes) nativeReady
  have census := (NativeClassCensus14.atom (im := im) (m := m) (a := addr) (owner := owner)
    ready exactly slots live exclusive related width atOpen bracket space).2 _ ran |>.2.2
  have ahead := NativeQuantRunClassSpan14.returned_progress im m addr receiver owner cell c s
    ready live exclusive related width atOpen bracket space ran
  have bounded := atom_stop ready live exclusive related width atOpen bracket space ran
  have position : s.pos + (stop-s.pos) = stop := by omega
  obtain ⟨out,executed,ready',valid,reads,_⟩ :=
    advance_exact fit frame.enclosed frame.owners current census (stop-s.pos) (position.symm ▸ bounded)
  have finished : NativeReceiverBytes14.Ready out address parent
      {a with nextLoan := a.nextLoan+(stop-s.pos)} l t {s with pos := stop} := by
    simpa only [position] using ready'
  have indexed := (NativeClassNext14.returned m addr receiver owner cell c s
    im ready live exclusive related width atOpen bracket space ran).1
  exact ⟨out,executed,finished,valid,reads,typedReceiver.symm ▸ indexed,
    (NativeReceiverBytesLayout14.offset_exact finished.readable).1⟩

/-- Error cleanup frees the private accumulator and retains the readable
byte receiver along with precisely the caller's vector census. -/
theorem diagnostic {raw manifest} {im : NativeAtomClass14.Image raw manifest} {limit : Nat}
    {m addr receiver owner cell} {c : Caller} {s : Cursor Policy} {fault cleaned}
    {native : NativeReceiverBytes14.State} {address parent a l t}
    (bytes : native.bytes = c.u.bytes)
    (fit : LayoutFits limit address l t s) (enclosed : limit ≤ c.limit) (lower : Lower limit c.u.owners)
    (nativeReady : NativeReceiverBytes14.Ready native address parent a l t s)
    (ready : Ready c) (exactly : NativeCensusRegistry14.Exact c.u.owners c.kept)
    (slots : NativeClassTail14.vacant c)
    (live : read cell receiver = some s) (exclusive : receiver.loan.kind = .exclusive)
    {e : Entry} (atOpen : peek s.input s.pos = some e) (bracket : e.character = '[')
    (space : NativeClassReserve14.quick c.limit (s.input.toList.length+1) < 2^63)
    (ran : (NativeAtomClass14.run im m addr receiver owner cell c).output = .ok (some (.error fault cleaned))) :
    NativeReceiverBytes14.Ready {native with bytes := cleaned.state.bytes} address parent a l t s ∧
      NativeCensus14.Valid cleaned.state.bytes cleaned.state.owners c.kept cleaned.limit ∧
      Lower limit cleaned.state.owners ∧ limit ≤ cleaned.limit := by
  have related := nativeReady.readable.stable.stream
  have width := nativeReady.readable.stable.width
  have framed := NativeCoexistClass14.atom (im := im) (m := m) (addr := addr) (owner := owner)
    lower enclosed live exclusive related width atOpen bracket
  have ranObs : (NativeClassRefusalCapture14.atom im m addr receiver owner cell c).receipt.output =
      .ok (some (.error fault cleaned)) := by rw [NativeClassRefusalCapture14.atom_receipt]; exact ran
  have frame := framed.returned _ ranObs
  have current := NativeCoexist14.ready fit (show NativeCoexist14.Keeps limit native.bytes cleaned.state.bytes
    from bytes.symm ▸ frame.bytes) nativeReady
  have census := (NativeClassCensus14.atom (im := im) (m := m) (a := addr) (owner := owner)
    ready exactly slots live exclusive related width atOpen bracket space).2 _ ran |>.2.2
  exact ⟨current,census,frame.owners,frame.enclosed⟩

/-- The first-refusal snapshot itself contains the receiver bytes and has
the certified allocation census. The byte index is the caller's index
because the class scan in this observer uses the typed cell. -/
theorem refused {raw manifest} {im : NativeAtomClass14.Image raw manifest} {limit : Nat}
    {m addr receiver owner cell} {c : Caller} {s : Cursor Policy} {halt}
    {native : NativeReceiverBytes14.State} {address parent a l t}
    (bytes : native.bytes = c.u.bytes)
    (fit : LayoutFits limit address l t s) (enclosed : limit ≤ c.limit) (lower : Lower limit c.u.owners)
    (nativeReady : NativeReceiverBytes14.Ready native address parent a l t s)
    (ready : Ready c) (exactly : NativeCensusRegistry14.Exact c.u.owners c.kept)
    (live : read cell receiver = some s) (exclusive : receiver.loan.kind = .exclusive)
    {e : Entry} (atOpen : peek s.input s.pos = some e) (bracket : e.character = '[')
    (space : NativeClassReserve14.quick c.limit (s.input.toList.length+1) < 2^63)
    (ran : (NativeAtomClass14.run im m addr receiver owner cell c).output = .error halt) :
    ∃ snap : NativeClassRefusalCapture14.Snapshot,
      (NativeClassRefusalCapture14.atom im m addr receiver owner cell c).live = some snap ∧
      NativeSnapshotMember14.Census snap ∧ Lower limit snap.state.owners ∧ limit ≤ snap.limit ∧
      NativeReceiverBytes14.Ready {native with bytes := snap.state.bytes} address parent a l t s ∧
      NativeReceiverBytesLayout14.readOffset snap.state.bytes l address = some (currentOffset s.input s.pos) := by
  have related := nativeReady.readable.stable.stream
  have width := nativeReady.readable.stable.width
  have frame := NativeCoexistClass14.atom (im := im) (m := m) (addr := addr) (owner := owner)
    lower enclosed live exclusive related width atOpen bracket
  obtain ⟨snap,_,_,_,observed,census,_⟩ := NativeSnapshot14.atom ready exactly live exclusive
    related width atOpen bracket space ran
  have kept := frame.refused snap observed
  have after := NativeCoexist14.ready fit (show NativeCoexist14.Keeps limit native.bytes snap.state.bytes
    from bytes.symm ▸ kept.bytes) nativeReady
  exact ⟨snap,observed,census,kept.owners,kept.enclosed,after,
    (NativeReceiverBytesLayout14.offset_exact after.readable).1⟩

end RegexRel.SourceMatch.Trust.NativeCoexistClassCursor14
