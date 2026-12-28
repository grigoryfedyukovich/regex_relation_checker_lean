module

public import RegexRel.SourceMatch.Trust.NativeClassCensusPublish14
public import RegexRel.SourceMatch.Trust.NativeAtomClass14

/-! The pinned class dispatcher returns with an exact census. A class
expression carries one new Vec owner. A diagnostic reaches the same
return block after dropping the last accumulator. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassCensus14

open NativeClassReplay14 (Image Ready Caller execute plan)
open NativeClassEnd14 (ReturnedClass closeByte finish view)
open NativeClassCensusReplay14 (Complete)
open NativeClassReserve14 (room quick)
open NativeClassTail14 (vacant)
open NativeCensusRegistry14 (Exact)
open NativeClassScan14 (InputCell)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related updated)
open MirBorrow14 (Ref read)
open MirPaid14 (Meter)
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy)
open RustParserStream (Entry peek currentOffset)

def Returned (c : Caller) : ReturnedClass → Prop
  | .error _ d => NativeCensus14.Valid d.state.bytes d.state.owners c.kept d.limit
  | .ok _ _ d => NativeCensus14.Valid d.out.state.bytes d.out.state.owners (d.result :: c.kept) d.limit

theorem abort {c ops w v cleaned}
    (before : Complete c ops w v)
    (ran : NativeClassAbort14.run c.cap c.f w = some cleaned) :
    NativeCensus14.Valid cleaned.state.bytes cleaned.state.owners c.kept cleaned.limit := by
  obtain ⟨_, actual, effect⟩ := NativeClassAbort14.succeeds before.live.valid
  cases Option.some.inj (actual.symm.trans ran)
  obtain ⟨_, _, freed, _⟩ := effect.cleared
  exact ⟨effect.heap, effect.limit.symm ▸ effect.fence,
    NativeClassCensusUpdate14.drop_head before.heap.exact freed⟩

theorem walk {im : Image raw manifest} {m : Meter} {a : Address} {r : Ref} {start fuel owner : Nat}
    {cell : InputCell} {c : Caller} {s : Cursor Policy} {invert : Bool} {result : ReturnedClass}
    (ready : Ready c) (exactly : Exact c.u.owners c.kept) (slots : vacant c)
    (live : read cell r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64)
    (space : room im a r start fuel owner false cell c)
    (ran : (NativeClassParser14.walk im m a r start fuel owner cell c s invert).output =
      .ok (some result)) : Returned c result := by
  unfold NativeClassParser14.walk at ran
  obtain ⟨out, replayed, finished⟩ := NativeClassOutcome14.normal ran
  have bounded := NativeClassReserve14.fit im a r start fuel owner false cell c space
  obtain ⟨edge, _, _⟩ := NativeClassExit14.returned im a r start fuel owner false cell m c
    ready bounded replayed
  obtain ⟨v, before⟩ := NativeClassCensusReplay14.returned ready exactly bounded replayed
  unfold finish at finished
  cases stopped : out.exit with
  | none =>
    rw [stopped] at finished
    cases finished
  | some terminal =>
    rw [stopped] at finished
    cases terminal with
    | error diagnostic =>
      have done := Except.ok.inj finished
      obtain ⟨cleaned, unbound, same⟩ := Option.map_eq_some_iff.mp done
      cases same
      exact abort before unbound
    | ok pair =>
      obtain ⟨last, stop⟩ := pair
      obtain ⟨delivered, published, same⟩ := NativeClassOutcome14.normal finished
      cases same
      obtain ⟨span, endFits, _, _⟩ := NativeClassSpan14.closing
        im.parser im.sets.norm.classes.sh.esc.cls im.esc live exclusive related width (edge.symm.trans stopped)
      have locals := NativeClassTail14.locals_ready im a r start fuel owner false cell m c ready bounded slots replayed
      have enough := NativeClassReserve14.publication im a r start fuel owner false cell m c ready space
        replayed before.live.valid.read s.config.alphabet (!invert)
      have post := (NativeClassCompare14.returned m start before.live locals (span.trans_lt endFits)
        enough published).1
      exact ⟨post.heap, post.fence, NativeClassCensusPublish14.run before enough published⟩

theorem parser {im : Image raw manifest} {m : Meter} {a : Address} {r : Ref} {start owner : Nat}
    {cell : InputCell} {c : Caller} {s : Cursor Policy} {result : ReturnedClass}
    (ready : Ready c) (exactly : Exact c.u.owners c.kept) (slots : vacant c)
    (live : read cell r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64) (position : s.pos = start+1)
    (space : quick c.limit (s.input.toList.length+1) < 2^63)
    (ran : (NativeClassParser14.run im m a r start owner cell c).output = .ok (some result)) :
    Returned c result := by
  rw [NativeClassParser14.run,live,MirPaid14.lift_some,
    MirClassHead14.negate_exact im.parser im.sets.norm.classes.sh.esc.cls cell r s start
      live exclusive related width position,MirPaid14.lift_some] at ran
  cases inv : ClassLoop.negated ClassLoop.control s.input start
  · have rd := (MirClassCursor14.read_inspected cell r).trans live
    simp only [inv,Bool.false_eq_true,ite_false,MirPaid14.lift_some,rd] at ran
    have fits := NativeClassReserve14.sufficient im a r start _ owner false (MirClassCursor14.inspected cell) c space
    exact walk ready exactly slots rd exclusive related width fits ran
  · let next := MirClassItem14.finalCell cell s 2 (start+2)
    let after := {s with pos := start+2}
    have rd : read next r = some after := MirClassItem14.read_final cell r s 2 (start+2) live
    simp only [inv,ite_true] at ran
    change (MirPaid14.bind (MirPaid14.lift (read next r)) _).output = _ at ran
    rw [rd,MirPaid14.lift_some] at ran
    have fits := NativeClassReserve14.sufficient im a r start _ owner false next c space
    exact walk ready exactly slots rd exclusive related width fits ran

theorem atom {im : NativeAtomClass14.Image raw manifest} {m : Meter} {a : Address}
    {r : Ref} {owner : Nat} {cell : InputCell} {c : Caller} {s : Cursor Policy}
    (ready : Ready c) (exactly : Exact c.u.owners c.kept) (slots : vacant c)
    (live : read cell r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64)
    {e : Entry} (atOpen : peek s.input s.pos = some e) (bracket : e.character = '[')
    (space : quick c.limit (s.input.toList.length+1) < 2^63) :
    MirPaid14.bind (NativeAtomClass14.run im m a r owner cell c) view =
      NativeClassParser14.reference im.cls.parser m a r s.pos owner (updated cell s) s.config.alphabet ∧
    ∀ result, (NativeAtomClass14.run im m a r owner cell c).output = .ok (some result) →
      NativeClassOutcome14.Reached im.cls.parser m a r s.pos owner c s.input s.config.alphabet result ∧
      NativeClassSurvivors14.Restored c result ∧ Returned c result := by
  have dispatch := NativeAtomClass14.execute im m a r owner cell c s ready slots live exclusive
    related width atOpen bracket space
  obtain ⟨route, after, _⟩ := NativeAtomClass14.routed im r cell s live exclusive related width atOpen bracket
  refine ⟨dispatch.1, fun result ran => ?_⟩
  obtain ⟨reached, restored⟩ := dispatch.2 result ran
  rw [NativeAtomClass14.run, route, MirPaid14.lift_some, NativeClassPinned14.run] at ran
  exact ⟨reached, restored, parser ready exactly slots after exclusive related width rfl space ran⟩

end RegexRel.SourceMatch.Trust.NativeClassCensus14
