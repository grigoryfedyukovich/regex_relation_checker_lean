module

public import RegexRel.SourceMatch.Trust.NativeJointRoute14

/-! Recover the stopped class allocation census on the *same* arena as
the receiver, including the two accepted root cuts. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointRefusal14

open NativeRootEntry14 (expected concatBase)
open NativeJointStart14 (store)
open NativeConcatFrame14 (childBase)
open NativeClassRefusalCapture14 (Observed)
open NativeRepeatClass14 (caller continueWith)
open MirPaid14 (Meter newCut)
open MirPaidEntry14 (seedCut)
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy)
open RustParserStream (Entry peek)

def observe (im : NativeRootRoute14.Program raw manifest) (m : Meter) (addr : Address)
    (frame cap : Nat) (p : Policy) (input : String) : Observed NativeClassEnd14.ReturnedClass :=
  let root := (expected frame p input).concat
  let a := store p input
  NativeClassRefusalCapture14.atom im.guardImage.root.concat.parser.atom.parser
    m addr root.receiver a.u.owners.nextId root.cell
    (caller (childBase (concatBase frame)) cap a root.stack root.receiver (MirCursor14.initial input p))

theorem refused {im : NativeRootRoute14.Program raw manifest} {m : Meter} {addr : Address}
    {frame cap funds : Nat} {p : Policy} {input : String}
    (h : NativeJointRoute14.Admission m frame cap p input)
    {e : Entry} (first : peek input 0 = some e) (bracket : e.character = '[')
    {halt : Journal.Halt} {paid : List ParserClassTimeline.Cut}
    (ran : NativeJointRoute14.run im m addr frame cap funds p input = .ok ⟨paid,.error halt⟩) :
    let seen := observe im m addr frame cap p input
    let root := (expected frame p input).concat
    let a := store p input
    ∃ snap head after invert, seen.live = some snap ∧ NativeSnapshotMember14.Census snap ∧
      seen.receipt.output = .error halt ∧ paid = [newCut input, seedCut] ++ seen.receipt.admitted ∧
      NativeClassRefusal14.Stopped (im := im.guardImage.root.concat.parser.atom.parser.cls.parser)
        m addr root.receiver 0 (input.toList.length+1) a.u.owners.nextId head
        (caller (childBase (concatBase frame)) cap a root.stack root.receiver (MirCursor14.initial input p))
        after invert seen.receipt.admitted halt := by
  let root := (expected frame p input).concat
  let site := im.guardImage.root.concat.parser
  let b := childBase (concatBase frame)
  let cursor := MirCursor14.initial input p
  let pool := store p input
  let c := caller b cap pool root.stack root.receiver cursor
  let owner := pool.u.owners.nextId
  have valid := NativeJointStart14.store_valid p input
  have entry := NativeRootArena14.first h.room p first (.inr bracket)
  obtain ⟨_,live,exclusive,related⟩ := NativeRootEntry14.receiver_live frame p input
  have width : cursor.input.utf8ByteSize < 2^64 := by
    have side := NativeRootArena14.bytes input
    have bound := h.fits.length
    change input.utf8ByteSize < 2^64
    omega
  have space := NativeJointStart14.class_space h.fits
  obtain ⟨value,_,_⟩ := NativeRepeatClass14.execution site m addr owner entry.room entry.fresh
    valid live exclusive related width first bracket space
  rw [NativeJointRoute14.on_class im addr funds h first bracket,
    NativeConcatClass14.run,ite_eq_left entry.called,value] at ran
  let child := NativeAtomClass14.run site.atom.parser m addr root.receiver owner root.cell c
  have observed : (observe im m addr frame cap p input).receipt = child :=
    NativeClassRefusalCapture14.atom_receipt site.atom.parser m addr root.receiver owner root.cell c
  have trace := Except.ok.inj ran
  have failed : child.output = .error halt := by
    have result := congrArg Journal.Receipt.output trace
    change ((continueWith NativeRootRoute14.tag
        (continueWith _ (continueWith _ child))).prepend [newCut input,seedCut]).output = .error halt at result
    cases o : child.output with
    | error cause => simpa [continueWith,Journal.Receipt.prepend,Except.map,o] using result
    | ok val => simp [continueWith,Journal.Receipt.prepend,Except.map,o] at result
  have prefixEq : paid = [newCut input,seedCut] ++ child.admitted :=
    (congrArg Journal.Receipt.admitted trace).symm
  obtain ⟨ready,_⟩ := NativeParserStore14.class_ready (a := pool) root.stack root.receiver
    (NativeRepeatClass14.lo cursor) entry.room valid
  obtain ⟨snap,head,after,invert,captured,census,stopped⟩ :=
    NativeSnapshot14.atom (im := site.atom.parser) (m := m) (a := addr) (owner := owner)
      (c := c) (s := cursor) (cell := root.cell) (r := root.receiver)
      ready valid.exact live exclusive related width first bracket space failed
  dsimp only
  exact ⟨snap,head,after,invert,captured,census,by rw [observed,failed],
    by rw [observed,prefixEq],by rw [observed]; exact stopped⟩

end RegexRel.SourceMatch.Trust.NativeJointRefusal14
