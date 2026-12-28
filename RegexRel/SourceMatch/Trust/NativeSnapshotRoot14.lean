module

public import RegexRel.SourceMatch.Trust.NativeSnapshot14
public import RegexRel.SourceMatch.Trust.NativeRootRoute14

/-! At the supported first-class route the root supplies the receiver,
stack and empty Vec census. A child refusal keeps the original root
entry cuts and the executable snapshot of the class's first refusal. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeSnapshotRoot14

open NativeRootEntry14 (expected concatBase Room)
open NativeRootArena14 (initial)
open NativeConcatFrame14 (childBase)
open NativeSnapshotMember14 (Census)
open NativeClassRefusalCapture14 (Snapshot Observed)
open NativeClassEnd14 (ReturnedClass)
open NativeRepeatClass14 (caller continueWith)
open MirPaid14 (Meter newCut)
open MirPaidEntry14 (seedCut)
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy)
open RustParserStream (Entry peek)

def firstClass (im : NativeRootRoute14.Program raw manifest) (m : Meter) (addr : Address)
    (base cap : Nat) (p : Policy) (input : String) : Observed ReturnedClass :=
  let root := (expected base p input).concat
  let site := im.guardImage.root.concat.parser
  let frame := childBase (concatBase base)
  let cursor := MirCursor14.initial input p
  NativeClassRefusalCapture14.atom site.atom.parser m addr root.receiver initial.u.owners.nextId root.cell
    (caller frame cap initial root.stack root.receiver cursor)

/-- The admitted first bracket call gets its native frame from the
actual root entry. The root's accepted prefix is its two entry cuts
followed by the captured class prefix. -/
theorem refused {im : NativeRootRoute14.Program raw manifest} {m : Meter} {addr : Address}
    {base cap funds : Nat} {p : Policy} {input : String}
    (depth : Nesting.deepest input ≤ 128) (room : Room base cap)
    (cursorFits : input.toList.length ≤ m.limits .cursorCollect)
    (seedFits : 1 ≤ m.limits .alternateSeed) (length : input.toList.length ≤ 16378)
    {e : Entry} (first : peek input 0 = some e) (bracket : e.character = '[')
    {halt : Journal.Halt} {paid : List ParserClassTimeline.Cut}
    (ran : NativeRootRoute14.run im m addr base cap funds p input = .ok ⟨paid,.error halt⟩) :
    ∃ snap head after invert,
      (firstClass im m addr base cap p input).live = some snap ∧ Census snap ∧
      (firstClass im m addr base cap p input).receipt.output = .error halt ∧
      paid = [newCut input, seedCut] ++ (firstClass im m addr base cap p input).receipt.admitted ∧
      NativeClassRefusal14.Stopped (im := im.guardImage.root.concat.parser.atom.parser.cls.parser)
        m addr (expected base p input).concat.receiver 0 (input.toList.length+1) initial.u.owners.nextId head
        (caller (childBase (concatBase base)) cap initial (expected base p input).concat.stack
          (expected base p input).concat.receiver (MirCursor14.initial input p)) after invert
        (firstClass im m addr base cap p input).receipt.admitted halt := by
  let root := (expected base p input).concat
  let site := im.guardImage.root.concat.parser
  let b := childBase (concatBase base)
  let cursor := MirCursor14.initial input p
  let c := caller b cap initial root.stack root.receiver cursor
  let owner := initial.u.owners.nextId
  have initialValid := NativeRootArena14.valid
  have entry := NativeRootArena14.first room p first (.inr bracket)
  obtain ⟨_,live,exclusive,related⟩ := NativeRootEntry14.receiver_live base p input
  have width : cursor.input.utf8ByteSize < 2^64 := by
    have side := NativeRootArena14.bytes input
    change input.utf8ByteSize < 2^64
    omega
  have space := (NativeRootArena14.class_bound input.toList.length).mpr length
  obtain ⟨value,_,_⟩ := NativeRepeatClass14.execution site m addr owner entry.room entry.fresh
    initialValid live exclusive related width first bracket space
  rw [NativeRootRoute14.class_call im m addr base cap funds p input depth room cursorFits seedFits first bracket,
    NativeConcatClass14.run, ite_eq_left entry.called, value] at ran
  let classRun := NativeAtomClass14.run site.atom.parser m addr root.receiver owner root.cell c
  have observed : (firstClass im m addr base cap p input).receipt = classRun :=
    NativeClassRefusalCapture14.atom_receipt site.atom.parser m addr root.receiver owner root.cell c
  have rootTrace := Except.ok.inj ran
  have failed : classRun.output = .error halt := by
    have result := congrArg Journal.Receipt.output rootTrace
    change ((continueWith NativeRootRoute14.tag
        (continueWith _ (continueWith _ classRun))).prepend [newCut input,seedCut]).output = .error halt at result
    cases o : classRun.output with
    | error cause => simpa [continueWith, Journal.Receipt.prepend, Except.map, o] using result
    | ok a => simp [continueWith, Journal.Receipt.prepend, Except.map, o] at result
  have paidPrefix : paid = [newCut input, seedCut] ++ classRun.admitted :=
    (congrArg Journal.Receipt.admitted rootTrace).symm
  obtain ⟨ready, _⟩ := NativeParserStore14.class_ready (a := initial) root.stack root.receiver
    (NativeRepeatClass14.lo cursor) entry.room initialValid
  obtain ⟨snap,head,after,invert,captured,census,stopped⟩ :=
    NativeSnapshot14.atom (im := site.atom.parser) (m := m) (a := addr) (owner := owner) (c := c) (s := cursor) (cell := root.cell) (r := root.receiver)
      ready initialValid.exact live exclusive related width first bracket space failed
  exact ⟨snap,head,after,invert,captured,census,by rw [observed,failed],
    by rw [observed,paidPrefix],by rw [observed]; exact stopped⟩

end RegexRel.SourceMatch.Trust.NativeSnapshotRoot14
