module

public import RegexRel.SourceMatch.Trust.NativeJointRefusal14
public import RegexRel.SourceMatch.Trust.NativeJointCursor14
public import RegexRel.SourceMatch.Trust.NativeCoexistRefusalCursor14

/-! Project a denial at the guarded class root to the captured scan
position. Restoring the physical receiver edits neither the captured
vector payloads nor the two-stage payment prefix. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointHalt14

open NativeJointCursor14 (Active)
open NativeJointStart14 (store advanced encoding)
open NativeReceiverInit14 (base limit)
open NativeReceiverInitRoot14 (parent)
open NativeCoexistPosition14 (Reached)
open NativeCoexistRefusalCursor14 (restore)
open NativeRootEntry14 (expected concatBase)
open NativeJointRefusal14 (observe)
open NativeRepeatClass14 (caller)
open NativeConcatFrame14 (childBase)
open NativeRootRoute14 (Program)
open MirPaid14 (Meter newCut)
open MirPaidEntry14 (seedCut)
open MatchRelB2MirEndpoint (Address)
open MirCursor14 (initial)
open MirBorrow14 (read)
open RegexSourceLanguage (Policy)
open RustParserStream (Entry peek currentOffset)

def restored (r : Reached) (out : NativeReceiverBytes14.State) : NativeVecPayStore14.State :=
  .empty ⟨⟨out.bytes,r.snapshot.state.owners⟩,r.snapshot.places,r.snapshot.limit⟩ 2

def locate (im : Program raw manifest) (m : Meter) (addr : Address) (frame cap : Nat)
    (p : Policy) (input : String) : Option (Reached × NativeReceiverBytes14.State) := do
  let root := (expected frame p input).concat
  let a := store p input
  let c := caller (childBase (concatBase frame)) cap a root.stack root.receiver (initial input p)
  let r ← (NativeCoexistPosition14.atom im.guardImage.root.concat.parser.atom.parser m addr
    root.receiver a.u.owners.nextId root.cell c).live
  let out ← restore (advanced p input) base parent encoding root.receiver r
  return (r,out)

set_option maxHeartbeats 800000 in
theorem stopped {im : Program raw manifest} {m : Meter} {addr : Address} {frame cap funds : Nat}
    {p : Policy} {input : String} {e : Entry}
    (admitRoot : NativeJointRoute14.Admission m frame cap p input)
    (first : peek input 0 = some e) (bracket : e.character = '[')
    {halt : Journal.Halt} {paid : List ParserClassTimeline.Cut}
    (ran : NativeJointRoute14.run im m addr frame cap funds p input = .ok ⟨paid,.error halt⟩) :
    let seen := observe im m addr frame cap p input
    let root := (expected frame p input).concat
    ∃ r out pos, locate im m addr frame cap p input = some (r,out) ∧
      seen.live = some r.snapshot ∧ seen.receipt.output = .error halt ∧
      paid = [newCut input,seedCut] ++ seen.receipt.admitted ∧
      read r.cursor root.receiver = some {initial input p with pos} ∧
      1 < pos ∧ pos ≤ (initial input p).entries.length ∧
      Active (restored r out) [] {initial input p with pos} out.loans (5+(pos-1)) ∧
      (∀ place, NativeNormalize14.read out.bytes r.snapshot.state.owners place =
        NativeNormalize14.read r.snapshot.state.bytes r.snapshot.state.owners place) ∧
      NativeReceiverBytesLayout14.readOffset out.bytes encoding base = some (currentOffset input pos) := by
  let root := (expected frame p input).concat
  let site := im.guardImage.root.concat.parser.atom.parser
  let b := childBase (concatBase frame)
  let s := initial input p
  let a := store p input
  let c := caller b cap a root.stack root.receiver s
  let owner := a.u.owners.nextId
  obtain ⟨_,_,_,_,_,_,failed,paidPrefix,_⟩ := NativeJointRefusal14.refused admitRoot first bracket ran
  have child : (NativeAtomClass14.run site m addr root.receiver owner root.cell c).output = .error halt := by
    rw [← NativeClassRefusalCapture14.atom_receipt]
    exact failed
  have entered := NativeJointCursor14.initial_active admitRoot.fits first
  have valid := entered.shared.storage.census
  have entry := NativeRootArena14.first admitRoot.room p first (.inr bracket)
  obtain ⟨_,live,exclusive,related⟩ := NativeRootEntry14.receiver_live frame p input
  obtain ⟨ready,_⟩ := NativeParserStore14.class_ready (a := a) root.stack root.receiver
    (NativeRepeatClass14.lo s) entry.room valid
  have space := NativeJointStart14.class_space admitRoot.fits
  obtain ⟨r,pos,out,located,captured,typed,_,inside,restoredBytes,issued,census,reads,offset⟩ :=
    NativeCoexistRefusalCursor14.refused (native := advanced p input) (c := c)
      (address := base) (parent := parent) (s := s)
      rfl entered.shared.fits entered.shared.inside entered.shared.lower entered.ready rfl
      ready valid.exact live exclusive first bracket space child
  have width : s.input.utf8ByteSize < 2^64 := entered.ready.readable.stable.width
  have kept := (NativeCoexistClass14.atom (im := site) (m := m) (addr := addr) (owner := owner)
    (c := c) entered.shared.lower entered.shared.inside live exclusive related width first bracket).refused _ captured
  obtain ⟨pos',read',progress,_⟩ := NativeCoexistPosition14.atom_read live exclusive related width
    first bracket located
  have same : pos' = pos := congrArg MirCursor14.Cursor.pos (Option.some.inj (read'.symm.trans typed))
  subst pos'
  have lo : 8 ≤ limit input := by change 8 ≤ 128 + 16*(RustParserStream.charIndices input).length + input.utf8ByteSize; omega
  have storeReady : NativeVecPayStore14.Valid (restored r out) [] :=
    NativeVecPayStore14.empty_valid (arena := ⟨⟨out.bytes,r.snapshot.state.owners⟩,
      r.snapshot.places,r.snapshot.limit⟩) census (lo.trans kept.enclosed) 2
  have act : Active (restored r out) [] {s with pos := pos} out.loans (5+(pos-1)) := by
    refine ⟨⟨entered.shared.fits.set _,issued.readable,storeReady,?_,kept.owners,
      .inl rfl,kept.enclosed⟩,issued⟩
    simp [NativeVecPayStore14.Owners]
  refine ⟨r,out,pos,?_,captured,failed,paidPrefix,typed,progress,inside,act,reads,offset⟩
  change (do
    let q ← (NativeCoexistPosition14.atom site m addr root.receiver owner root.cell c).live
    let z ← restore (advanced p input) base parent encoding root.receiver q
    pure (q,z)) = _
  erw [located]
  simp only [Bind.bind,Option.bind]
  erw [restoredBytes]
  rfl

end RegexRel.SourceMatch.Trust.NativeJointHalt14
