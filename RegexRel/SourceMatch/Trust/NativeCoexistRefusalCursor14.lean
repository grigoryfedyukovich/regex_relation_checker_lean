module

public import RegexRel.SourceMatch.Trust.NativeCoexistClassCursor14
public import RegexRel.SourceMatch.Trust.NativeCoexistPositionRead14

/-! After the opening bracket has advanced the physical receiver, the
refusal snapshot supplies both its shared heap and the reached typed
cursor. The physical bumps restore that cursor without changing the
snapshot's vector census or the admitted requests. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCoexistRefusalCursor14

open NativeCoexist14 (LayoutFits Lower)
open NativeCoexistPosition14 (Reached)
open NativeReceiverBytes14 (State Ready)
open NativeReceiverBytesLayout14 (Layout readWord readOffset)
open NativeClassReplay14 (Caller)
open NativeLoan14 (Pointer)
open MirBorrow14 (Ref read)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related)
open RegexSourceLanguage (Policy)
open RustParserStream (Entry peek currentOffset)

def restore (native : State) (address : Nat) (parent : Pointer) (layout : Layout)
    (receiver : Ref) (reached : Reached) : Option State := do
  let physical := {native with bytes := reached.snapshot.state.bytes}
  let first ← readWord physical.bytes (address+layout.position)
  let last ← read reached.cursor receiver
  guard (first ≤ last.pos)
  NativeCoexistCursor14.advance address parent (last.pos-first) physical

theorem refused {raw manifest} {im : NativeAtomClass14.Image raw manifest} {limit : Nat}
    {m addr receiver owner cell} {c : Caller} {s : Cursor Policy} {halt}
    {native : State} {address parent a l t}
    (bytes : native.bytes = c.u.bytes)
    (fit : LayoutFits limit address l t {s with pos := s.pos+1})
    (enclosed : limit ≤ c.limit) (lower : Lower limit c.u.owners)
    (nativeReady : Ready native address parent a l t {s with pos := s.pos+1})
    (typedReceiver : NativeLoan14.projectRef parent = receiver)
    (callerReady : NativeClassReplay14.Ready c) (exactly : NativeCensusRegistry14.Exact c.u.owners c.kept)
    (live : read cell receiver = some s) (exclusive : receiver.loan.kind = .exclusive)
    {e : Entry} (atOpen : peek s.input s.pos = some e) (bracket : e.character = '[')
    (space : NativeClassReserve14.quick c.limit (s.input.toList.length+1) < 2^63)
    (ran : (NativeAtomClass14.run im m addr receiver owner cell c).output = .error halt) :
    ∃ reached pos out,
      (NativeCoexistPosition14.atom im m addr receiver owner cell c).live = some reached ∧
      (NativeClassRefusalCapture14.atom im m addr receiver owner cell c).live = some reached.snapshot ∧
      read reached.cursor (NativeLoan14.projectRef parent) = some {s with pos} ∧
      s.pos+1 ≤ pos ∧ pos ≤ s.entries.length ∧
      restore native address parent l receiver reached = some out ∧
      Ready out address parent {a with nextLoan := a.nextLoan+(pos-(s.pos+1))} l t {s with pos} ∧
      NativeCensus14.Valid out.bytes reached.snapshot.state.owners reached.snapshot.places reached.snapshot.limit ∧
      (∀ p, NativeNormalize14.read out.bytes reached.snapshot.state.owners p =
        NativeNormalize14.read reached.snapshot.state.bytes reached.snapshot.state.owners p) ∧
      readOffset out.bytes l address = some (currentOffset s.input pos) := by
  have related : Related s := nativeReady.readable.stable.stream
  have width : s.input.utf8ByteSize < 2^64 := nativeReady.readable.stable.width
  obtain ⟨snap,_,_,_,captured,census,_⟩ := NativeSnapshot14.atom (im := im) (m := m) (a := addr)
    (owner := owner) callerReady exactly live exclusive related width atOpen bracket space ran
  obtain ⟨reached,located,same⟩ := NativeCoexistPosition14.locate_atom captured
  cases same
  have kept := (NativeCoexistClass14.atom (im := im) (m := m) (addr := addr) (owner := owner)
    lower enclosed live exclusive related width atOpen bracket).refused _ captured
  obtain ⟨pos,typed,progress,bound⟩ :=
    NativeCoexistPosition14.atom_read live exclusive related width atOpen bracket located
  have moved : s.pos+1 ≤ pos := Nat.le_of_lt progress
  have index : s.pos+1 + (pos-(s.pos+1)) = pos := by omega
  have ready := NativeCoexist14.ready fit (show NativeCoexist14.Keeps limit native.bytes reached.snapshot.state.bytes
    from bytes.symm ▸ kept.bytes) nativeReady
  obtain ⟨out,advanced,final,valid,reads,_⟩ := NativeCoexistCursor14.advance_exact fit kept.enclosed kept.owners
    ready census (pos-(s.pos+1)) (by simpa only [index] using bound)
  have issued : Ready out address parent {a with nextLoan := a.nextLoan+(pos-(s.pos+1))} l t {s with pos} := by
    simpa only [index] using final
  have actual : restore native address parent l receiver reached = some out := by
    unfold restore
    simp [ready.readable.position,typed,moved,guard,advanced]
  exact ⟨reached,pos,out,located,captured,typedReceiver.symm ▸ typed,moved,bound,actual,issued,valid,reads,
    (NativeReceiverBytesLayout14.offset_exact issued.readable).1⟩

end RegexRel.SourceMatch.Trust.NativeCoexistRefusalCursor14
