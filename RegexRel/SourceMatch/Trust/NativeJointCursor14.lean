module

public import RegexRel.SourceMatch.Trust.NativeJointHeap14
public import RegexRel.SourceMatch.Trust.NativeCoexistEntry14
public import RegexRel.SourceMatch.Trust.NativeJointStart14

/-! Carry the actual receiver loan and its current generation over the
expression vector. A sequence of byte-backed bumps leaves both collections
valid, including unused capacity and old expression owners. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointCursor14

open NativeReceiverInit14 (base targets limit)
open NativeReceiverInitRoot14 (parent slot)
open NativeJointStart14 (encoding advanced store Fits)
open NativeJointHeap14 (Shared)
open NativeVecPayStore14 (State Valid changed)
open NativeRepeatReturn14 (Expr)
open NativeCoexistCursor14 (advance)
open MirCursor14 (initial Cursor)
open RegexSourceLanguage (Policy)
open RustParserStream (Entry peek)

def receiver (s : State) (loans : NativeLoan14.Memory NativeReceiverBytesLayout14.Layout) :
    NativeReceiverBytes14.State := ⟨s.arena.u.bytes,loans⟩

structure Active (s : State) (xs : List Expr) (c : Cursor Policy)
    (loans : NativeLoan14.Memory NativeReceiverBytesLayout14.Layout) (gen : Nat) : Prop where
  shared : Shared (limit c.input) base encoding (targets c.input) c s xs
  ready : NativeReceiverBytes14.Ready (receiver s loans) base parent (slot encoding gen)
    encoding (targets c.input) c

def start (p : Policy) (input : String) := State.empty (store p input) 2

theorem initial_active {p : Policy} {input : String} (fit : Fits p input)
    {e : Entry} (first : peek input 0 = some e) :
    Active (start p input) [] {initial input p with pos := 1} (advanced p input).loans 5 := by
  have live := NativeReceiverBytes14.bump_ready (NativeJointStart14.live fit)
  rw [show MirCursorModel14.advance (initial input p) = {initial input p with pos := 1} by
    simp [MirCursorModel14.advance,initial,(RustParserStream.bump_success input 0 e first).1]] at live
  have enough : 8 ≤ (store p input).limit := by
    change 8 ≤ 128+16*(RustParserStream.charIndices input).length+input.utf8ByteSize
    omega
  refine ⟨⟨NativeCoexistCursor14.initial_fit 0 1 _ (by rfl),live.readable,
    NativeVecPayStore14.empty_valid (NativeJointStart14.store_valid p input) enough 2,
    ?_,NativeCoexistCursor14.root_lower _ input,.inl rfl,le_rfl⟩,live⟩
  simp [NativeVecPayStore14.Owners]

variable {s : State} {xs : List Expr} {c : Cursor Policy} {loans gen}

theorem reattach (h : Active s xs c loans gen) {out : State} {ys : List Expr}
    (after : Shared (limit c.input) base encoding (targets c.input) c out ys) :
    Active out ys c loans gen :=
  ⟨after,h.ready.live,h.ready.payload,h.ready.exclusive,after.receiver⟩

def replace (s : State) (m : NativeReceiverBytes14.State) :=
  changed s m.bytes s.arena.limit s.buffer

theorem advance_active (h : Active s xs c loans gen) (n : Nat)
    (inside : c.pos+n ≤ c.entries.length) :
    ∃ out, advance base parent n (receiver s loans) = some out ∧
      Active (replace s out) xs {c with pos := c.pos+n} out.loans (gen+n) ∧
      (∀ p, NativeNormalize14.read out.bytes s.arena.u.owners p =
        NativeNormalize14.read s.arena.u.bytes s.arena.u.owners p) := by
  have sh := h.shared
  have good := sh.storage
  obtain ⟨out,ran,ready,valid,read,frame⟩ := NativeCoexistCursor14.advance_exact sh.fits
    sh.inside sh.lower h.ready good.census n inside
  refine ⟨out,ran,⟨⟨sh.fits.set _,ready.readable,?_,sh.owns,sh.lower,sh.before,
    sh.inside⟩,ready⟩,read⟩
  refine ⟨valid,good.room,good.nonzero,good.aligned,good.size,good.endpoint,good.bounded,
    ?_,good.fitted,?_,good.apart⟩
  · change NativeVecPayBytes14.readItems out.bytes s.buffer.data s.buffer.length = some xs
    refine (NativeVecPayBytes14.readItems_congr _ s.arena.u.bytes _ _ ?_).trans good.decoded
    intro q lo hi
    have room := good.room
    have high := sh.before
    have above : limit c.input ≤ s.buffer.data := by rcases high with empty | ok <;> omega
    exact frame q (.inr (sh.fits.position.trans (above.trans lo)))
  · intro q lo hi
    change s.buffer.data+40*s.buffer.length ≤ q at lo
    change q < s.buffer.data+40*s.buffer.capacity at hi
    have above : limit c.input ≤ s.buffer.data := by rcases sh.before with empty | ok <;> omega
    exact (frame q (.inr (sh.fits.position.trans (by omega)))).trans (good.spare q lo hi)

end RegexRel.SourceMatch.Trust.NativeJointCursor14
