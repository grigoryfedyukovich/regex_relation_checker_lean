module

public import RegexRel.SourceMatch.Trust.NativeCoexistClassWords14
public import RegexRel.SourceMatch.Trust.NativeJointCursor14

/-! Transport a successful class through the parts buffer and finish
the byte-backed receiver advance to the returned stop. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCoexistClassCarry14

open NativeClassReplay14 (Caller Ready)
open NativeVecPayStore14 (State Carries withArena)
open NativeCoexistClassFacts14 (expression)
open NativeJointCursor14 (Active advance_active reattach replace receiver)
open NativeRepeatReturn14 (Expr)
open MirCursor14 (Cursor)
open MirBorrow14 (read)
open MirCursorModel14 (Related)
open RegexSourceLanguage (Policy)
open RustParserStream (peek Entry)

/-- The class hands off a fresh, encodable expression and an active
byte-backed receiver at the actual returned scalar index. -/
theorem active_from {raw manifest} {im : NativeAtomClass14.Image raw manifest} {m addr r owner cell s last stop d}
    {c : Caller} {storage : State} {xs : List Expr} {loans gen}
    (same : (⟨c.u,c.kept,c.limit⟩ : NativeParserStore14.Arena) = storage.arena)
    (carries : Carries storage.arena (NativeRepeatClass14.hold storage.arena d))
    (active : Active storage xs {s with pos := s.pos+1} loans gen)
    (ready : Ready c) (exactly : NativeCensusRegistry14.Exact c.u.owners c.kept)
    (slots : NativeClassTail14.vacant c) (live : read cell r = some s)
    (exclusive : r.loan.kind = .exclusive)
    {e : Entry} (atOpen : peek s.input s.pos = some e) (bracket : e.character = '[')
    (space : NativeClassReserve14.quick c.limit (s.input.toList.length+1) < 2^63)
    (budget : c.u.owners.nextId+1+5*(s.input.toList.length+1)+2 < 2^64)
    (ran : (NativeAtomClass14.run im m addr r owner cell c).output = .ok (some (.ok last stop d))) :
    let arena := NativeRepeatClass14.hold storage.arena d
    let held := withArena storage arena
    let bumps := stop-(s.pos+1)
    ∃ rest,
      Carries storage.arena arena ∧
      NativeVecPayBytes14.Fits (expression s stop d) ∧
      (expression s stop d).place ∉ xs.map (·.place) ∧
      (expression s stop d).place ∈ arena.kept ∧
      read last r = some {s with pos := stop} ∧
      NativeCoexistCursor14.advance NativeReceiverInit14.base NativeReceiverInitRoot14.parent
        bumps (receiver held loans) = some rest ∧
      Active (replace held rest) xs {s with pos := stop} rest.loans (gen+bumps) := by
  have related : Related s := active.ready.readable.stable.stream
  have width : s.input.utf8ByteSize < 2^64 := active.ready.readable.stable.width
  obtain ⟨facts,readStop⟩ := NativeCoexistClassFacts14.from_atom ready exactly slots live exclusive
    related width atOpen bracket space ran
  have fits := (NativeCoexistClassWords14.fits ready exactly slots live exclusive
    related width atOpen bracket space budget ran).1
  let after := NativeRepeatClass14.hold storage.arena d
  let held := withArena storage after
  have linked := NativeJointCursor14.reattach active (NativeJointHeap14.extend active.shared carries)
  let bumps := stop-(s.pos+1)
  have atStop : s.pos+1+bumps = stop := by
    have afterOpen := facts.progress
    dsimp [bumps]
    omega
  obtain ⟨out,step,final,_⟩ := advance_active linked bumps (by
    change s.pos+1+bumps ≤ s.entries.length
    rw [atStop]
    exact facts.bounded)
  have fresh := NativeCoexistClassFacts14.fresh_expression facts
    (congrArg NativeParserStore14.Arena.kept same).symm active.shared.owns
  refine ⟨out,carries,fits,fresh,by simp [after,expression,NativeRepeatClass14.hold],readStop,step,?_⟩
  simpa only [atStop] using final

end RegexRel.SourceMatch.Trust.NativeCoexistClassCarry14
