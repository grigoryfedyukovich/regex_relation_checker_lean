module

public import RegexRel.SourceMatch.Trust.NativeCoexist14

/-! Replay a finite number of advancing native bumps, preserving the
other allocations. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCoexistCursor14

open NativeCoexist14 (Keeps Lower LayoutFits)
open NativeReceiverBytes14 (State Ready Result bump inspectedAllocation)
open NativeLoan14 (Pointer)
open MirCursor14 (Cursor)
open RegexSourceLanguage (Policy)
open RustParserStream (peek)

def advance (address : Nat) (parent : Pointer) : Nat → State → Option State
  | 0, m => some m
  | n+1, m => do
    let moved ← bump m address parent
    match moved.item with
    | none => none
    | some _ => advance address parent n moved.state

/-- Advance to a known scalar position using the byte-backed cursor's
shared peek, release, index load and increment on every step. -/
theorem advance_exact {limit frontier} {m : State} {address parent a l t s owners places}
    (fit : LayoutFits limit address l t s) (enclosed : limit ≤ frontier)
    (lower : Lower limit owners) (r : Ready m address parent a l t s)
    (valid : NativeCensus14.Valid m.bytes owners places frontier)
    (n : Nat) (inside : s.pos+n ≤ s.entries.length) :
    ∃ out, advance address parent n m = some out ∧
      Ready out address parent {a with nextLoan := a.nextLoan+n} l t {s with pos := s.pos+n} ∧
      NativeCensus14.Valid out.bytes owners places frontier ∧
      (∀ p, NativeNormalize14.read out.bytes owners p = NativeNormalize14.read m.bytes owners p) ∧
      (∀ q, q < address+l.position ∨ address+l.position+8 ≤ q → out.bytes q = m.bytes q) := by
  induction n generalizing m a s with
  | zero =>
    exact ⟨m,rfl,r,valid,fun _ => rfl,fun _ _ => rfl⟩
  | succ n ih =>
    have position : s.pos < s.entries.length := by omega
    let e := s.entries[s.pos]
    have found : s.entries[s.pos]? = some e := List.getElem?_eq_some_iff.mpr ⟨position,rfl⟩
    have got : peek s.input s.pos = some e :=
      (NativeReceiverBytes14.peek_entries r.readable).symm.trans found
    obtain ⟨one,ran,state,item,next,_,nextValid,reads,_⟩ := NativeCoexist14.bump fit enclosed lower r valid
    have itemRead : one.item = some e := by simpa [RustParserStream.bump,got] using item
    let nextCursor := {s with pos := s.pos+1}
    have nextReady : Ready one.state address parent (inspectedAllocation a) l t nextCursor := by
      simpa [nextCursor,MirCursorModel14.advance,RustParserStream.bump,got] using next
    have fits := fit.set (s.pos+1)
    obtain ⟨out,rest,done,post,otherReads,frame⟩ := ih fits nextReady nextValid (by
      change s.pos+1+n ≤ s.entries.length
      omega)
    refine ⟨out,?_,?_,post,fun p => (otherReads p).trans (reads p),?_⟩
    · simp [advance,ran,itemRead,rest]
    · simpa [nextCursor,inspectedAllocation,Nat.add_assoc,Nat.add_comm 1 n] using done
    · intro q outside
      rw [frame q outside,state]
      exact (NativeReceiverBytes14.bump_frame (m := m) (address := address) (a := a)
        (l := l) (s := s)).2.2 q outside

end RegexRel.SourceMatch.Trust.NativeCoexistCursor14
