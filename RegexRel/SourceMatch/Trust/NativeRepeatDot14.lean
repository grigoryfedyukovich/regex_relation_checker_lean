module

public import RegexRel.SourceMatch.Trust.NativeParserWire14
public import RegexRel.SourceMatch.Trust.NativeCensusDot14

/-! From the pre-repetition stack to the actual continuation after a dot.
This interface meters the growth request. The separate placement meter
can supply the remaining funds after the constructor allocations. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeRepeatDot14

open NativeParserSite14 (Image receiver receiver_eq)
open NativeParserStore14 (Physical Arena dot dot_ready)
open NativeParserWire14 (Next Success resume)
open NativeParserFrame14 (atomFrame repeatFrame classRoom VacantAbove)
open NativeParserStack14 (atomIn)
open NativeParserTransfer14 (entry entry_eq)
open NativeAtomDot14 (frontier debit Paid)
open NativeClassScan14 (InputCell)
open NativeDomainOwners14 (Returned)
open NativeRepeatReturn14 (Expr)
open NativeDotDispatch14 (Output)
open MirBorrow14 (Ref read)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related updated)
open RustParserStream (Entry currentOffset peek)
open RegexSourceLanguage (Policy)

structure Payload where
  arena : Arena
  remaining : Nat

inductive Result where
  | denied (cell : InputCell) (cost : Nat) (live : NativeDotGrowth14.Prepared)
  | done (next : Next Payload)

def carry (a : Arena) (p : Policy) (ret : Returned) (amount : Nat) : Payload :=
  ⟨⟨ret.state,ret.result :: a.kept,frontier a.limit p.alphabet p.dotMatchesNewline⟩,amount⟩

variable (im : Image raw manifest) (b cap : Nat) (a : Arena)

def finish (t : Physical) (r : Ref) : Output → Option Result
  | .denied cell n p => some (.denied cell n p)
  | .done cell rest ret stack block => do
    guard (block = 71)
    let .initialized (.ok p lo hi) := stack (atomFrame b).base | none
    let after ← read cell r
    let next ← resume im b cap t false ⟨p,lo,hi⟩ cell (carry a after.config ret rest)
    return .done next

def run (s : Physical) (r : Ref) (cell : InputCell) (funds : Nat) : Option Result := do
  let t ← entry b cap s r
  let arg ← receiver b t
  let output ← NativeDotDispatch14.run im.atom arg cell (NativeParserStore14.dot a b cap t) funds
  finish im b cap a t arg output

def span (cursor : Cursor Policy) (ret : Returned) : Expr :=
  ⟨ret.result,currentOffset cursor.input cursor.pos,currentOffset cursor.input (cursor.pos+1)⟩

def Denied (s : Physical) (r : Ref) (cell : InputCell) (funds : Nat) (cursor : Cursor Policy) : Prop :=
  ∃ p before, NativeDotCaller14.Prefix a.u a.kept a.limit cursor.config.alphabet p before ∧
    run im b cap a s r cell funds = some (.denied (updated cell cursor) 32 p) ∧
    p.pay funds = ⟨p.growth,funds,0,some (.denied 32)⟩ ∧
    NativeCensus14.Valid p.growth.bytes p.memory (p.result :: p.leftLoan.place ::
      p.rightLoan.place :: a.kept) (NativeSuffix14.data (NativeDotCaller14.dest a.limit cursor.config.alphabet))

def Completed (s : Physical) (r : Ref) (cell : InputCell) (funds : Nat) (cursor : Cursor Policy) : Prop :=
  ∃ ret next, run im b cap a s r cell funds = some (.done next) ∧
    Paid (NativeParserStore14.dot a b cap (atomIn b s r)) cursor.config.alphabet cursor.config.dotMatchesNewline ret ∧
    next.state.2.arena.Valid ∧
    Success b cap s r (span cursor ret) (updated cell cursor) {cursor with pos := cursor.pos+1}
      (carry a cursor.config ret (funds - debit cursor.config.dotMatchesNewline)) (some next)

variable {b cap a} {s : Physical} {r : Ref} {cell : InputCell} {cursor : Cursor Policy}

theorem execute (funds : Nat) (room : classRoom b cap) (fresh : VacantAbove b cap s)
    (valid : a.Valid) (live : read cell r = some cursor) (exclusive : r.loan.kind = .exclusive)
    (related : Related cursor) (width : cursor.input.utf8ByteSize < 2^64)
    {e : Entry} (found : peek cursor.input cursor.pos = some e) (isDot : e.character = '.')
    (space : frontier a.limit cursor.config.alphabet cursor.config.dotMatchesNewline < 2^63) :
    Denied im b cap a s r cell funds cursor ∨ Completed im b cap a s r cell funds cursor := by
  obtain ⟨after,outcome⟩ := NativeCensusDot14.execution (im := im.atom) (funds := funds)
    (dot_ready s r room valid) valid.exact live exclusive related width found isDot space
  rcases outcome with ⟨p,before,pre,ran,stop,census⟩ | ⟨ret,stack,ran,paid,census,atZero⟩
  · refine Or.inl ⟨p,before,pre,?_,stop,census⟩
    simp [run,entry_eq room fresh,receiver_eq,ran,finish]
  · let payload := carry a cursor.config ret (funds-debit cursor.config.dotMatchesNewline)
    have resumed := NativeParserWire14.direct im room fresh after exclusive related (span cursor ret) payload
    obtain ⟨t,out,ready,ranNext,same,state,parent,expired,outside⟩ := resumed
    refine Or.inr ⟨ret,out,?_,paid,?_,t,out,ready,rfl,same,state,parent,expired,outside⟩
    · change stack (atomFrame b).base = _ at atZero
      simp only [run,entry_eq room fresh,receiver_eq,ran,Option.bind_some,Bind.bind,finish]
      unfold span at ranNext
      unfold payload at ranNext
      simp [atZero,after,ranNext]
    · rw [state]
      exact census

end RegexRel.SourceMatch.Trust.NativeRepeatDot14
