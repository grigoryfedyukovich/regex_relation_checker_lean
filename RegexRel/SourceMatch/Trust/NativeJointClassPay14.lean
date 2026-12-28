module

public import RegexRel.SourceMatch.Trust.NativeJointClassSync14

/-! The class journal tests simultaneous class storage, while the parts
receipt accounts for the admitted vector growth debit. Return both ledgers.
No parts request can precede a complete unquantified repetition result. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointClassPay14

open NativeJointClassSync14 (Joint Synced Loans sync)
open NativeJointCursor14 (Active)
open NativeVecPayStore14 (State)
open NativeVecPayCaller14 (Report liftPush)
open NativeVecPay14 (parts)
open NativeConcatFrame14 (EntryState Room Ready childBase)
open NativeConcatFramePinned14 (Image)
open NativeParserFrame14 (VacantAbove)
open NativeRepeatClass14 (span rawRun continueWith)
open NativeRepeatReturn14 (Expr)
open NativeParserStore14 (Arena)
open NativeVecPayRoute14 (quote)
open MatchRelB2MirEndpoint (Address)
open MirPaid14 (Meter Exec)
open MirCursor14 (Cursor)
open MirBorrow14 (read)
open RustParserStream (Entry peek)
open RegexSourceLanguage (Policy)

abbrev Payment := Report Empty Arena

inductive Result where
  | returned (loans : Loans) (receipt : Payment)
  | pending (state : Joint) (balance : Nat)
  | diagnostic (out : NativeConcatClass14.Result) (balance : Nat)

def deliver (im : Image raw manifest) (base cap funds : Nat) (e : EntryState)
    (j : Joint) : Option Result := do
  if j.next.block = 59 then
    let step ← NativeVecPay14.resume im cap base e.stack j.storage j.next funds
    return .returned j.loans (liftPush [] step)
  else return .pending j funds

def finish (im : Image raw manifest) (base cap funds : Nat) (e : EntryState)
    (s : State) (loans : Loans) : NativeRepeatClass14.Result → Option Result
  | .normal next => do
    let j ← sync e s loans next
    deliver im base cap funds e j
  | .diagnostic d => do
    let out ← NativeConcatClass14.finish base cap e (.diagnostic d)
    return .diagnostic out funds

def run (im : Image raw manifest) (m : Meter) (addr : Address) (owner base cap funds : Nat)
    (e : EntryState) (s : State) (loans : Loans) : Exec Result :=
  if e.block = 9 ∧ e.parts.owner = s.buffer.owner then
    continueWith (finish im base cap funds e s loans)
      (NativeRepeatClass14.run im.parser (childBase base) cap s.arena m addr owner
        e.stack e.receiver e.cell)
  else MirPaid14.lift none

variable (im : Image raw manifest) (m : Meter) (addr : Address) (owner : Nat)
  {base cap : Nat} {e : EntryState} {s : State} {xs : List Expr}
  {c : Cursor Policy} {loans : Loans} {gen : Nat}

structure EntryValid (base cap : Nat) (e : EntryState) (s : State) (xs : List Expr)
    (c : Cursor Policy) (loans : Loans) (gen : Nat) : Prop where
  room : Room base cap
  free : VacantAbove (childBase base) cap e.stack
  ready : Ready base e.stack (parts s xs)
  invoked : e.block = 9
  owner : e.parts.owner = s.buffer.owner
  active : Active s xs {c with pos := c.pos+1} loans gen
  live : read e.cell e.receiver = some c
  exclusive : e.receiver.loan.kind = .exclusive
  space : NativeClassReserve14.quick s.arena.limit (c.input.toList.length+1) < 2^63
  budget : s.arena.u.owners.nextId+1+5*(c.input.toList.length+1)+2 < 2^64

variable (valid : EntryValid base cap e s xs c loans gen)
    {tok : Entry} (first : peek c.input c.pos = some tok) (bracket : tok.character = '[')

include valid first bracket

theorem project (funds : Nat) :
    let b := childBase base
    let rawCall := rawRun im.parser b cap s.arena m addr owner e.stack e.receiver e.cell c
    let k := NativeRepeatClass14.finish im.parser b cap s.arena
      (NativeRepeatClass14.entered b e.stack e.receiver e.cell c)
    run im m addr owner base cap funds e s loans =
      continueWith (finish im base cap funds e s loans) (continueWith k rawCall) := by
  have cursor := valid.active.ready.readable.stable
  have trace := (NativeRepeatClass14.execution im.parser m addr owner valid.room valid.free
    valid.active.shared.storage.census valid.live valid.exclusive cursor.stream cursor.width
    first bracket valid.space).1
  rw [run,ite_eq_left (And.intro valid.invoked valid.owner),trace]

theorem refused {halt : Journal.Halt} {paid : List ParserClassTimeline.Cut}
    (failed : rawRun im.parser (childBase base) cap s.arena m addr owner
      e.stack e.receiver e.cell c = ⟨paid,.error halt⟩) (funds : Nat) :
    run im m addr owner base cap funds e s loans = ⟨paid,.error halt⟩ := by
  rw [project im m addr owner valid first bracket funds,failed]
  rfl

set_option maxHeartbeats 750000 in
theorem success {last stop d} {paid : List ParserClassTimeline.Cut}
    (ran : rawRun im.parser (childBase base) cap s.arena m addr owner e.stack e.receiver e.cell c =
      ⟨paid,.ok (some (.ok last stop d))⟩)
    (plain : NativeConcatApply14.bare {c with pos := stop}) (funds : Nat) :
    let x := span c stop d
    ∃ j : Joint, ∃ r : Payment,
      run im m addr owner base cap funds e s loans = ⟨paid,.ok (some (.returned j.loans r))⟩ ∧
      Synced (childBase base) cap e s xs c gen stop x j ∧
      r = liftPush [] (quote base e.stack j.next x j.storage xs funds) ∧
      r.conserves funds ∧ NativeJointPush14.Effect base cap e.stack j.next j.storage xs x
        {c with pos := stop} j.loans (gen+(stop-(c.pos+1))) [] funds r ∧
      (∀ p, j.storage.arena.u.read p = d.out.state.read p) ∧ j.storage.arena.u.owners = d.out.state.owners := by
  have output := congrArg Journal.Receipt.output ran
  obtain ⟨next,j,done,synced,good,reads⟩ := NativeJointClassSync14.returned_reads im.parser m addr owner
    valid.room valid.free valid.active valid.live valid.exclusive first bracket valid.space valid.budget output
  obtain ⟨block,slot⟩ := good.plain plain
  have ready : Ready base e.stack (parts j.storage xs) := by
    unfold parts
    rw [good.parts]
    exact valid.ready
  have exactPush := NativeVecPayRoute14.quote_exact (funds := funds) im valid.room ready block slot
    good.active.shared.storage good.fitted
  have balance := NativeVecPay14.resume_conserves im exactPush
  let x := span c stop d
  let step := quote base e.stack j.next x j.storage xs funds
  have resumed : deliver im base cap funds e j = some (.returned j.loans (liftPush [] step)) := by
    simp [deliver,block,exactPush,step,x]
  have result := NativeJointPush14.commit Empty j.next good.active good.fitted good.fresh
    good.resident valid.room ready valid.free [] funds
  refine ⟨j,liftPush [] step,?_,good,rfl,NativeVecPayCaller14.liftPush_conserves
    (by simp) balance,result,reads⟩
  rw [project im m addr owner valid first bracket funds,ran]
  simp [continueWith,Except.map,done,finish,synced,resumed]

end RegexRel.SourceMatch.Trust.NativeJointClassPay14
