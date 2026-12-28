module

public import RegexRel.SourceMatch.Trust.NativeConcatApply14
public import RegexRel.SourceMatch.Trust.NativeRepeatCensus14

/-! Interpret the first class result returned to concatenation. A
diagnostic is projected to stack and arena only. The child exposes no
usable receiver at that cut. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeConcatClass14

open NativeConcatFrame14 (EntryState Room Ready Parts Physical childBase after resume finishEmpty)
open NativeConcatApply14 (Effect applyChild apply_exact)
open NativeParserFrame14 (VacantAbove)
open NativeParserStore14 (Arena)
open NativeParserSite14 (Image)
open NativeRepeatClass14 (continueWith)
open NativeRepeatClassExit14 (Observation observe expression)
open NativeRepeatReturn14 (Expr)
open MirBorrow14 (read)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related)
open RustParserStream (Entry peek)
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy)
open MirPaid14 (Meter Exec)
open ParserSites (Fault)

inductive Result where
  | ok (step : NativeConcatApply14.Step Arena)
  | diagnostic (stack : Physical) (arena : Arena) (block : Nat)

def arena : Result → Arena
  | .ok (.appended out) => out.payload
  | .ok (.pending next) => next.state.2
  | .diagnostic _ a _ => a

def finish (base cap : Nat) (e : EntryState) : NativeRepeatClass14.Result → Option Result
  | .normal next => (applyChild base cap e.stack e.parts next).map .ok
  | .diagnostic next => do
    let back ← resume cap base e.stack e.parts ⟨next.block,(e.cell,next.state),next.stack⟩
    let out ← finishEmpty cap base back
    return .diagnostic out.stack out.payload out.block

def run (im : Image raw manifest) (base cap : Nat) (a : Arena) (e : EntryState)
    (m : Meter) (addr : Address) (owner : Nat) : Exec Result :=
  if e.block = 9 then
    continueWith (finish base cap e)
      (NativeRepeatClass14.run im (childBase base) cap a m addr owner e.stack e.receiver e.cell)
  else MirPaid14.lift none

def inspect (base : Nat) (e : EntryState) : Result → Option Observation
  | .diagnostic t _ _ => do
    let .initialized (.result (.error fault)) := t base | none
    return .error fault
  | .ok (.pending next) => observe (childBase base) e.receiver (.normal next)
  | .ok (.appended out) => do
    let some last := out.parts.items.getLast? | none
    let cursor ← read out.cell e.receiver
    let rows ← out.payload.u.read last.place
    return .ok (cursor.pos,rows)

structure First (base cap : Nat) (e : EntryState) : Prop where
  room : Room base cap
  fresh : VacantAbove (childBase base) cap e.stack
  ready : Ready base e.stack e.parts
  called : e.block = 9
  empty : e.parts.items = []
  dropFlag : e.stack (base+35) = .initialized (.flag true)

variable {base cap : Nat} {e : EntryState}

theorem error (h : First base cap e) (next : NativeRepeatReturn14.Checkpoint MirBorrow14.Ref Fault Arena)
    (fault : Fault) (done : next.block = 59)
    (slot : next.stack (childBase base) = .initialized (.result (.error fault))) :
    ∃ t, finish base cap e (.diagnostic next) = some (.diagnostic t next.state 34) ∧
      t base = .initialized (.result (.error fault)) ∧ t (base+4) = .moved ∧
      t (base+35) = .initialized (.flag false) := by
  let ret : NativeConcatFrame14.Next Arena := ⟨next.block,(e.cell,next.state),next.stack⟩
  let back := after base e.stack e.parts ret (.error fault)
  have climbed := NativeConcatFrame14.resume_exact (ret := ret) h.room h.ready done slot
  have parts : back.parts = ⟨e.parts.owner,[]⟩ := by
    change e.parts = _
    exact congrArg (Parts.mk e.parts.owner) h.empty
  have at4 : back.stack (base+4) = .initialized (.word e.parts.owner) :=
    (NativeConcatFrame14.after_saved (slot := 4) (by decide) (by decide)).trans h.ready.vector
  have at35 : back.stack (base+35) = .initialized (.flag true) :=
    (NativeConcatFrame14.after_saved (slot := 35) (by decide) (by decide)).trans h.dropFlag
  have dropped := NativeConcatFrame14.finishEmpty_exact (base := base) (out := back)
    (NativeConcatFrame14.frame_fits h.room) rfl parts at4 at35
  have kept : back.stack base = .initialized (.result (.error fault)) :=
    (NativeConcatFrame14.after_consumed base e.stack e.parts ret (.error fault)).2.2
  let t := NativeConcatFrame14.put (NativeConcatFrame14.put back.stack base 4 .moved)
    base 35 (.initialized (.flag false))
  refine ⟨t,?_,?_,?_,?_⟩
  · change resume cap base e.stack e.parts ret = some back at climbed
    simp only [finish,show (⟨next.block,(e.cell,next.state),next.stack⟩ : NativeConcatFrame14.Next Arena) = ret from rfl,
      climbed,dropped,Bind.bind,Option.bind_some]
    rfl
  all_goals simp [t,NativeConcatFrame14.put,NativeFrame14.setCell,kept]

end RegexRel.SourceMatch.Trust.NativeConcatClass14
