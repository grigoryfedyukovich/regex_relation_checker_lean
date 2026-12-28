module

public import RegexRel.SourceMatch.Trust.NativeParserSite14

/-! Resume directly from an installed activation. At this boundary the
typed expression or fault is obtained by projecting the finished callee.
The saved receiver is fetched again by the repetition MIR. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeParserWire14

open NativeParserStore14 (Physical)
open NativeParserFrame14 (atomFrame classFrame repeatFrame classRoom VacantAbove pop returnClass)
open NativeParserStack14 (atomIn classIn)
open NativeParserPop14 (publish)
open NativeParserResume14 (Outside)
open NativeParserSite14 (Image)
open NativeRepeatReturn14 (AtomResult Checkpoint Expr Ready onLook reduced)
open NativeRepeatReturnCursor14 (State peek project)
open MirBorrow14 (Ref read)
open MirClassCursor14 (inspected)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related)
open NativeClassScan14 (InputCell)
open RegexSourceLanguage (Policy)
open ParserSites (Fault)

abbrev Next (σ : Type) := Checkpoint Ref Fault (State Policy σ)

def unwind (b cap : Nat) (t : Physical) (nested : Bool) (v : AtomResult Fault) : Option Physical :=
  if nested then returnClass cap b (publish (classFrame b) t v)
  else pop cap (repeatFrame b) (atomFrame b) (publish (atomFrame b) t v) 4

def resume (im : Image raw manifest) (b cap : Nat) (t : Physical) (nested : Bool)
    (v : Expr) (cell : InputCell) (payload : σ) : Option (Next σ) := do
  let back ← unwind b cap t nested (.ok v)
  im.repeatSite.resume cap (repeatFrame b) back (cell,payload) peek

def abort (im : Image raw manifest) (b cap : Nat) (t : Physical) (e : Fault)
    (state : σ) : Option (Checkpoint Ref Fault σ) := do
  let back ← unwind b cap t true (.error e)
  im.repeatSite.resume cap (repeatFrame b) back state (fun _ _ => none)

def Success (b cap : Nat) (s : Physical) (r : Ref) (x : Expr)
    (cell : InputCell) (cursor : Cursor Policy) (payload : σ) (result : Option (Next σ)) : Prop :=
  ∃ t out, Ready cap (repeatFrame b) t r (.ok x) ∧ result = some out ∧
    out = onLook (repeatFrame b) t x (inspected cell,payload)
      (project (RustParserStream.peek cursor.input cursor.pos)) ∧
    out.state = (inspected cell,payload) ∧ read out.state.1 r = some cursor ∧
    read out.state.1 (MirBorrow14.handle cell .shared) = none ∧ Outside b cap s out.stack

variable (im : Image raw manifest) {b cap : Nat} {s : Physical} {r : Ref} {x : Expr}
  {cell : InputCell} {cursor : Cursor Policy} {payload : σ}

theorem returned {t : Physical} {nested : Bool} {z : Physical}
    (popped : unwind b cap t nested (.ok x) = some z)
    (safe : NativeParserPop14.Restored b cap s z r (.ok x))
    (live : read cell r = some cursor) (exclusive : r.loan.kind = .exclusive)
    (related : Related cursor) (payload : σ) :
    Success b cap s r x cell cursor payload (resume im b cap t nested x cell payload) := by
  obtain ⟨ready,tail,past⟩ := safe
  obtain ⟨ran,parent,child⟩ :=
    NativeRepeatReturnCursor14.returned im.repeatSite ready cell cursor payload live exclusive related
  let look := project (RustParserStream.peek cursor.input cursor.pos)
  have state := NativeRepeatReturn14.onLook_state (repeatFrame b) z x (inspected cell,payload) look
  refine ⟨z,_,ready,?_,rfl,state,?_,?_,?_⟩
  · simp only [resume,popped,Option.bind_some,Bind.bind]
    exact ran
  · rw [state]; exact parent
  · rw [state]; exact child
  · exact NativeParserResume14.outside tail past
      (NativeRepeatReturn14.onLook_frame (repeatFrame b) z x (inspected cell,payload) look)

theorem direct (room : classRoom b cap) (fresh : VacantAbove b cap s)
    (live : read cell r = some cursor) (exclusive : r.loan.kind = .exclusive)
    (related : Related cursor) (x : Expr) (payload : σ) :
    Success b cap s r x cell cursor payload
      (resume im b cap (atomIn b s r) false x cell payload) := by
  obtain ⟨z,popped,safe⟩ := NativeParserPop14.direct room fresh r (.ok x)
  exact returned im (t := atomIn b s r) (nested := false) popped safe live exclusive related payload

theorem nested (room : classRoom b cap) (fresh : VacantAbove b cap s)
    (live : read cell r = some cursor) (exclusive : r.loan.kind = .exclusive)
    (related : Related cursor) (lo : Nat) (x : Expr) (payload : σ) :
    Success b cap s r x cell cursor payload
      (resume im b cap (classIn b s r lo) true x cell payload) := by
  obtain ⟨z,popped,safe⟩ := NativeParserPop14.nested room fresh r lo (.ok x)
  exact returned im (t := classIn b s r lo) (nested := true) popped safe live exclusive related payload

theorem residual (room : classRoom b cap) (fresh : VacantAbove b cap s)
    (r : Ref) (lo : Nat) (e : Fault) (state : σ) :
    ∃ out, abort im b cap (classIn b s r lo) e state = some out ∧ out.block = 59 ∧
      out.state = state ∧ out.stack b = .initialized (.result (.error e)) ∧
      out.stack (b+4) = .moved ∧ Outside b cap s out.stack := by
  obtain ⟨z,popped,ready,tail,past⟩ := NativeParserPop14.nested room fresh r lo (.error e)
  obtain ⟨ret,_,_,moved,_⟩ := NativeRepeatReturn14.reduced_cells (repeatFrame b) z e
  refine ⟨⟨59,state,reduced (repeatFrame b) z e⟩,?_,rfl,rfl,ret,moved,?_⟩
  · simp [abort,unwind,popped,NativeRepeatReturn14.Image.resume,NativeRepeatReturn14.residual ready]
  · exact NativeParserResume14.outside tail past
      (NativeRepeatReturn14.reduced_frame (repeatFrame b) z e)

end RegexRel.SourceMatch.Trust.NativeParserWire14
