module

public import RegexRel.SourceMatch.Trust.NativeVecPay14
public import RegexRel.SourceMatch.Trust.NativeConcatLoop14
public import RegexRel.SourceMatch.Trust.NativePaidRepeat14

/-! Connect the paid concatenation continuation to a repetition receipt.
Only a completed successful result invokes the push. The existing cursor
checkpoint and the earlier physical requests survive that invocation. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeVecPayCaller14

open NativeVecPayStore14 (State Buffer Valid)
open NativeVecPay14 (Checkpoint parts attach)
open NativeConcatFrame14 (EntryState Physical InputCell Next Returned childBase)
open NativeConcatFramePinned14 (Image)
open NativeParserStore14 (Arena)
open NativePlacementPayMeter14 (Receipt Stop Request)
open MirBorrow14 (Ref)

inductive Outcome (σ : Type) where
  | appended (out : Returned (σ × State))
  | completed (out : Returned (σ × State))
  | residual (out : Returned (σ × State))
  | pending (out : Next σ) (storage : State)

abbrev Report (κ σ : Type) := Receipt (κ ⊕ Checkpoint σ) (Outcome σ)

def fromChild (s : Stop κ) : Stop (κ ⊕ Checkpoint σ) :=
  match s with
  | .invalid cut => .invalid (.inl cut)
  | .denied cut req => .denied (.inl cut) req
  | .unavailable cut req => .unavailable (.inl cut) req

def fromPush (s : Stop (Checkpoint σ)) : Stop (κ ⊕ Checkpoint σ) :=
  match s with
  | .invalid cut => .invalid (.inr cut)
  | .denied cut req => .denied (.inr cut) req
  | .unavailable cut req => .unavailable (.inr cut) req

def liftPush (history : List Request)
    (step : Receipt (Checkpoint σ) (Returned (σ × State))) : Report κ σ :=
  ⟨history ++ step.accepted,step.remaining,
    match step.outcome with
    | .ok out => .ok (.appended out)
    | .error halt => .error (fromPush halt)⟩

def resumeChild (im : Image raw manifest) (cap base : Nat) (caller : Physical)
    (buffer : Buffer) (arenaOf : σ → Arena) (child : Receipt κ (Next σ)) :
    Option (Report κ σ) := do
  match child.outcome with
  | .error halt => return ⟨child.accepted,child.remaining,.error (fromChild halt)⟩
  | .ok ret =>
    let s : State := ⟨arenaOf ret.state.2,buffer⟩
    if ret.block = 59 then
      match ret.stack (childBase base) with
      | .initialized (.result (.ok _)) =>
        let ran ← NativeVecPay14.resume im cap base caller s ret child.remaining
        return liftPush child.accepted ran
      | .initialized (.result (.error _)) =>
        let xs ← s.items
        let out ← NativeConcatFrame14.resume cap base caller (parts s xs) ret
        return ⟨child.accepted,child.remaining,.ok (.residual (attach out s))⟩
      | _ => none
    else return ⟨child.accepted,child.remaining,.ok (.pending ret s)⟩

theorem child_stopped (im : Image raw manifest) (cap base : Nat) (caller : Physical)
    (buffer : Buffer) (arenaOf : σ → Arena) (history : List Request) (left : Nat) (halt : Stop κ) :
    resumeChild im cap base caller buffer arenaOf ⟨history,left,.error halt⟩ =
      some ⟨history,left,.error (fromChild (σ := σ) halt)⟩ := by rfl

theorem child_pending (im : Image raw manifest) (cap base : Nat) (caller : Physical)
    (buffer : Buffer) (arenaOf : σ → Arena) (history : List Request) (left : Nat)
    {ret : Next σ} (pending : ret.block ≠ 59) :
    resumeChild im cap base caller buffer arenaOf (κ := κ) ⟨history,left,.ok ret⟩ =
      some ⟨history,left,.ok (.pending ret ⟨arenaOf ret.state.2,buffer⟩)⟩ := by
  simp [resumeChild,pending]

theorem child_complete (im : Image raw manifest) {cap base : Nat} {caller : Physical}
    {buffer : Buffer} {arenaOf : σ → Arena} {history : List Request} {left : Nat}
    {ret : Next σ} {x : NativeRepeatReturn14.Expr}
    (returned : ret.block = 59)
    (value : ret.stack (childBase base) = .initialized (.result (.ok x))) :
    resumeChild im cap base caller buffer arenaOf (κ := κ) ⟨history,left,.ok ret⟩ =
      (NativeVecPay14.resume im cap base caller ⟨arenaOf ret.state.2,buffer⟩ ret left).map
        (liftPush history) := by
  simp [resumeChild,returned,value,Option.map_eq_bind]

theorem liftPush_conserves {history : List Request}
    {step : Receipt (Checkpoint σ) (Returned (σ × State))} {funds left : Nat}
    (before : left + (history.map Request.bytes).sum = funds)
    (after : step.conserves left) :
    (liftPush (κ := κ) history step).conserves funds := by
  simp only [liftPush,Receipt.conserves,List.map_append,List.sum_append] at after ⊢
  omega

abbrev Child (κ σ : Type) :=
  Nat → Nat → Physical → Ref → InputCell → Arena → Nat → Option (Receipt κ (Next σ))

def atEntry (im : Image raw manifest) (child : Child κ σ) (arenaOf : σ → Arena)
    (cap base : Nat) (entry : EntryState) (state : State) (funds : Nat) :
    Option (Report κ σ) := do
  guard (entry.block = 9 ∧ entry.parts.owner = state.buffer.owner)
  let result ← child (childBase base) cap entry.stack entry.receiver entry.cell state.arena funds
  resumeChild im cap base entry.stack state.buffer arenaOf result

theorem atEntry_child (im : Image raw manifest) (child : Child κ σ) (arenaOf : σ → Arena)
    {cap base funds : Nat} {entry : EntryState} {state : State}
    {returned : Receipt κ (Next σ)} (called : entry.block = 9)
    (owner : entry.parts.owner = state.buffer.owner)
    (ran : child (childBase base) cap entry.stack entry.receiver entry.cell state.arena funds =
      some returned) :
    atEntry im child arenaOf cap base entry state funds =
      resumeChild im cap base entry.stack state.buffer arenaOf returned := by
  simp [atEntry,called,owner,ran]

def fromInitial (im : Image raw manifest) (child : Child κ σ) (arenaOf : σ → Arena)
    (cap base : Nat) (stack : Physical) (receiver : Ref) (cell : InputCell) (arena : Arena)
    (owner funds : Nat) : Option (Report κ σ) := do
  let entry ← NativeConcatFrame14.prepare cap base stack receiver cell owner
  atEntry im child arenaOf cap base entry (.empty arena owner) funds

def dot (im : NativePaidRepeat14.Image raw manifest) :
    Child NativePlacementPay14.Checkpoint NativeRepeatDot14.Payload :=
  fun b cap stack recv cell arena funds =>
    (NativePaidRepeat14.run im b cap arena stack recv cell funds).map Prod.snd

def firstDot (im : Image raw manifest) (pay : NativePaidRepeat14.Image raw manifest)
    (cap base : Nat) (stack : Physical) (receiver : Ref) (cell : InputCell) (arena : Arena)
    (owner funds : Nat) : Option (Report NativePlacementPay14.Checkpoint NativeRepeatDot14.Payload) :=
  fromInitial im (dot pay) NativeRepeatDot14.Payload.arena cap base stack receiver cell arena owner funds

def loop (im : Image raw manifest) (child : Child κ σ) (arenaOf : σ → Arena)
    (cap base : Nat) (out : Returned (σ × State)) (funds : Nat) :
    Option (Sum (Returned (σ × State)) (Report κ σ)) := do
  let (recv,next) ← NativeConcatLoop14.step cap base out
  if next.block = 9 then
    let entry : EntryState := ⟨next.stack,next.cell,recv,next.parts,next.block⟩
    return .inr (← atEntry im child arenaOf cap base entry next.payload.2 funds)
  else return .inl next

/-- Continue from the paid receipt itself, using its remaining balance and
retaining the complete admission history. -/
def advance (im : Image raw manifest) (child : Child κ σ) (arenaOf : σ → Arena)
    (cap base : Nat) (before : Report κ σ) : Option (Report κ σ) := do
  let .ok (.appended out) := before.outcome | some before
  let next ← loop im child arenaOf cap base out before.remaining
  match next with
  | .inl done => return {before with outcome := .ok (.completed done)}
  | .inr more => return more.prepend before.accepted

theorem advance_stopped (im : Image raw manifest) (child : Child κ σ) (arenaOf : σ → Arena)
    (cap base : Nat) {before : Report κ σ} {err : Stop (κ ⊕ Checkpoint σ)}
    (stopped : before.outcome = .error err) :
    advance im child arenaOf cap base before = some before := by
  simp [advance,stopped]

theorem advance_next (im : Image raw manifest) (child : Child κ σ) (arenaOf : σ → Arena)
    {cap base : Nat} {before next : Report κ σ} {out : Returned (σ × State)}
    (appended : before.outcome = .ok (.appended out))
    (ran : loop im child arenaOf cap base out before.remaining = some (.inr next)) :
    advance im child arenaOf cap base before = some (next.prepend before.accepted) := by
  simp [advance,appended,ran]

theorem advance_accounting {before next : Report κ σ} {funds : Nat}
    (initial : before.conserves funds) (step : next.conserves before.remaining) :
    (next.prepend before.accepted).conserves funds := by
  simp only [Receipt.prepend,Receipt.conserves,List.map_append,List.sum_append] at *
  omega

def attachNext (ret : Next σ) (storage : State) : Next (σ × State) :=
  ⟨ret.block,(ret.state.1,(ret.state.2,storage)),ret.stack⟩

theorem attached_after (base : Nat) (s : Physical) (parts : NativeConcatFrame14.Parts)
    (ret : Next σ) (storage : State) (x : NativeRepeatReturn14.Expr) :
    attach (NativeConcatFrame14.after base s parts ret (.ok x)) storage =
      NativeConcatFrame14.after base s parts (attachNext ret storage) (.ok x) := by rfl

theorem loop_frame {base cap : Nat} {s : Physical} {parts : NativeConcatFrame14.Parts}
    {ret : Next σ} {storage : State} {x : NativeRepeatReturn14.Expr} {r : Ref}
    {cursor : MirCursor14.Cursor RegexSourceLanguage.Policy}
    (room : NativeConcatFrame14.Room base cap)
    (ready : NativeConcatFrame14.Ready base s parts)
    (scratch : NativeConcatLoop14.lookSlots base s = true)
    (self : s (base+1) = .initialized (.self r))
    (live : MirBorrow14.read ret.state.1 r = some cursor)
    (exclusive : r.loan.kind = .exclusive) (related : MirCursorModel14.Related cursor) :
    let saved := attach (NativeConcatFrame14.after base s parts ret (.ok x)) storage
    let look := RustParserStream.peek cursor.input cursor.pos
    let after := NativeConcatLoop14.observed base saved look
    NativeConcatLoop14.step cap base saved = some (r,after) ∧
      after.parts = saved.parts ∧ after.payload = saved.payload ∧
      MirBorrow14.read after.cell r = some cursor ∧
      MirBorrow14.read after.cell (MirBorrow14.handle saved.cell .shared) = none := by
  dsimp only
  refine ⟨?_,rfl,rfl,?_⟩
  · rw [attached_after]
    exact NativeConcatLoop14.step_exact (ret := attachNext ret storage) room ready scratch self
      live exclusive related
  · have restored := NativeConcatLoop14.observed_live (base := base)
      (look := RustParserStream.peek cursor.input cursor.pos)
      (out := attach (NativeConcatFrame14.after base s parts ret (.ok x)) storage) live exclusive
    exact ⟨restored.1,restored.2.1⟩

theorem loop_stops (im : Image raw manifest) (child : Child κ σ) (arenaOf : σ → Arena)
    {cap base funds : Nat} {out next : Returned (σ × State)} {recv : Ref}
    (peeked : NativeConcatLoop14.step cap base out = some (recv,next))
    (block : next.block = 16) :
    loop im child arenaOf cap base out funds = some (.inl next) := by
  simp [loop,peeked,block]

theorem loop_calls (im : Image raw manifest) (child : Child κ σ) (arenaOf : σ → Arena)
    {cap base funds : Nat} {out next : Returned (σ × State)} {recv : Ref}
    (peeked : NativeConcatLoop14.step cap base out = some (recv,next))
    (block : next.block = 9) :
    loop im child arenaOf cap base out funds =
      (atEntry im child arenaOf cap base ⟨next.stack,next.cell,recv,next.parts,next.block⟩
        next.payload.2 funds).map Sum.inr := by
  simp only [loop,peeked,Option.bind_some,Bind.bind,block,↓reduceIte,
    Option.map_eq_bind,Function.comp_def]
  rfl

end RegexRel.SourceMatch.Trust.NativeVecPayCaller14
