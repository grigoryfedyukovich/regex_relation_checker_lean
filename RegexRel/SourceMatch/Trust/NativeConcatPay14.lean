module

public import RegexRel.SourceMatch.Trust.NativeConcatApply14
public import RegexRel.SourceMatch.Trust.NativePaidRepeatExit14

/-! Append a paid dot to an existing concatenation or retain the first
denial. The proof takes a prepared caller, allowing both the top-level
entry and a later iteration to use the same statement. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeConcatPay14

open NativeConcatFrame14 (EntryState Room Ready childBase)
open NativeConcatApply14 (Step Effect applyChild apply_exact)
open NativeParserStore14 (Arena)
open NativeParserFrame14 (VacantAbove)
open NativePaidRepeat14 (Image)
open NativePaidDotRoute14 (price)
open NativeRepeatDot14 (Payload span carry)
open NativePlacementPay14 (Checkpoint)
open NativePlacementPayMeter14 (Receipt Request)
open NativeAtomDot14 (frontier)
open MirBorrow14 (read)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related updated)
open RustParserStream (Entry peek)
open RegexSourceLanguage (Policy)

def payloadOf : NativeConcatApply14.Step Payload → Payload
  | .appended out => out.payload
  | .pending next => next.state.2

def run (im : Image raw manifest) (base cap : Nat) (a : Arena) (e : EntryState) (funds : Nat) :
    Option (Receipt Checkpoint (NativeConcatApply14.Step Payload)) := do
  guard (e.block = 9)
  let (_,receipt) ← NativePaidRepeat14.run im (childBase base) cap a e.stack e.receiver e.cell funds
  match receipt.outcome with
  | .error halt => return ⟨receipt.accepted,receipt.remaining,.error halt⟩
  | .ok next =>
    let step ← applyChild base cap e.stack e.parts next
    return ⟨receipt.accepted,receipt.remaining,.ok step⟩

def charged (cursor : Cursor Policy) :=
  price cursor.config.alphabet cursor.config.dotMatchesNewline

variable (im : Image raw manifest) (base cap : Nat) (a : Arena) (e : EntryState)
  (cursor : Cursor Policy) (funds : Nat)

def Accepted : Prop :=
  ∃ requests step ret, run im base cap a e funds = some ⟨requests,funds-charged cursor,.ok step⟩ ∧
    (payloadOf step).arena.Valid ∧
    payloadOf step = carry a cursor.config ret (funds-charged cursor) ∧
    Effect base cap e.parts (span cursor ret) e.receiver {cursor with pos := cursor.pos+1}
      (payloadOf step) step

def Denied : Prop :=
  ∃ paid left checkpoint request,
    run im base cap a e funds = some ⟨paid,left,.error (.denied checkpoint request)⟩ ∧
    request.line = NativePaidRepeatExit14.denialLine cursor.config funds ∧
    left < request.bytes ∧ left + (paid.map Request.bytes).sum = funds

variable {base cap a e cursor funds}

theorem execute (room : Room base cap) (fresh : VacantAbove (childBase base) cap e.stack)
    (ready : Ready base e.stack e.parts) (invoked : e.block = 9) (valid : a.Valid)
    (live : read e.cell e.receiver = some cursor) (exclusive : e.receiver.loan.kind = .exclusive)
    (related : Related cursor) (width : cursor.input.utf8ByteSize < 2^64)
    {tok : Entry} (found : peek cursor.input cursor.pos = some tok) (isDot : tok.character = '.')
    (space : frontier a.limit cursor.config.alphabet cursor.config.dotMatchesNewline < 2^63)
    (funds : Nat) :
    if charged cursor ≤ funds then Accepted im base cap a e cursor funds
    else Denied im base cap a e cursor funds := by
  split
  · rename_i enough
    obtain ⟨ret,next,requests,ran,census,success⟩ :=
      NativePaidRepeat14.funded im room fresh valid live exclusive related width found isDot enough space
    obtain ⟨step,joined,effect⟩ := apply_exact room fresh ready success
    have same : payloadOf step = carry a cursor.config ret (funds-charged cursor) := by
      cases step with
      | appended out => exact effect.2.data
      | pending out => exact effect.2.2.1
    refine ⟨requests,step,ret,?_,?_,same,?_⟩
    · simp [run,invoked,ran,joined,charged]
    · obtain ⟨t,z,_,got,_,state,_⟩ := success
      cases got
      rw [state] at census
      rw [same]
      exact census
    · rw [same]
      exact effect
  · rename_i insufficient
    obtain ⟨paid,left,checkpoint,request,ran,line,short,total⟩ :=
      NativePaidRepeatExit14.denied im room fresh valid live exclusive related width found isDot
        (Nat.lt_of_not_ge insufficient) space
    refine ⟨paid,left,checkpoint,request,?_,line,short,total⟩
    simp [run,invoked,ran]

end RegexRel.SourceMatch.Trust.NativeConcatPay14
