module

public import RegexRel.SourceMatch.Trust.NativeVecPayRoute14
public import RegexRel.SourceMatch.Trust.NativeJointCursor14

/-! Commit the paid continuation to the same heap as the receiver.
Distinguish insufficient balance from unavailable address space. Both
stop before the pending expression is moved. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointPush14

open NativeJointCursor14 (Active reattach)
open NativeVecPayStore14 (State request Space inPlace relocated)
open NativeVecPayFrame14 (staged operands)
open NativeVecPay14 (Continued parts)
open NativeConcatFrame14 (Next Physical Ready Room childBase)
open NativeParserFrame14 (VacantAbove)
open NativeVecPayCaller14 (Report liftPush)
open NativeVecPayRoute14 (quote)
open NativePlacementPayMeter14 (Request)
open NativeRepeatReturn14 (Expr)
open MirCursor14 (Cursor)
open RegexSourceLanguage (Policy)

def Effect (base cap : Nat) (caller : Physical) (next : Next σ)
    (s : State) (xs : List Expr) (x : Expr) (c : Cursor Policy) (loans : NativeLoan14.Memory NativeReceiverBytesLayout14.Layout) (gen : Nat)
    (past : List Request) (funds : Nat) (r : Report κ σ) : Prop :=
  let debit := request base s
  match r.outcome with
  | .ok (.appended out) =>
      Continued base cap next s.buffer.owner (xs ++ [x]) out ∧
      Active out.payload.2 (xs ++ [x]) c loans gen ∧
      if s.buffer.length < s.buffer.capacity then
        out.payload.2 = inPlace s x ∧ r.accepted = past ∧ r.remaining = funds
      else
        out.payload.2 = relocated s xs x ∧ r.accepted = past ++ [debit] ∧
        debit.bytes ≤ funds ∧ r.remaining = funds-debit.bytes
  | .error (.denied (.inr cut) ask) =>
      cut.frame = staged base caller next x ∧ cut.storage = s ∧
      operands cap base cut.frame = some (s.buffer.owner,x) ∧
      Active cut.storage xs c loans gen ∧ ask = debit ∧ r.accepted = past ∧
      r.remaining = funds ∧ funds < ask.bytes
  | .error (.unavailable (.inr cut) ask) =>
      cut.frame = staged base caller next x ∧ cut.storage = s ∧
      operands cap base cut.frame = some (s.buffer.owner,x) ∧
      Active cut.storage xs c loans gen ∧ ask = debit ∧ r.accepted = past ∧
      r.remaining = funds ∧ ask.bytes ≤ funds ∧ ¬Space s
  | _ => False

theorem commit (κ : Type) {base cap : Nat} {caller : Physical} (next : Next σ)
    {s : State} {xs : List Expr} {x : Expr} {c : Cursor Policy} {loans gen}
    (active : Active s xs c loans gen) (fitted : NativeVecPayBytes14.Fits x)
    (fresh : x.place ∉ xs.map (·.place)) (live : x.place ∈ s.arena.kept)
    (room : Room base cap) (ready : Ready base caller (parts s xs))
    (vacant : VacantAbove (childBase base) cap caller) (past : List Request) (funds : Nat) :
    Effect base cap caller next s xs x c loans gen past funds
      (liftPush (κ := κ) past (quote base caller next x s xs funds)) := by
  have args := NativeVecPayFrame14.staged_operands (ret := next) (x := x) room ready
  have fit := active.shared.storage.room
  by_cases spare : s.buffer.length < s.buffer.capacity
  · rw [quote,ite_eq_left spare]
    have h := NativeJointHeap14.append active.shared spare fitted fresh live
    refine ⟨NativeVecPay14.continued vacant rfl h.storage,reattach active h,?_⟩
    rw [ite_eq_left spare]
    exact ⟨rfl,List.append_nil _,rfl⟩
  · rw [quote,ite_eq_right spare]
    by_cases paid : (request base s).bytes ≤ funds
    · rw [ite_eq_left paid]
      by_cases space : Space s
      · rw [ite_eq_left space]
        have h := NativeJointHeap14.grow active.shared (by omega) fitted space fresh live
        refine ⟨NativeVecPay14.continued vacant rfl h.storage,reattach active h,?_⟩
        rw [ite_eq_right spare]
        exact ⟨rfl,rfl,paid,rfl⟩
      · rw [ite_eq_right space]
        exact ⟨rfl,rfl,args,active,rfl,List.append_nil _,rfl,paid,space⟩
    · rw [ite_eq_right paid]
      exact ⟨rfl,rfl,args,active,rfl,List.append_nil _,rfl,Nat.lt_of_not_ge paid⟩

end RegexRel.SourceMatch.Trust.NativeJointPush14
