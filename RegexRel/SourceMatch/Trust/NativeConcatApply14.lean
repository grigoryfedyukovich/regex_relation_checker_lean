module

public import RegexRel.SourceMatch.Trust.NativeConcatFramePinned14
public import RegexRel.SourceMatch.Trust.NativeRepeatClassExit14

/-! Consume the actual repetition checkpoint. An outstanding quantifier
keeps its live operand in the child. A finished, unquantified expression
moves into concatenation and releases the whole suffix for the next call. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeConcatApply14

open NativeConcatFrame14 (Physical Parts Returned Next childBase Room Ready after)
open NativeParserFrame14 (VacantAbove repeatFrame)
open NativeRepeatReturn14 (Expr lookTarget onLook)
open NativeRepeatReturnCursor14 (project)
open NativeClassScan14 (InputCell)
open NativeParserWire14 (Success)
open MirBorrow14 (Ref read)
open MirCursor14 (Cursor)
open RegexSourceLanguage (Policy)
open RustParserStream (peek)

inductive Step (σ : Type) where
  | appended (out : Returned σ)
  | pending (out : Next σ)

def applyChild (base cap : Nat) (caller : Physical) (parts : Parts) (child : Next σ) :
    Option (Step σ) :=
  if child.block = 59 then (NativeConcatFrame14.resume cap base caller parts child).map .appended
  else some (.pending child)

def bare (cursor : Cursor Policy) : Prop :=
  lookTarget (project (peek cursor.input cursor.pos)) = 9

instance (cursor : Cursor Policy) : Decidable (bare cursor) :=
  inferInstanceAs (Decidable (_ = (9 : Nat)))

structure Appended (base cap : Nat) (parts : Parts) (x : Expr)
    (r : Ref) (cursor : Cursor Policy) (payload : σ) (out : Returned σ) : Prop where
  control : out.block = 3
  items : out.parts.items = parts.items ++ [x]
  vector : out.parts.owner = parts.owner
  data : out.payload = payload
  live : read out.cell r = some cursor
  moved : out.stack (base+13) = .moved ∧ out.stack (base+16) = .moved
  tail : VacantAbove (childBase base) cap out.stack

def Effect (base cap : Nat) (parts : Parts) (x : Expr) (r : Ref)
    (cursor : Cursor Policy) (payload : σ) : Step σ → Prop
  | .appended out => bare cursor ∧ Appended base cap parts x r cursor payload out
  | .pending next => ¬ bare cursor ∧ next.block ≠ 59 ∧ next.state.2 = payload ∧
    read next.state.1 r = some cursor ∧
    next.stack (childBase base+2) = .initialized (.expr x) ∧
    next.stack (childBase base+88) = .initialized (.flag true)

theorem apply_exact {base cap : Nat} {caller : Physical} {parts : Parts} {payload : σ}
    {r : Ref} {cursor : Cursor Policy} {c : InputCell} {x : Expr} {child : Next σ}
    (room : Room base cap) (fresh : VacantAbove (childBase base) cap caller)
    (ready : Ready base caller parts)
    (ran : Success (childBase base) cap caller r x c cursor payload (some child)) :
    ∃ result, applyChild base cap caller parts child = some result ∧
      Effect base cap parts x r cursor payload result := by
  obtain ⟨t,z,_,got,same,state,parent,_,_⟩ := ran
  cases got
  let f := repeatFrame (childBase base)
  let seen := project (peek cursor.input cursor.pos)
  let afterPeek := (MirClassCursor14.inspected c,payload)
  by_cases plain : bare cursor
  · obtain ⟨block,ret,_⟩ := NativeRepeatReturn14.onLook_plain f t x afterPeek seen plain
    have done : child.block = 59 := by rw [same]; exact block
    have slot : child.stack (childBase base) = .initialized (.result (.ok x)) := by
      rw [same]; exact ret
    have moved := NativeConcatFrame14.resume_exact room ready done slot
    let out := after base caller parts child (.ok x)
    have consumed := NativeConcatFrame14.after_consumed base caller parts child (.ok x)
    refine ⟨.appended out,?_,plain,consumed.2.1,rfl,rfl,?_,parent,
      ⟨consumed.1,consumed.2.2.1⟩,NativeConcatFrame14.after_tail fresh⟩
    · simp [applyChild,done,moved,out]
    · change child.state.2 = payload
      rw [state]
  · have different : lookTarget seen ≠ 9 := plain
    change child = onLook f t x afterPeek seen at same
    cases look : seen with
    | none => rw [look] at different; exact False.elim (different rfl)
    | some item =>
      obtain ⟨off,ch⟩ := item
      rw [look] at different same
      obtain ⟨block,_,slot,_,_,_,_,_,flag⟩ :=
        NativeRepeatReturn14.onLook_quantifier f t x afterPeek off ch different
      have ne : child.block ≠ 59 := by
        rw [same,block]
        have targets := NativeRepeatReturn14.scalarTarget_cases ch
        simp at targets
        omega
      refine ⟨.pending child,by simp [applyChild,ne],plain,ne,?_,parent,?_,?_⟩
      · rw [state]
      · rw [same]; exact slot
      · rw [same]; exact flag

end RegexRel.SourceMatch.Trust.NativeConcatApply14
