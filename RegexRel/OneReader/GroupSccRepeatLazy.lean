import RegexRel.OneReader.GroupSccRepeatFastSteps

namespace RegexRel.OneReader.ParserGroup
open RustParserStream
set_option maxRecDepth 18000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

theorem repeatAddOne (i : Nat) (fits : i+1 < 2^64) :
    wordBinary "AddWithOverflow" 64 i 1 = some (.node "" [.nat (i+1),.bool false]) := by
  change i+1 < 18446744073709551616 at fits
  have small : i < 18446744073709551616 := by omega
  simp [wordBinary,small,Nat.not_le_of_gt fits,Nat.mod_eq_of_lt fits]

def suffixError (ch : Char) (off : Nat) : Val :=
  FrontendErrors.error (.node "Unsupported" []) (suffixMessage ch) off (off+1)
    (FrontendErrors.present suffixHint)
def repeatedError (ch : Char) (off : Nat) : Val :=
  FrontendErrors.error (.node "Syntax" []) (repeatedMessage ch) off (off+1) FrontendErrors.absent

/-- Lazy/possessive suffix diagnostics, exact constructor/hint calls and
the actual owned child drop. Every diagnostic value remains typed. -/
def repeatHintGate (img : Array String) : Bool :=
  repeatGate img && (FrontendErrors.absent == FrontendErrors.absent)

theorem repeatLazyTail {img} (ready : RepeatReady img)
    (absEq : (FrontendErrors.absent == FrontendErrors.absent) = true)
    (invoke : Invoke) (brace : BraceCall)
    (s : Store) (owner kind : Val) (lo hi off : Nat) (ch : Char)
    (fits : off+1 < 2^64)
    (held : s 36 = Cursor.result (some ⟨off,ch⟩))
    (child : s 2 = expr kind lo hi) (flag : s 88 = .bool true) (state : s 100 = owner) :
    Returns (repeatWorld img invoke brace) code54657 27 s (fun t =>
      t 0 = .node "Err" [suffixError ch off] ∧ t parserOwner = owner ∧
        t 2 = .released ∧ t 88 = .bool false) := by
  change off+1 < 18446744073709551616 at fits
  have small : off < 18446744073709551616 := by omega
  have noOverflow : ¬ 18446744073709551615 ≤ off := by omega
  have modEq := Nat.mod_eq_of_lt fits
  have add := repeatAddOne off fits
  have err : FrontendErrors.unsupported img (suffixMessage ch) (span off (off+1)) =
      some (FrontendErrors.error (.node "Unsupported" []) (suffixMessage ch) off (off+1) FrontendErrors.absent) :=
    FrontendErrors.unsupported_exact ready.newError ready.unsupported _ _ _
  have hint := FrontendErrors.hint_exact ready.hint (.node "Unsupported" []) (suffixMessage ch)
    off (off+1) FrontendErrors.absent suffixHint
  simp only [span] at err
  simp only [suffixHint] at hint
  rqFast rqAt27 [rqBb27,held]
  rqFast rqAt28 [rqBb28,suffixTemplate]
  rqFast rqAt29 [rqBb29]
  rqFast rqAt30 [rqBb30]
  rqFast rqAt31 [rqBb31,add,small,noOverflow,modEq]
  rqFast rqAt32 [rqBb32]
  rqFast rqAt33 [rqBb33,err]
  rqFast rqAt34 [rqBb34,hint,suffixHint,absEq]
  rqFast rqAt35 [rqBb35]
  rqFast rqAt61 [rqBb61,flag]
  rqFast rqAt60 [rqBb60,child,service]
  rqFast rqAt58 [rqBb58]
  refine Returns.done rqAt59 rfl rfl ?_
  simp [Store.set,parserOwner,state,suffixError,suffixHint]


end RegexRel.OneReader.ParserGroup
