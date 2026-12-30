import RegexRel.OneReader.GroupSccRepeatLazy

namespace RegexRel.OneReader.ParserGroup
open RustParserStream
set_option maxRecDepth 18000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

theorem repeatAgainTail {img} (ready : RepeatReady img) (invoke : Invoke) (brace : BraceCall)
    (s : Store) (owner kind : Val) (lo hi off : Nat) (ch : Char)
    (fits : off+1 < 2^64) (one : ch.utf8Size = 1)
    (held : s 61 = .node "" [.nat off,.char ch])
    (child : s 2 = expr kind lo hi) (flag : s 88 = .bool true) (state : s 100 = owner) :
    Returns (repeatWorld img invoke brace) code54657 44 s (fun t =>
      t 0 = .node "Err" [repeatedError ch off] ∧ t parserOwner = owner ∧
        t 2 = .released ∧ t 88 = .bool false) := by
  change off+1 < 18446744073709551616 at fits
  have small : off < 18446744073709551616 := by omega
  have noOverflow : ¬ 18446744073709551615 ≤ off := by omega
  have modEq := Nat.mod_eq_of_lt fits
  have add := repeatAddOne off fits
  have err : FrontendErrors.syntaxError img (repeatedMessage ch) (span off (off+1)) =
      some (FrontendErrors.error (.node "Syntax" []) (repeatedMessage ch) off (off+1) FrontendErrors.absent) :=
    FrontendErrors.syntax_exact ready.newError ready.syntaxOk _ _ _
  simp only [span] at err
  rqFast rqAt44 [rqBb44,held]
  rqFast rqAt45 [rqBb45,repeatedTemplate]
  rqFast rqAt46 [rqBb46]
  rqFast rqAt47 [rqBb47]
  rqFast rqAt48 [rqBb48,one]
  rqFast rqAt49 [rqBb49,add,small,noOverflow,modEq,one]
  rqFast rqAt50 [rqBb50]
  rqFast rqAt51 [rqBb51,err]
  rqFast rqAt52 [rqBb52]
  rqFast rqAt61 [rqBb61,flag]
  rqFast rqAt60 [rqBb60,child,service]
  rqFast rqAt58 [rqBb58]
  refine Returns.done rqAt59 rfl rfl ?_
  simp [Store.set,parserOwner,state,repeatedError]


end RegexRel.OneReader.ParserGroup
