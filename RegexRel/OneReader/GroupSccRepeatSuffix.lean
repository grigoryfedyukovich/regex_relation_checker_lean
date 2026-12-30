import RegexRel.OneReader.GroupSccRepeatAgain

namespace RegexRel.OneReader.ParserGroup
open RustParserStream
set_option maxRecDepth 18000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

inductive BadRepeatSuffix
  | lazy | possessive | star | braces

def BadRepeatSuffix.character : BadRepeatSuffix → Char
  | .lazy => '?'
  | .possessive => '+'
  | .star => '*'
  | .braces => '{'

def BadRepeatSuffix.error : BadRepeatSuffix → Nat → Val
  | .lazy,off => suffixError '?' off
  | .possessive,off => suffixError '+' off
  | .star,off => repeatedError '*' off
  | .braces,off => repeatedError '{' off

/-- The successful quantifier's suffix classification includes both
priority branches. The second branch actually peeks again and executes the
checked expect. No suffix is consumed when constructing the diagnostic. -/
theorem repeatBadSuffix {img} (ready : RepeatReady img)
    (absEq : (FrontendErrors.absent == FrontendErrors.absent) = true)
    (invoke : Invoke) (brace : BraceCall)
    (s : Store) (owner kind : Val) (lo hi offset low stop : Nat) (high : Option Nat)
    (bad : BadRepeatSuffix) (fits : offset+1 < 2^64)
    (self : s 1 = .ref parserOwner []) (state : s 100 = owner)
    (child : s 2 = expr kind lo hi) (flag : s 88 = .bool true)
    (boundsReg : s 17 = .node "" [.nat low,option (high.map Val.nat),.nat stop])
    (peeked : invoke .peek owner = some (Cursor.result (some ⟨offset,bad.character⟩),owner)) :
    Returns (repeatWorld img invoke brace) code54657 24 s (fun t =>
      t 0 = .node "Err" [bad.error offset] ∧ t parserOwner = owner ∧ t 2 = .released ∧ t 88 = .bool false) := by
  change s 1 = .ref 100 [] at self
  rqFast rqAt24 [rqBb24,self,state,peeked,boundsReg]
  rqFast rqAt25 [rqBb25]
  cases bad with
  | lazy =>
    rqFast rqAt26 [rqBb26,BadRepeatSuffix.character]
    apply repeatLazyTail ready absEq invoke brace _ owner kind lo hi offset '?' fits
    all_goals simp [Store.set,state,child,flag,BadRepeatSuffix.character,BadRepeatSuffix.error] <;> rfl
  | possessive =>
    rqFast rqAt26 [rqBb26,BadRepeatSuffix.character]
    apply repeatLazyTail ready absEq invoke brace _ owner kind lo hi offset '+' fits
    all_goals simp [Store.set,state,child,flag,BadRepeatSuffix.character,BadRepeatSuffix.error] <;> rfl
  | star =>
    rqFast rqAt26 [rqBb26,BadRepeatSuffix.character]
    rqFast rqAt36 [rqBb36,self,state,peeked,BadRepeatSuffix.character]
    rqFast rqAt37 [rqBb37]
    rqFast rqAt39 [rqBb39]
    rqFast rqAt40 [rqBb40]
    rqFast rqAt41 [rqBb41]
    rqFast rqAt42 [rqBb42,self,state,peeked,BadRepeatSuffix.character]
    rqFast rqAt43 [rqBb43]
    apply repeatAgainTail ready invoke brace _ owner kind lo hi offset '*' fits rfl
    all_goals simp [Store.set,state,child,flag,BadRepeatSuffix.character,BadRepeatSuffix.error] <;> rfl
  | braces =>
    rqFast rqAt26 [rqBb26,BadRepeatSuffix.character]
    rqFast rqAt36 [rqBb36,self,state,peeked,BadRepeatSuffix.character]
    rqFast rqAt37 [rqBb37]
    rqFast rqAt39 [rqBb39]
    rqFast rqAt40 [rqBb40]
    rqFast rqAt41 [rqBb41]
    rqFast rqAt42 [rqBb42,self,state,peeked,BadRepeatSuffix.character]
    rqFast rqAt43 [rqBb43]
    apply repeatAgainTail ready invoke brace _ owner kind lo hi offset '{' fits rfl
    all_goals simp [Store.set,state,child,flag,BadRepeatSuffix.character,BadRepeatSuffix.error] <;> rfl

end RegexRel.OneReader.ParserGroup
