import RegexRel.OneReader.GroupSccRepeatAfterBounds
import RegexRel.OneReader.GroupSccRepeatQuantModel

namespace RegexRel.OneReader.ParserGroup
open RustParserStream
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

/-- The actual compiled repeat body for every simple quantifier and
nonquantifier suffix, with arbitrary actual atom result and typed cursor
callbacks. The 64-bit overflow assertions are not bypassed. -/
theorem repeatSimple {img} (ready : RepeatReady img) (invoke : Invoke) (brace : BraceCall)
    (owner next final kind : Val) (lo hi off : Nat) (q : SimpleQuantifier) (look : Option Entry)
    (fits : off+1 < 2^64) (plain : NoQuantifierLook look)
    (atomCall : invoke .atom owner = some (.node "Ok" [expr kind lo hi],next))
    (peekCall : invoke .peek next = some (Cursor.result (some ⟨off,q.character⟩),next))
    (bumpCall : invoke .bump next = some (Cursor.result (some ⟨off,q.character⟩),final))
    (suffixCall : invoke .peek final = some (Cursor.result look,final)) :
    Returns (repeatWorld img invoke brace) code54657 0 (frame owner) (fun t =>
      t 0 = .node "Ok" [repeatOut kind lo hi q.low q.high off (off+1)] ∧
        t parserOwner = final ∧ t 88 = .bool false) := by
  rqFast rqAt0 [rqBb0,atomCall]
  rqFast rqAt1 [rqBb1]
  rqFast rqAt2 [rqBb2]
  rqFast rqAt4 [rqBb4,peekCall]
  rqFast rqAt6 [rqBb6]
  change off+1 < 18446744073709551616 at fits
  have small : off < 18446744073709551616 := by omega
  have modEq := Nat.mod_eq_of_lt fits
  have notOvf := Nat.not_le_of_gt fits
  have noOverflow : ¬ 18446744073709551615 ≤ off := by omega
  have add : wordBinary "AddWithOverflow" 64 off 1 = some (.node "" [.nat (off+1),.bool false]) := by
    simp [wordBinary,small,noOverflow,modEq]
  cases q with
  | star =>
    rqFast rqAt7 [rqBb7,SimpleQuantifier.character]
    rqFast rqAt13 [rqBb13,bumpCall,SimpleQuantifier.character]
    rqFast rqAt14 [rqBb14,modEq,notOvf,fits,small,noOverflow,add]
    rqFast rqAt15 [rqBb15]
    apply repeatAfterBounds ready invoke brace _ final kind lo hi 0 off (off+1) none look plain
    all_goals simp [Store.set,frame,parserOwner,SimpleQuantifier.low,SimpleQuantifier.high,suffixCall,option] <;> rfl
  | plus =>
    rqFast rqAt7 [rqBb7,SimpleQuantifier.character]
    rqFast rqAt12 [rqBb12,bumpCall,SimpleQuantifier.character]
    rqFast rqAt16 [rqBb16,modEq,notOvf,fits,small,noOverflow,add]
    rqFast rqAt17 [rqBb17]
    apply repeatAfterBounds ready invoke brace _ final kind lo hi 1 off (off+1) none look plain
    all_goals simp [Store.set,frame,parserOwner,SimpleQuantifier.low,SimpleQuantifier.high,suffixCall,option] <;> rfl
  | question =>
    rqFast rqAt7 [rqBb7,SimpleQuantifier.character]
    rqFast rqAt11 [rqBb11,bumpCall,SimpleQuantifier.character]
    rqFast rqAt18 [rqBb18,modEq,notOvf,fits,small,noOverflow,add]
    rqFast rqAt19 [rqBb19]
    apply repeatAfterBounds ready invoke brace _ final kind lo hi 0 off (off+1) (some 1) look plain
    all_goals simp [Store.set,frame,parserOwner,SimpleQuantifier.low,SimpleQuantifier.high,suffixCall,option] <;> rfl

/-- The complete brace-success path executes the real parser callback and
the actual result discrimination before joining spans and allocating the Box. -/
theorem repeatBraced {img} (ready : RepeatReady img) (invoke : Invoke) (brace : BraceCall)
    (owner next final kind : Val) (lo hi off low stop : Nat) (high : Option Nat) (look : Option Entry)
    (plain : NoQuantifierLook look)
    (atomCall : invoke .atom owner = some (.node "Ok" [expr kind lo hi],next))
    (peekCall : invoke .peek next = some (Cursor.result (some ⟨off,'{'⟩),next))
    (braceCall : brace next = some (.node "Ok" [.node "" [.nat low,option (high.map Val.nat),.nat stop]],final))
    (suffixCall : invoke .peek final = some (Cursor.result look,final)) :
    Returns (repeatWorld img invoke brace) code54657 0 (frame owner) (fun t =>
      t 0 = .node "Ok" [repeatOut kind lo hi low high off stop] ∧ t parserOwner = final ∧ t 88 = .bool false) := by
  rqFast rqAt0 [rqBb0,atomCall]
  rqFast rqAt1 [rqBb1]
  rqFast rqAt2 [rqBb2]
  rqFast rqAt4 [rqBb4,peekCall]
  rqFast rqAt6 [rqBb6]
  rqFast rqAt7 [rqBb7]
  rqFast rqAt10 [rqBb10,braceCall]
  rqFast rqAt20 [rqBb20]
  rqFast rqAt21 [rqBb21]
  rqFast rqAt22 [rqBb22]
  apply repeatAfterBounds ready invoke brace _ final kind lo hi low off stop high look plain
  all_goals simp [Store.set,frame,parserOwner,suffixCall,option] <;> rfl

end RegexRel.OneReader.ParserGroup
