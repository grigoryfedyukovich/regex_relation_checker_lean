import RegexRel.OneReader.GroupSccRepeatSuccess
import RegexRel.OneReader.GroupSccRepeatSuffix

namespace RegexRel.OneReader.ParserGroup
open RustParserStream
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

/-- Actual capture simple-quantifier prefix through the typed bounds
register; continuation proves the remaining code at pc24. -/
theorem repeatSimpleToBounds {img} (ready : RepeatReady img) (invoke : Invoke) (brace : BraceCall)
    (owner next final kind : Val) (lo hi off : Nat) (q : SimpleQuantifier)
    (fits : off+1 < 2^64) (P : Store → Prop)
    (atomCall : invoke .atom owner = some (.node "Ok" [expr kind lo hi],next))
    (peekCall : invoke .peek next = some (Cursor.result (some ⟨off,q.character⟩),next))
    (bumpCall : invoke .bump next = some (Cursor.result (some ⟨off,q.character⟩),final))
    (tail : ∀ s : Store, s 1 = .ref parserOwner [] → s 100 = final → s 2 = expr kind lo hi →
      s 88 = .bool true → s 9 = .nat off →
      s 17 = .node "" [.nat q.low,option (q.high.map Val.nat),.nat (off+1)] →
      Returns (repeatWorld img invoke brace) code54657 24 s P) :
    Returns (repeatWorld img invoke brace) code54657 0 (frame owner) P := by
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
    apply tail
    all_goals simp [Store.set,frame,parserOwner,SimpleQuantifier.low,SimpleQuantifier.high,option] <;> rfl
  | plus =>
    rqFast rqAt7 [rqBb7,SimpleQuantifier.character]
    rqFast rqAt12 [rqBb12,bumpCall,SimpleQuantifier.character]
    rqFast rqAt16 [rqBb16,modEq,notOvf,fits,small,noOverflow,add]
    rqFast rqAt17 [rqBb17]
    apply tail
    all_goals simp [Store.set,frame,parserOwner,SimpleQuantifier.low,SimpleQuantifier.high,option] <;> rfl
  | question =>
    rqFast rqAt7 [rqBb7,SimpleQuantifier.character]
    rqFast rqAt11 [rqBb11,bumpCall,SimpleQuantifier.character]
    rqFast rqAt18 [rqBb18,modEq,notOvf,fits,small,noOverflow,add]
    rqFast rqAt19 [rqBb19]
    apply tail
    all_goals simp [Store.set,frame,parserOwner,SimpleQuantifier.low,SimpleQuantifier.high,option] <;> rfl

/-- Actual capture brace-success prefix through the typed bounds register. -/
theorem repeatBracedToBounds {img} (ready : RepeatReady img) (invoke : Invoke) (brace : BraceCall)
    (owner next final kind : Val) (lo hi off low stop : Nat) (high : Option Nat) (P : Store → Prop)
    (atomCall : invoke .atom owner = some (.node "Ok" [expr kind lo hi],next))
    (peekCall : invoke .peek next = some (Cursor.result (some ⟨off,'{'⟩),next))
    (braceCall : brace next = some (.node "Ok" [.node "" [.nat low,option (high.map Val.nat),.nat stop]],final))
    (tail : ∀ s : Store, s 1 = .ref parserOwner [] → s 100 = final → s 2 = expr kind lo hi →
      s 88 = .bool true → s 9 = .nat off →
      s 17 = .node "" [.nat low,option (high.map Val.nat),.nat stop] →
      Returns (repeatWorld img invoke brace) code54657 24 s P) :
    Returns (repeatWorld img invoke brace) code54657 0 (frame owner) P := by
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
  apply tail
  all_goals simp [Store.set,frame,parserOwner,option] <;> rfl

/-- Full simple quantifier with lazy, possessive, or repeated suffix, including
actual captured diagnostic continuation and retirement of the child. -/
theorem repeatSimpleBad {img} (ready : RepeatReady img)
    (absEq : (FrontendErrors.absent == FrontendErrors.absent) = true)
    (invoke : Invoke) (brace : BraceCall)
    (owner next final kind : Val) (lo hi off badOff : Nat) (q : SimpleQuantifier) (bad : BadRepeatSuffix)
    (fits : off+1 < 2^64) (badFits : badOff+1 < 2^64)
    (atomCall : invoke .atom owner = some (.node "Ok" [expr kind lo hi],next))
    (peekCall : invoke .peek next = some (Cursor.result (some ⟨off,q.character⟩),next))
    (bumpCall : invoke .bump next = some (Cursor.result (some ⟨off,q.character⟩),final))
    (suffixCall : invoke .peek final = some (Cursor.result (some ⟨badOff,bad.character⟩),final)) :
    Returns (repeatWorld img invoke brace) code54657 0 (frame owner) (fun t =>
      t 0 = .node "Err" [bad.error badOff] ∧ t parserOwner = final ∧ t 2 = .released ∧ t 88 = .bool false) :=
  repeatSimpleToBounds ready invoke brace owner next final kind lo hi off q fits _ atomCall peekCall bumpCall
    (fun s self state child flag _ boundsReg =>
      repeatBadSuffix ready absEq invoke brace s final kind lo hi badOff q.low (off+1) q.high bad badFits
        self state child flag boundsReg suffixCall)

/-- Full accepted braced quantifier with a lazy, possessive, or repeated
suffix. Exact diagnostic and actual child drop. -/
theorem repeatBracedBad {img} (ready : RepeatReady img)
    (absEq : (FrontendErrors.absent == FrontendErrors.absent) = true)
    (invoke : Invoke) (brace : BraceCall)
    (owner next final kind : Val) (lo hi off low stop badOff : Nat) (high : Option Nat) (bad : BadRepeatSuffix)
    (badFits : badOff+1 < 2^64)
    (atomCall : invoke .atom owner = some (.node "Ok" [expr kind lo hi],next))
    (peekCall : invoke .peek next = some (Cursor.result (some ⟨off,'{'⟩),next))
    (braceCall : brace next = some (.node "Ok" [.node "" [.nat low,option (high.map Val.nat),.nat stop]],final))
    (suffixCall : invoke .peek final = some (Cursor.result (some ⟨badOff,bad.character⟩),final)) :
    Returns (repeatWorld img invoke brace) code54657 0 (frame owner) (fun t =>
      t 0 = .node "Err" [bad.error badOff] ∧ t parserOwner = final ∧ t 2 = .released ∧ t 88 = .bool false) :=
  repeatBracedToBounds ready invoke brace owner next final kind lo hi off low stop high _ atomCall peekCall braceCall
    (fun s self state child flag _ boundsReg =>
      repeatBadSuffix ready absEq invoke brace s final kind lo hi badOff low stop high bad badFits
        self state child flag boundsReg suffixCall)

end RegexRel.OneReader.ParserGroup
