import RegexRel.OneReader.GroupSccRepeatFinish

namespace RegexRel.OneReader.ParserGroup
open RustParserStream
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

theorem repeatAfterBounds {img} (ready : RepeatReady img) (invoke : Invoke) (brace : BraceCall)
    (s : Store) (owner kind : Val) (lo hi low start stop : Nat) (high : Option Nat)
    (look : Option Entry) (plain : NoQuantifierLook look)
    (self : s 1 = .ref parserOwner []) (state : s 100 = owner)
    (child : s 2 = expr kind lo hi) (startReg : s 9 = .nat start)
    (boundsReg : s 17 = .node "" [.nat low,option (high.map Val.nat),.nat stop])
    (peeked : invoke .peek owner = some (Cursor.result look,owner)) :
    Returns (repeatWorld img invoke brace) code54657 24 s (fun t =>
      t 0 = .node "Ok" [repeatOut kind lo hi low high start stop] ∧ t parserOwner = owner ∧ t 88 = .bool false) := by
  change s 1 = .ref 100 [] at self
  rqFast rqAt24 [rqBb24,self,state,peeked,boundsReg]
  cases look with
  | none =>
    rqFast rqAt25 [rqBb25]
    rqFast rqAt36 [rqBb36,self,state,peeked]
    rqFast rqAt37 [rqBb37]
    rqFast rqAt38 [rqBb38]
    rqFast rqAt41 [rqBb41]
    apply repeatFinish ready
    all_goals simp [Store.set,state,child,startReg,boundsReg] <;> rfl
  | some e =>
    obtain ⟨a,b,c,d⟩ := plain
    rqFast rqAt25 [rqBb25]
    rqFast rqAt26 [rqBb26,b,c]
    rqFast rqAt36 [rqBb36,self,state,peeked]
    rqFast rqAt37 [rqBb37]
    rqFast rqAt39 [rqBb39,a,b,c,d]
    rqFast rqAt38 [rqBb38]
    rqFast rqAt41 [rqBb41]
    apply repeatFinish ready
    all_goals simp [Store.set,state,child,startReg,boundsReg] <;> rfl


end RegexRel.OneReader.ParserGroup
