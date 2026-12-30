import RegexRel.OneReader.GroupSccRepeatFastSteps

namespace RegexRel.OneReader.ParserGroup
open RustParserStream
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

theorem repeatFinish {img} (ready : RepeatReady img) (invoke : Invoke) (brace : BraceCall)
    (s : Store) (owner kind : Val) (lo hi low start stop : Nat) (high : Option Nat)
    (child : s 2 = expr kind lo hi) (lowReg : s 14 = .nat low)
    (highReg : s 15 = option (high.map Val.nat)) (startReg : s 9 = .nat start)
    (stopReg : s 16 = .nat stop) (state : s 100 = owner) :
    Returns (repeatWorld img invoke brace) code54657 53 s (fun t =>
      t 0 = .node "Ok" [repeatOut kind lo hi low high start stop] ∧ t parserOwner = owner ∧ t 88 = .bool false) := by
  have joined : ClassParser.runSpanJoin img (span lo hi) (span start stop) =
      some (span (min lo start) (max hi stop)) := ClassParser.spanJoin_exact ready.joinSpan _ _ _ _
  simp only [span] at joined
  rqFast rqAt53 [rqBb53,child,startReg,stopReg]
  rqFast rqAt54 [rqBb54,child,startReg,stopReg,joined]
  rqFast rqAt55 [rqBb55,child]
  rqFast rqAt56 [rqBb56,highReg,lowReg]
  rqFast rqAt57 [rqBb57]
  refine Returns.done rqAt59 rfl rfl ?_
  simp [Store.set,parserOwner,state,repeatOut,child,highReg,lowReg,expr,span]


end RegexRel.OneReader.ParserGroup
