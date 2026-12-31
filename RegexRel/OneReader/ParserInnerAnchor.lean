import RegexRel.OneReader.ParserInnerPrefix

namespace RegexRel.OneReader.ParserOuter

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

theorem anchorReturns {img : Array String} {alt : AltCall} {anchor : AnchorCall}
    {text : String} {cfg next expr v : Val} {success : Bool}
    (called : anchor expr = some (altResult success v)) :
    Returns (innerWorld img alt anchor) innerCode 17
      (peekState text cfg next expr (.node "None" []) false)
      (fun t => observed t =
        (if success then okVal expr else errVal v,next,if success then .released else expr,.released)) := by
  let w := innerWorld img alt anchor
  let s := peekState text cfg next expr (.node "None" []) false
  let a := (s.set 32 (.ref 4 [])).set 31 (altResult success v)
  let b := a.set 30 (branchResult success v)
  let c := b.set 33 (.nat (if success then 0 else 1))
  have h17 : advance w inner17 s = some (18,a) := by
    simp [w,s,a,peekState,inner17,advance,assignAll,Rhs.eval,Arg.eval,load,store,
      locate,sub,put,End.next,innerWorld,innerCall,Store.set,called]
  have h18 : advance w inner18 a = some (19,b) := by
    cases success <;>
    simp [w,a,b,inner18,advance,assignAll,Arg.eval,load,store,locate,sub,put,
      End.next,innerWorld,innerCall,branch,altResult,branchResult,okVal,errVal,Store.set]
  have h19 : advance w inner19 b = some ((if success then 20 else 21),c) := by
    cases success <;>
    simp [w,b,c,inner19,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,
      End.next,innerWorld,tags,truth,branchResult,Store.set]
  refine Returns.back (c := inner17) rfl (by decide) h17
    (Returns.back (c := inner18) rfl (by decide) h18
    (Returns.back (c := inner19) rfl (by decide) h19 ?_))
  cases success
  · let t := (c.set 34 (errVal v)).set 0 (errVal v)
    have h21 : advance w inner21 c = some (22,t) := by
      simp [w,a,b,c,t,inner21,advance,assignAll,Rhs.eval,Arg.eval,load,store,
        locate,walk,sub,put,End.next,innerWorld,innerCall,branchResult,errVal,Store.set]
    have o : t 0 = errVal v := by simp [t,Store.set]
    have p : t 3 = next := by
      simp [t,c,b,a,s,peekState,prefixState,afterAlt,Store.set]
    have x : t 4 = expr := by simp [t,c,b,a,s,peekState,Store.set]
    exact Returns.back (c := inner21) rfl (by decide) h21 (drop_expression o p x)
  · let t := (((c.set 35 expr).set 0 (okVal expr)).set parserDrop next).set 3 .released
    have h20 : advance w inner20 c = some (24,t) := by
      simp [w,a,b,c,s,t,peekState,prefixState,afterAlt,inner20,advance,assignAll,Rhs.eval,
        Arg.eval,load,store,locate,sub,put,End.next,dropArgs,finishDrop,
        innerWorld,innerCall,unit,parserDrop,Store.set,okVal]
    have e : t exprDrop = .released := by
      simp [t,c,b,a,s,peekState,prefixState,afterAlt,beforeAlt,frame,blank,parserDrop,exprDrop,Store.set]
    exact Returns.back (c := inner20) rfl (by decide) h20
      (Returns.done (c := inner24) rfl rfl rfl (by
        simp [observed,t,parserDrop,exprDrop,Store.set,c,b,a,s,peekState,prefixState,afterAlt,
          beforeAlt,frame,blank]))

end RegexRel.OneReader.ParserOuter
