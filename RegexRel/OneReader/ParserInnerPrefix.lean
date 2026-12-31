import RegexRel.OneReader.ParserInnerWorld

namespace RegexRel.OneReader.ParserOuter

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

def initialOwner (text : String) (cfg : Val) : Val :=
  (Cursor.parser text 0 cfg).encoded

def altResult (success : Bool) (v : Val) : Val :=
  if success then okVal v else errVal v

def branchResult (success : Bool) (v : Val) : Val :=
  if success then .node "Continue" [v] else .node "Break" [errVal v]

def beforeAlt (text : String) (cfg : Val) : Store :=
  (frame text cfg).set 3 (initialOwner text cfg)

def afterAlt (text : String) (cfg next value : Val) (success : Bool) : Store :=
  (((beforeAlt text cfg).set 7 (.ref 3 [])).set 3 next).set 6 (altResult success value)

def prefixState (text : String) (cfg next value : Val) (success : Bool) : Store :=
  ((afterAlt text cfg next value success).set 5 (branchResult success value)).set 8
    (.nat (if success then 0 else 1))

theorem prefix_returns {img : Array String} {alt : AltCall} {anchor : AnchorCall} {text : String}
    {cfg next value : Val} {success : Bool} {P : Store → Prop}
    (newOK : ParserSteps.checkNew img = true)
    (called : alt (initialOwner text cfg) = some (altResult success value,next))
    (rest : Returns (innerWorld img alt anchor) innerCode (if success then 5 else 6)
      (prefixState text cfg next value success) P) :
    Returns (innerWorld img alt anchor) innerCode 0 (frame text cfg) P := by
  let w := innerWorld img alt anchor
  let s := frame text cfg
  let a := beforeAlt text cfg
  let b := afterAlt text cfg next value success
  let c := b.set 5 (branchResult success value)
  let d := prefixState text cfg next value success
  have n := ParserSteps.new_exact img ((blank.set 1 (.str text)).set 2 cfg) text cfg newOK
  have h0 : advance w inner0 s = some (1,a) := by
    simp [w,s,a,beforeAlt,frame,inner0,advance,assignAll,Arg.eval,load,store,locate,sub,put,
      End.next,innerWorld,innerCall,Store.set,n,initialOwner]
  have h1 : advance w inner1 a = some (2,b) := by
    simp [w,a,b,beforeAlt,afterAlt,inner1,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,
      End.next,innerWorld,innerCall,Store.set,called]
  have h2 : advance w inner2 b = some (3,c) := by
    cases success <;>
    simp [w,b,c,afterAlt,inner2,advance,assignAll,Arg.eval,load,store,locate,sub,put,
      End.next,innerWorld,innerCall,branch,altResult,branchResult,okVal,errVal,Store.set]
  have h3 : advance w inner3 c = some ((if success then 5 else 6),d) := by
    cases success <;>
    simp [w,c,d,prefixState,b,inner3,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,
      End.next,innerWorld,tags,truth,branchResult,Store.set]
  exact Returns.back (c := inner0) rfl (by decide) h0
    (Returns.back (c := inner1) rfl (by decide) h1
    (Returns.back (c := inner2) rfl (by decide) h2
    (Returns.back (c := inner3) rfl (by decide) h3 rest)))

theorem drop_parser {img : Array String} {alt : AltCall} {anchor : AnchorCall}
    {s : Store} {out owner dropped : Val}
    (h0 : s 0 = out) (h3 : s 3 = owner) (hx : s exprDrop = dropped) :
    Returns (innerWorld img alt anchor) innerCode 23 s
      (fun t => observed t = (out,owner,dropped,.released)) := by
  let w := innerWorld img alt anchor
  let t := (s.set parserDrop owner).set 3 .released
  have step : advance w inner23 s = some (24,t) := by
    simp [w,t,inner23,advance,assignAll,End.next,dropArgs,finishDrop,locate,sub,put,
      innerWorld,innerCall,unit,parserDrop,Store.set,h3]
  have last : Returns w innerCode 24 t (fun u => observed u = (out,owner,dropped,.released)) :=
    Returns.done (c := inner24) rfl rfl rfl (by simp [observed,t,parserDrop,exprDrop,Store.set,h0,hx,exprDrop] at *)
  exact Returns.back (c := inner23) rfl (by decide) step last

theorem drop_expression {img : Array String} {alt : AltCall} {anchor : AnchorCall}
    {s : Store} {out owner expr : Val}
    (h0 : s 0 = out) (h3 : s 3 = owner) (h4 : s 4 = expr) :
    Returns (innerWorld img alt anchor) innerCode 22 s
      (fun t => observed t = (out,owner,expr,.released)) := by
  let w := innerWorld img alt anchor
  let t := (s.set exprDrop expr).set 4 .released
  have step : advance w inner22 s = some (23,t) := by
    simp [w,t,inner22,advance,assignAll,End.next,dropArgs,finishDrop,locate,sub,put,
      innerWorld,innerCall,unit,exprDrop,Store.set,h4]
  have a : t 0 = out := by simp [t,exprDrop,Store.set,h0]
  have b : t 3 = owner := by simp [t,exprDrop,Store.set,h3]
  have e : t exprDrop = expr := by simp [t,exprDrop,Store.set]
  exact Returns.back (c := inner22) rfl (by decide) step (drop_parser a b e)

theorem alt_refused {img : Array String} {alt : AltCall} {anchor : AnchorCall}
    {text : String} {cfg next err : Val}
    (newOK : ParserSteps.checkNew img = true)
    (called : alt (initialOwner text cfg) = some (errVal err,next)) :
    Returns (innerWorld img alt anchor) innerCode 0 (frame text cfg)
      (fun t => observed t = (errVal err,next,.released,.released)) := by
  let w := innerWorld img alt anchor
  let s := prefixState text cfg next err false
  let t := (s.set 9 (errVal err)).set 0 (errVal err)
  have h6 : advance w inner6 s = some (23,t) := by
    simp [w,s,t,prefixState,branchResult,inner6,advance,assignAll,Rhs.eval,Arg.eval,load,
      store,locate,walk,sub,put,End.next,innerWorld,innerCall,errVal,Store.set]
  have a : t 0 = errVal err := by simp [t,Store.set]
  have b : t 3 = next := by simp [t,s,prefixState,afterAlt,Store.set]
  have e : t exprDrop = .released := by
    simp [t,s,prefixState,afterAlt,beforeAlt,frame,blank,exprDrop,Store.set]
  exact prefix_returns (success := false) newOK called
    (Returns.back (c := inner6) rfl (by decide) h6 (drop_parser a b e))

def optionVal : Option Val → Val
  | none => .node "None" []
  | some v => .node "Some" [v]

def peekState (text : String) (cfg next expr : Val) (response : Val) (found : Bool) : Store :=
  let s := prefixState text cfg next expr true
  (((((s.set 10 expr).set 4 expr).set 12 (.ref 3 [])).set 11 response).set 13
    (.nat (if found then 1 else 0)))

theorem alt_success_prefix {img : Array String} {alt : AltCall} {anchor : AnchorCall}
    {text : String} {cfg next expr : Val} {hit : Option Val} {P : Store → Prop}
    (newOK : ParserSteps.checkNew img = true)
    (called : alt (initialOwner text cfg) = some (okVal expr,next))
    (peeked : peekValue img next = some (optionVal hit))
    (rest : Returns (innerWorld img alt anchor) innerCode (if hit.isSome then 8 else 17)
      (peekState text cfg next expr (optionVal hit) hit.isSome) P) :
    Returns (innerWorld img alt anchor) innerCode 0 (frame text cfg) P := by
  let w := innerWorld img alt anchor
  let s := prefixState text cfg next expr true
  let t := (((s.set 10 expr).set 4 expr).set 12 (.ref 3 [])).set 11 (optionVal hit)
  let u := peekState text cfg next expr (optionVal hit) hit.isSome
  have h5 : advance w inner5 s = some (7,t) := by
    simp [w,s,t,prefixState,afterAlt,branchResult,inner5,advance,assignAll,Rhs.eval,Arg.eval,load,
      store,locate,walk,sub,put,End.next,innerWorld,innerCall,peeked,Store.set]
  have h7 : advance w inner7 t = some ((if hit.isSome then 8 else 17),u) := by
    cases hit <;>
    simp [w,s,t,u,peekState,inner7,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,
      End.next,innerWorld,tags,truth,optionVal,Store.set]
  exact prefix_returns (success := true) newOK called
    (Returns.back (c := inner5) rfl (by decide) h5
    (Returns.back (c := inner7) rfl (by decide) h7 rest))

end RegexRel.OneReader.ParserOuter
