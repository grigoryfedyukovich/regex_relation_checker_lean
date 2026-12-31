import RegexRel.OneReader.ParserInnerPrefix

namespace RegexRel.OneReader.ParserOuter

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

def unexpectedError (off : Nat) (ch : Char) : Val :=
  FrontendErrors.error (.node "Syntax" []) (unexpectedMessage ch)
    off (off+ch.utf8Size) FrontendErrors.absent

theorem trailing_refused {img : Array String} {alt : AltCall} {anchor : AnchorCall}
    {text : String} {cfg next expr : Val} {off : Nat} {ch : Char}
    (spanOK : Leaves.Id.spanNew.capture.check img = true)
    (newOK : FrontendErrors.newCheck img = true)
    (syntaxOK : FrontendErrors.syntaxCheck img = true)
    (safe : off + ch.utf8Size < 2^64) :
    Returns (innerWorld img alt anchor) innerCode 8
      (peekState text cfg next expr (.node "Some" [.node "" [.nat off,.char ch]]) true)
      (fun t => observed t = (errVal (unexpectedError off ch),next,expr,.released)) := by
  let w := innerWorld img alt anchor
  let s := peekState text cfg next expr (.node "Some" [.node "" [.nat off,.char ch]]) true
  let a := ((((((s.set 14 (.nat off)).set 15 (.char ch)).set 21 (.ref 15 [])).set 20
    (.node "," [.ref 15 []])).set 36 (.ref 15 [])).set 23 (.node "debug" [.char ch]))
  let b := (((a.set 22 (.node "[]" [.node "debug" [.char ch]])).set 24
    (.str unexpectedFormat)).set 25 (.ref 22 [])).set 19 (.node "format" [.char ch])
  let c := b.set 18 (.str (unexpectedMessage ch))
  let d := c.set 17 (.str (unexpectedMessage ch))
  let e := d.set 28 (.nat ch.utf8Size)
  let f := e.set 29 (.node "" [.nat (off+ch.utf8Size),.bool false])
  let g := (f.set 27 (.nat (off+ch.utf8Size))).set 26 (FrontendErrors.span off (off+ch.utf8Size))
  let h := g.set 16 (unexpectedError off ch)
  let t := h.set 0 (errVal (unexpectedError off ch))
  have h8 : advance w inner8 s = some (9,a) := by
    simp [w,s,a,peekState,inner8,advance,assignAll,Rhs.eval,Arg.eval,load,store,
      locate,walk,sub,put,End.next,innerWorld,innerCall,Store.set]
  have h9 : advance w inner9 a = some (10,b) := by
    simp [w,a,b,inner9,advance,assignAll,Rhs.eval,Arg.eval,load,store,
      locate,walk,sub,put,End.next,innerWorld,innerCall,unexpectedFormat,Store.set]
  have h10 : advance w inner10 b = some (11,c) := by
    simp [w,b,c,inner10,advance,assignAll,Arg.eval,load,store,
      locate,sub,put,End.next,innerWorld,innerCall,Store.set]
  have h11 : advance w inner11 c = some (12,d) := by
    simp [w,c,d,inner11,advance,assignAll,Arg.eval,load,store,
      locate,sub,put,End.next,innerWorld,innerCall,Store.set]
  have h12 : advance w inner12 d = some (13,e) := by
    simp [w,a,b,c,d,e,inner12,advance,assignAll,Arg.eval,load,store,
      locate,sub,put,End.next,innerWorld,innerCall,Store.set]
  have offFit : off < 18446744073709551616 := by omega
  have chFit : ch.utf8Size < 18446744073709551616 := by omega
  have sumFit : off + ch.utf8Size < 18446744073709551616 := safe
  have h13 : advance w inner13 e = some (14,f) := by
    simp [w,a,b,c,d,e,f,inner13,advance,assignAll,Rhs.eval,Arg.eval,load,store,
      locate,walk,sub,put,End.next,truth,wordBinary,Store.set,
      offFit,chFit,Nat.mod_eq_of_lt sumFit,Nat.not_le_of_gt sumFit]
  have h14 : advance w inner14 f = some (15,g) := by
    simp [w,a,b,c,d,e,f,g,inner14,advance,assignAll,Rhs.eval,Arg.eval,load,store,
      locate,walk,sub,put,End.next,innerWorld,innerCall,Store.set,spanCall_exact spanOK]
  have err := FrontendErrors.syntax_exact newOK syntaxOK (unexpectedMessage ch) off (off+ch.utf8Size)
  have h15 : advance w inner15 g = some (16,h) := by
    simp [w,a,b,c,d,e,f,g,h,inner15,advance,assignAll,Arg.eval,load,store,
      locate,sub,put,End.next,innerWorld,innerCall,Store.set,err,unexpectedError]
  have h16 : advance w inner16 h = some (22,t) := by
    simp [w,h,t,inner16,advance,assignAll,Rhs.eval,Arg.eval,load,store,
      locate,sub,put,End.next,Store.set,errVal]
  have o : t 0 = errVal (unexpectedError off ch) := by simp [t,Store.set]
  have p : t 3 = next := by simp [t,h,g,f,e,d,c,b,a,s,peekState,prefixState,afterAlt,Store.set]
  have x : t 4 = expr := by simp [t,h,g,f,e,d,c,b,a,s,peekState,Store.set]
  exact Returns.back (c := inner8) rfl (by decide) h8
    (Returns.back (c := inner9) rfl (by decide) h9
    (Returns.back (c := inner10) rfl (by decide) h10
    (Returns.back (c := inner11) rfl (by decide) h11
    (Returns.back (c := inner12) rfl (by decide) h12
    (Returns.back (c := inner13) rfl (by decide) h13
    (Returns.back (c := inner14) rfl (by decide) h14
    (Returns.back (c := inner15) rfl (by decide) h15
    (Returns.back (c := inner16) rfl (by decide) h16 (drop_expression o p x)))))))))

end RegexRel.OneReader.ParserOuter
