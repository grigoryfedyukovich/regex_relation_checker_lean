import RegexRel.OneReader.GroupDepthClass

namespace RegexRel.OneReader.GroupDepth

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def template := "b\"-group nesting exceeds the supported limit of \\xc0\\x00"

def displayVal : Val := .node "display" [.nat 128]

def formatVal : Val := .node "format" [.nat 128]

theorem refuse_returns {img : Array String} {s : Store} {d off : Nat} {ch : Char} {cs : List Char}
    (r : Ready s d off ch cs) (offBound : off+1 < 2^64)
    (spanOK : Leaves.Id.spanNew.capture.check img = true)
    (newOK : FrontendErrors.newCheck img = true)
    (unsupportedOK : FrontendErrors.unsupportedCheck img = true)
    (hintOK : FrontendErrors.hintCheck img = true) :
    Returns (world img) code 17 s (fun t => t 0 = errorValue off) := by
  let w := world img
  let a := (((s.set 26 (.ref 80 [])).set 25 (.node "," [.ref 80 []])).set 40 (.ref 80 [])).set 28 displayVal
  let b := (((a.set 27 (.node "[]" [displayVal])).set 29 (.str template)).set 30 (.ref 27 [])).set 24 formatVal
  let c := b.set 23 (.str (message 128))
  let d' := c.set 22 (.str (message 128))
  let e := d'.set 33 (.node "" [.nat (off+1),.bool false])
  let f := (e.set 32 (.nat (off+1))).set 31 (FrontendErrors.span off (off+1))
  let err := FrontendErrors.error (.node "Unsupported" []) (message 128) off (off+1) FrontendErrors.absent
  let g := f.set 21 err
  let hinted := FrontendErrors.error (.node "Unsupported" []) (message 128) off (off+1)
      (FrontendErrors.present "reduce nested grouping")
  let h := g.set 20 hinted
  let z := h.set 0 (errorValue off)
  have h17 : advance w b17 s = some (18,a) := by
    simp [w,a,displayVal,b17,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,truth,world,constants,call,Store.set,r.2.2.2.2.1]
  have h18 : advance w b18 a = some (19,b) := by
    simp [w,a,b,template,displayVal,formatVal,b18,advance,assignAll,Rhs.eval,Arg.eval,load,
      store,locate,walk,sub,put,End.next,truth,world,constants,call,Store.set]
  have h19 : advance w b19 b = some (20,c) := by
    simp [w,b,c,formatVal,b19,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,
      End.next,truth,world,constants,call,Store.set]
  have h20 : advance w b20 c = some (21,d') := by
    simp [w,c,d',b20,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,
      End.next,truth,world,constants,call,Store.set]
  have offSmall : off < 2^64 := by omega
  have safe : off < 18446744073709551615 := by omega
  have h21 : advance w b21 d' = some (22,e) := by
    simp [w,a,b,c,d',e,b21,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,truth,world,constants,call,Store.set,wordBinary,offSmall,Nat.mod_eq_of_lt offBound,
      Nat.not_le_of_gt offBound,safe,Nat.not_le_of_gt safe,r.2.2.2.2.2]
  have spanCall :
      Leaves.runChecked Leaves.Id.spanNew.capture img Leaves.world
      ((blank.set 1 (.nat off)).set 2 (.nat (off+1))) = some (FrontendErrors.span off (off+1)) := by
    rw [Leaves.runChecked_eq _ _ _ _ spanOK]
    exact Leaves.spanNew_exact blank off (off+1)
  have eo : e 11 = .nat off := by
    simp [a,b,c,d',e,Store.set,r.2.2.2.2.2]
  have h22 : advance w b22 e = some (23,f) := by
    simp [w,e,f,b22,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,truth,world,constants,call,Store.set,spanCall,eo,a,b,c,d',r.2.2.2.2.2]
  have u := FrontendErrors.unsupported_exact newOK unsupportedOK (message 128) off (off+1)
  have h23 : advance w b23 f = some (24,g) := by
    simp [w,a,b,c,d',e,f,g,err,b23,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,truth,world,constants,call,Store.set,u]
  have hi := FrontendErrors.hint_exact hintOK (.node "Unsupported" []) (message 128)
    off (off+1) FrontendErrors.absent "reduce nested grouping"
  have h24 : advance w b24 g = some (25,h) := by
    simp [w,g,h,err,hinted,b24,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,truth,world,constants,call,Store.set,hi]
  have h25 : advance w b25 h = some (35,z) := by
    simp [w,h,z,hinted,errorValue,b25,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,
      walk,sub,put,End.next,truth,world,Store.set]
  have last : Returns w code 35 z (fun t => t 0 = errorValue off) :=
    Returns.done (c := b35) rfl rfl rfl (by simp [z,Store.set])
  exact Returns.back (c := b17) rfl (by decide) h17
    (Returns.back (c := b18) rfl (by decide) h18
    (Returns.back (c := b19) rfl (by decide) h19
    (Returns.back (c := b20) rfl (by decide) h20
    (Returns.back (c := b21) rfl (by decide) h21
    (Returns.back (c := b22) rfl (by decide) h22
    (Returns.back (c := b23) rfl (by decide) h23
    (Returns.back (c := b24) rfl (by decide) h24
    (Returns.back (c := b25) rfl (by decide) h25 last))))))))

end RegexRel.OneReader.GroupDepth
