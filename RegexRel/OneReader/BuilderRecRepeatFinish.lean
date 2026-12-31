import RegexRel.OneReader.BuilderRecRepeatOptional

namespace RegexRel.OneReader.BuilderRecRepeat
open BuilderRec BuilderBuildLeaf BuilderLeaves BuilderRecRepeatCapture
open EscapeLiteral (Within)
open Decimal (readRef)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def finishInv (s : Store) (tree owner : Val) (entry exit joint : Nat)
    (last : Option (Nat × Nat)) : Prop :=
  s builderOwner = owner ∧ s exprOwner = tree ∧ s 1 = builderRef ∧ s 2 = exprRef ∧
  s 5 = fragVal entry exit ∧ s 6 = optFrag last ∧ s 36 = .nat joint

theorem finishPrefix {img child s tree owner lo entry exit joint last one fuel P}
    (inv : reqInv s tree owner lo none lo entry exit last)
    (alloc : runState img owner = some (.nat joint,one))
    (rest : ∀ t, finishInv t tree one entry exit joint last →
      Within (repeatWorld img child) repeatCode fuel 22 t P) :
    Within (repeatWorld img child) repeatCode (fuel+2) 7 s P := by
  rcases inv with ⟨held,tr,self,eref,minv,maxv,frag,prev,iter⟩
  change s 180 = owner at held
  change s 181 = tree at tr
  let a := s.set 19 (.nat 0)
  let b := (a.set builderOwner one).set 36 (.nat joint)
  have h7 : advance (repeatWorld img child) repeatCode[7] s = some (10,a) := by
    simp [advance,repeatCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
      End.next,a,maxv,optWord,repeatWorld,recWorld,tagNumber,truth]
  have halloc := callState (img:=img) (child:=child) a owner one joint
    (by simp [a,Store.set,builderOwner,held]) alloc
  have h10 : advance (repeatWorld img child) repeatCode[10] a = some (22,b) := by
    change ((recWorld img child).call "nfa::Builder::state" [s 1] a).bind
      (fun (v,t) => some (22,t.set 36 v)) = _
    rw [self,halloc]; rfl
  have inv' : finishInv b tree one entry exit joint last := by
    simp [finishInv,b,a,Store.set,builderOwner,exprOwner,tr,self,eref,frag,prev]
  exact Within.back rfl (by decide) h7 (Within.back rfl (by decide) h10 (rest b inv'))

theorem finishSome {img child s tree owner entry exit joint begin last one final}
    (inv : finishInv s tree owner entry exit joint (some (begin,last)))
    (wire1 : runEpsilon img owner exit joint = some one)
    (wire2 : runEpsilon img one last begin = some final) :
    Within (repeatWorld img child) repeatCode 5 22 s (repeatPost final entry joint) := by
  rcases inv with ⟨held,tr,self,eref,frag,prev,j⟩
  change s 180 = owner at held
  let a := s.set 37 (.nat 1)
  let aa := (a.set 38 (fragVal begin last)).set 40 (.nat exit)
  let b := (aa.set builderOwner one).set 39 unit
  let bb := (b.set 42 (.nat last)).set 43 (.nat begin)
  let c := (bb.set builderOwner final).set 41 unit
  let d := (c.set 5 (fragVal entry joint)).set 0 (fragVal entry joint)
  have h22 : advance (repeatWorld img child) repeatCode[22] s = some (24,a) := by
    simp [advance,repeatCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
      End.next,a,prev,optFrag,repeatWorld,recWorld,tagNumber,truth]
  have hwire1 := callEpsilon (img:=img) (child:=child) aa owner one exit joint
    (by simp [aa,a,Store.set,builderOwner,held]) wire1
  have h24 : advance (repeatWorld img child) repeatCode[24] a = some (25,b) := by
    have hass : assignAll (repeatWorld img child) a repeatCode[24].body = some aa := by
      simp [repeatCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
        aa,a,prev,frag,optFrag,fragVal]
    unfold advance; rw [hass]
    change ((recWorld img child).call "nfa::Builder::epsilon" [s 1,.nat exit,s 36] aa).bind
      (fun (v,t) => some (25,t.set 39 v)) = _
    rw [self,j,hwire1]; rfl
  have hwire2 := callEpsilon (img:=img) (child:=child) bb one final last begin
    (by simp [bb,b,Store.set,builderOwner]) wire2
  have h25 : advance (repeatWorld img child) repeatCode[25] b = some (26,c) := by
    have hass : assignAll (repeatWorld img child) b repeatCode[25].body = some bb := by
      simp [repeatCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
        bb,b,aa,a,fragVal,builderOwner]
    unfold advance; rw [hass]
    change ((recWorld img child).call "nfa::Builder::epsilon" [s 1,.nat last,.nat begin] bb).bind
      (fun (v,t) => some (26,t.set 41 v)) = _
    rw [self,hwire2]; rfl
  have h26 : advance (repeatWorld img child) repeatCode[26] c = some (32,d) := by
    simp [advance,repeatCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
      End.next,d,c,bb,b,aa,a,frag,j,fragVal,builderOwner]
  exact Within.back rfl (by decide) h22 (Within.back rfl (by decide) h24
    (Within.back rfl (by decide) h25 (Within.back rfl (by decide) h26
      (Within.done rfl rfl rfl (by simp [repeatPost,d,c,Store.set,builderOwner])))))

theorem finishNone {img child s tree owner entry exit joint begin last one skip enter leave final}
    (inv : finishInv s tree owner entry exit joint none)
    (built : child owner tree = some (fragVal begin last,one))
    (wire1 : runEpsilon img one exit joint = some skip)
    (wire2 : runEpsilon img skip exit begin = some enter)
    (wire3 : runEpsilon img enter last joint = some leave)
    (wire4 : runEpsilon img leave last begin = some final) :
    Within (repeatWorld img child) repeatCode 8 22 s (repeatPost final entry joint) := by
  rcases inv with ⟨held,tr,self,eref,frag,prev,j⟩
  change s 180 = owner at held
  change s 181 = tree at tr
  let a := s.set 37 (.nat 0)
  let b := (a.set builderOwner one).set 44 (fragVal begin last)
  let bb := b.set 46 (.nat exit)
  let c := (bb.set builderOwner skip).set 45 unit
  let cc := (c.set 48 (.nat exit)).set 49 (.nat begin)
  let d := (cc.set builderOwner enter).set 47 unit
  let dd := d.set 51 (.nat last)
  let e := (dd.set builderOwner leave).set 50 unit
  let ee := (e.set 53 (.nat last)).set 54 (.nat begin)
  let f := (ee.set builderOwner final).set 52 unit
  let g := (f.set 5 (fragVal entry joint)).set 0 (fragVal entry joint)
  have h22 : advance (repeatWorld img child) repeatCode[22] s = some (23,a) := by
    simp [advance,repeatCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
      End.next,a,prev,optFrag,repeatWorld,recWorld,tagNumber,truth]
  have hbuild := callBuild (img:=img) (child:=child) a owner tree (fragVal begin last) one exprRef
    (by simp [a,Store.set,builderOwner,held])
    (by simp [readRef,exprRef,sub,a,Store.set,exprOwner,tr]) built
  have h23 : advance (repeatWorld img child) repeatCode[23] a = some (27,b) := by
    change ((recWorld img child).call "nfa::Builder::build" [s 1,s 2] a).bind
      (fun (v,t) => some (27,t.set 44 v)) = _
    rw [self,eref,hbuild]; rfl
  have hwire1 := callEpsilon (img:=img) (child:=child) bb one skip exit joint
    (by simp [bb,b,Store.set,builderOwner]) wire1
  have h27 : advance (repeatWorld img child) repeatCode[27] b = some (28,c) := by
    have hass : assignAll (repeatWorld img child) b repeatCode[27].body = some bb := by
      simp [repeatCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
        bb,b,a,frag,fragVal,builderOwner]
    unfold advance; rw [hass]
    change ((recWorld img child).call "nfa::Builder::epsilon" [s 1,.nat exit,s 36] bb).bind
      (fun (v,t) => some (28,t.set 45 v)) = _
    rw [self,j,hwire1]; rfl
  have hwire2 := callEpsilon (img:=img) (child:=child) cc skip enter exit begin
    (by simp [cc,c,Store.set,builderOwner]) wire2
  have h28 : advance (repeatWorld img child) repeatCode[28] c = some (29,d) := by
    have hass : assignAll (repeatWorld img child) c repeatCode[28].body = some cc := by
      simp [repeatCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
        cc,c,bb,b,a,frag,fragVal,builderOwner]
    unfold advance; rw [hass]
    change ((recWorld img child).call "nfa::Builder::epsilon" [s 1,.nat exit,.nat begin] cc).bind
      (fun (v,t) => some (29,t.set 47 v)) = _
    rw [self,hwire2]; rfl
  have hwire3 := callEpsilon (img:=img) (child:=child) dd enter leave last joint
    (by simp [dd,d,Store.set,builderOwner]) wire3
  have h29 : advance (repeatWorld img child) repeatCode[29] d = some (30,e) := by
    have hass : assignAll (repeatWorld img child) d repeatCode[29].body = some dd := by
      simp [repeatCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
        dd,d,cc,c,bb,b,a,fragVal,builderOwner]
    unfold advance; rw [hass]
    change ((recWorld img child).call "nfa::Builder::epsilon" [s 1,.nat last,s 36] dd).bind
      (fun (v,t) => some (30,t.set 50 v)) = _
    rw [self,j,hwire3]; rfl
  have hwire4 := callEpsilon (img:=img) (child:=child) ee leave final last begin
    (by simp [ee,e,Store.set,builderOwner]) wire4
  have h30 : advance (repeatWorld img child) repeatCode[30] e = some (31,f) := by
    have hass : assignAll (repeatWorld img child) e repeatCode[30].body = some ee := by
      simp [repeatCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
        ee,e,dd,d,cc,c,bb,b,a,fragVal,builderOwner]
    unfold advance; rw [hass]
    change ((recWorld img child).call "nfa::Builder::epsilon" [s 1,.nat last,.nat begin] ee).bind
      (fun (v,t) => some (31,t.set 52 v)) = _
    rw [self,hwire4]; rfl
  have h31 : advance (repeatWorld img child) repeatCode[31] f = some (32,g) := by
    simp [advance,repeatCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
      End.next,g,f,ee,e,dd,d,cc,c,bb,b,a,frag,j,fragVal,builderOwner]
  exact Within.back rfl (by decide) h22 (Within.back rfl (by decide) h23
    (Within.back rfl (by decide) h27 (Within.back rfl (by decide) h28
      (Within.back rfl (by decide) h29 (Within.back rfl (by decide) h30
        (Within.back rfl (by decide) h31 (Within.done rfl rfl rfl
          (by simp [repeatPost,g,f,Store.set,builderOwner]))))))))

end RegexRel.OneReader.BuilderRecRepeat
