import RegexRel.OneReader.BuilderRecRepeatWorld

namespace RegexRel.OneReader.BuilderRecRepeat
open BuilderRec BuilderBuildLeaf BuilderLeaves BuilderRecRepeatCapture
open EscapeLiteral (Within)
open Decimal (bound readRef)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def reqInv (s : Store) (tree owner : Val) (lo : Nat) (hi : Option Nat)
    (i entry exit : Nat) (last : Option (Nat × Nat)) : Prop :=
  s builderOwner = owner ∧ s exprOwner = tree ∧ s 1 = builderRef ∧ s 2 = exprRef ∧
  s 3 = .nat lo ∧ s 4 = optWord hi ∧ s 5 = fragVal entry exit ∧
  s 6 = optFrag last ∧ s 9 = range i lo

theorem rangeNextSome {img child} (s : Store) (local_ i hi : Nat)
    (held : s local_ = range i hi) (before : i < hi) (fit : hi < bound) :
    (repeatWorld img child).call "<std::ops::Range<usize> as Iterator>::next" [.ref local_ []] s =
      some (.node "Some" [.nat i],s.set local_ (range (i+1) hi)) := by
  have low : i < bound := by omega
  simp [repeatWorld,readRef,sub,held,range,guard,low,fit,before,put]

theorem rangeNextNone {img child} (s : Store) (local_ hi : Nat)
    (held : s local_ = range hi hi) (fit : hi < bound) :
    (repeatWorld img child).call "<std::ops::Range<usize> as Iterator>::next" [.ref local_ []] s =
      some (.node "None" [],s) := by
  simp [repeatWorld,readRef,sub,held,range,guard,fit]

theorem requiredDone {img child s tree owner lo hi entry exit last fuel P}
    (inv : reqInv s tree owner lo hi lo entry exit last) (fit : lo < bound)
    (rest : ∀ t, reqInv t tree owner lo hi lo entry exit last →
      Within (repeatWorld img child) repeatCode fuel 7 t P) :
    Within (repeatWorld img child) repeatCode (fuel+2) 3 s P := by
  rcases inv with ⟨held,tr,self,eref,minv,maxv,frag,prev,iter⟩
  change s 180 = owner at held
  change s 181 = tree at tr
  let a := s.set 11 (.ref 9 [])
  let b := a.set 10 (.node "None" [])
  let c := b.set 12 (.nat 0)
  have hcall := rangeNextNone (img:=img) (child:=child) a 9 lo (by simp [a,Store.set,iter]) fit
  have h3 : advance (repeatWorld img child) repeatCode[3] s = some (4,b) := by
    change ((repeatWorld img child).call "<std::ops::Range<usize> as Iterator>::next" [.ref 9 []] a).bind
      (fun (v,t) => some (4,t.set 10 v)) = _
    rw [hcall]; rfl
  have h4 : advance (repeatWorld img child) repeatCode[4] b = some (7,c) := rfl
  have inv' : reqInv c tree owner lo hi lo entry exit last := by
    simp [reqInv,c,b,a,Store.set,builderOwner,exprOwner,held,tr,self,eref,minv,maxv,frag,prev,iter]
  exact Within.back rfl (by decide) h3 (Within.back rfl (by decide) h4 (rest c inv'))

theorem requiredStep {img child s tree owner lo hi i entry exit last begin final after linked fuel P}
    (inv : reqInv s tree owner lo hi i entry exit last) (before : i < lo) (fit : lo < bound)
    (built : child owner tree = some (fragVal begin final,after))
    (wired : runEpsilon img after exit begin = some linked)
    (rest : ∀ t, reqInv t tree linked lo hi (i+1) entry final (some (begin,final)) →
      Within (repeatWorld img child) repeatCode fuel 3 t P) :
    Within (repeatWorld img child) repeatCode (fuel+5) 3 s P := by
  rcases inv with ⟨held,tr,self,eref,minv,maxv,frag,prev,iter⟩
  change s 180 = owner at held
  change s 181 = tree at tr
  let a := s.set 11 (.ref 9 [])
  let b := (a.set 9 (range (i+1) lo)).set 10 (.node "Some" [.nat i])
  let c := b.set 12 (.nat 1)
  let d := (c.set builderOwner after).set 13 (fragVal begin final)
  let dd := (d.set 15 (.nat exit)).set 16 (.nat begin)
  let e := (dd.set builderOwner linked).set 14 unit
  let f := (((e.set 17 (.nat final)).set 5 (fragVal entry final)).set 18 (optFrag (some (begin,final)))).set 6 (optFrag (some (begin,final)))
  have hcall := rangeNextSome (img:=img) (child:=child) a 9 i lo (by simp [a,Store.set,iter]) before fit
  have h3 : advance (repeatWorld img child) repeatCode[3] s = some (4,b) := by
    change ((repeatWorld img child).call "<std::ops::Range<usize> as Iterator>::next" [.ref 9 []] a).bind
      (fun (v,t) => some (4,t.set 10 v)) = _
    rw [hcall]; rfl
  have h4 : advance (repeatWorld img child) repeatCode[4] b = some (6,c) := rfl
  have hbuild := callBuild (img:=img) (child:=child) c owner tree (fragVal begin final) after exprRef
    (by simp [c,b,a,Store.set,builderOwner,held])
    (by simp [readRef,exprRef,sub,c,b,a,Store.set,exprOwner,tr]) built
  have h6 : advance (repeatWorld img child) repeatCode[6] c = some (8,d) := by
    change ((recWorld img child).call "nfa::Builder::build" [s 1,s 2] c).bind
      (fun (v,t) => some (8,t.set 13 v)) = _
    rw [self,eref,hbuild]; rfl
  have heps := callEpsilon (img:=img) (child:=child) dd after linked exit begin
    (by simp [dd,d,Store.set,builderOwner]) wired
  have h8 : advance (repeatWorld img child) repeatCode[8] d = some (9,e) := by
    have hassign : assignAll (repeatWorld img child) d repeatCode[8].body = some dd := by
      simp [repeatCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
        dd,d,c,b,a,frag,fragVal,builderOwner]
    unfold advance
    rw [hassign]
    change ((recWorld img child).call "nfa::Builder::epsilon" [s 1,.nat exit,.nat begin] dd).bind
      (fun (v,t) => some (9,t.set 14 v)) = _
    rw [self,heps]; rfl
  have h9 : advance (repeatWorld img child) repeatCode[9] e = some (3,f) := by
    simp [advance,repeatCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
      End.next,f,e,dd,d,c,b,a,frag,fragVal,optFrag,builderOwner]
  have inv' : reqInv f tree linked lo hi (i+1) entry final (some (begin,final)) := by
    simp [reqInv,f,e,dd,d,c,b,a,Store.set,builderOwner,exprOwner,tr,self,eref,minv,maxv]
  exact Within.back rfl (by decide) h3 (Within.back rfl (by decide) h4
    (Within.back rfl (by decide) h6 (Within.back rfl (by decide) h8
      (Within.back rfl (by decide) h9 (rest f inv')))))

end RegexRel.OneReader.BuilderRecRepeat
