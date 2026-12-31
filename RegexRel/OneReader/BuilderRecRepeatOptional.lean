import RegexRel.OneReader.BuilderRecRepeatRequired

namespace RegexRel.OneReader.BuilderRecRepeat
open BuilderRec BuilderBuildLeaf BuilderLeaves BuilderRecRepeatCapture
open EscapeLiteral (Within)
open Decimal (bound readRef)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def optInv (s : Store) (tree owner : Val) (lo hi i entry exit : Nat) : Prop :=
  s builderOwner = owner ∧ s exprOwner = tree ∧ s 1 = builderRef ∧ s 2 = exprRef ∧
  s 3 = .nat lo ∧ s 4 = optWord (some hi) ∧ s 5 = fragVal entry exit ∧ s 23 = range i hi

def repeatPost (owner : Val) (entry exit : Nat) (s : Store) : Prop :=
  s 0 = fragVal entry exit ∧ s builderOwner = owner

theorem optionalDone {img child s tree owner lo hi entry exit}
    (inv : optInv s tree owner lo hi hi entry exit) (fit : hi < bound) :
    Within (repeatWorld img child) repeatCode 4 13 s (repeatPost owner entry exit) := by
  rcases inv with ⟨held,tr,self,eref,minv,maxv,frag,iter⟩
  change s 180 = owner at held
  change s 181 = tree at tr
  let a := s.set 25 (.ref 23 [])
  let b := a.set 24 (.node "None" [])
  let c := b.set 26 (.nat 0)
  let d := c.set 0 (fragVal entry exit)
  have hcall := rangeNextNone (img:=img) (child:=child) a 23 hi (by simp [a,Store.set,iter]) fit
  have h13 : advance (repeatWorld img child) repeatCode[13] s = some (14,b) := by
    change ((repeatWorld img child).call "<std::ops::Range<usize> as Iterator>::next" [.ref 23 []] a).bind
      (fun (v,t) => some (14,t.set 24 v)) = _
    rw [hcall]; rfl
  have h14 : advance (repeatWorld img child) repeatCode[14] b = some (16,c) := rfl
  have h16 : advance (repeatWorld img child) repeatCode[16] c = some (32,d) := by
    simp [advance,repeatCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      Store.set,End.next,d,c,b,a,frag]
  exact Within.back rfl (by decide) h13 (Within.back rfl (by decide) h14
    (Within.back rfl (by decide) h16 (Within.done rfl rfl rfl
      (by simp [repeatPost,d,c,b,a,Store.set,builderOwner,held]))))

theorem optionalStep {img child s tree owner lo hi i entry exit joint one begin last two skip enter linked fuel P}
    (inv : optInv s tree owner lo hi i entry exit) (before : i < hi) (fit : hi < bound)
    (allocated : runState img owner = some (.nat joint,one))
    (built : child one tree = some (fragVal begin last,two))
    (wire1 : runEpsilon img two exit joint = some skip)
    (wire2 : runEpsilon img skip exit begin = some enter)
    (wire3 : runEpsilon img enter last joint = some linked)
    (rest : ∀ t, optInv t tree linked lo hi (i+1) entry joint →
      Within (repeatWorld img child) repeatCode fuel 13 t P) :
    Within (repeatWorld img child) repeatCode (fuel+8) 13 s P := by
  rcases inv with ⟨held,tr,self,eref,minv,maxv,frag,iter⟩
  change s 180 = owner at held
  change s 181 = tree at tr
  let a := s.set 25 (.ref 23 [])
  let b := (a.set 23 (range (i+1) hi)).set 24 (.node "Some" [.nat i])
  let c := b.set 26 (.nat 1)
  let d := (c.set builderOwner one).set 27 (.nat joint)
  let e := (d.set builderOwner two).set 28 (fragVal begin last)
  let ee := e.set 30 (.nat exit)
  let f := (ee.set builderOwner skip).set 29 unit
  let ff := (f.set 32 (.nat exit)).set 33 (.nat begin)
  let g := (ff.set builderOwner enter).set 31 unit
  let gg := g.set 35 (.nat last)
  let h := (gg.set builderOwner linked).set 34 unit
  let hh := h.set 5 (fragVal entry joint)
  have hcall := rangeNextSome (img:=img) (child:=child) a 23 i hi (by simp [a,Store.set,iter]) before fit
  have h13 : advance (repeatWorld img child) repeatCode[13] s = some (14,b) := by
    change ((repeatWorld img child).call "<std::ops::Range<usize> as Iterator>::next" [.ref 23 []] a).bind
      (fun (v,t) => some (14,t.set 24 v)) = _
    rw [hcall]; rfl
  have h14 : advance (repeatWorld img child) repeatCode[14] b = some (15,c) := rfl
  have hstate := callState (img:=img) (child:=child) c owner one joint
    (by simp [c,b,a,Store.set,builderOwner,held]) allocated
  have h15 : advance (repeatWorld img child) repeatCode[15] c = some (17,d) := by
    change ((recWorld img child).call "nfa::Builder::state" [s 1] c).bind
      (fun (v,t) => some (17,t.set 27 v)) = _
    rw [self,hstate]; rfl
  have hbuild := callBuild (img:=img) (child:=child) d one tree (fragVal begin last) two exprRef
    (by simp [d,c,b,a,Store.set,builderOwner])
    (by simp [readRef,exprRef,sub,d,c,b,a,Store.set,builderOwner,exprOwner,tr]) built
  have h17 : advance (repeatWorld img child) repeatCode[17] d = some (18,e) := by
    change ((recWorld img child).call "nfa::Builder::build" [s 1,s 2] d).bind
      (fun (v,t) => some (18,t.set 28 v)) = _
    rw [self,eref,hbuild]; rfl
  have hwire1 := callEpsilon (img:=img) (child:=child) ee two skip exit joint
    (by simp [ee,e,Store.set,builderOwner]) wire1
  have h18 : advance (repeatWorld img child) repeatCode[18] e = some (19,f) := by
    have hassign : assignAll (repeatWorld img child) e repeatCode[18].body = some ee := by
      simp [repeatCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
        ee,e,d,c,b,a,frag,fragVal,builderOwner]
    unfold advance; rw [hassign]
    change ((recWorld img child).call "nfa::Builder::epsilon" [s 1,.nat exit,.nat joint] ee).bind
      (fun (v,t) => some (19,t.set 29 v)) = _
    rw [self,hwire1]; rfl
  have hwire2 := callEpsilon (img:=img) (child:=child) ff skip enter exit begin
    (by simp [ff,f,Store.set,builderOwner]) wire2
  have h19 : advance (repeatWorld img child) repeatCode[19] f = some (20,g) := by
    have hassign : assignAll (repeatWorld img child) f repeatCode[19].body = some ff := by
      simp [repeatCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
        ff,f,ee,e,d,c,b,a,frag,fragVal,builderOwner]
    unfold advance; rw [hassign]
    change ((recWorld img child).call "nfa::Builder::epsilon" [s 1,.nat exit,.nat begin] ff).bind
      (fun (v,t) => some (20,t.set 31 v)) = _
    rw [self,hwire2]; rfl
  have hwire3 := callEpsilon (img:=img) (child:=child) gg enter linked last joint
    (by simp [gg,g,Store.set,builderOwner]) wire3
  have h20 : advance (repeatWorld img child) repeatCode[20] g = some (21,h) := by
    have hassign : assignAll (repeatWorld img child) g repeatCode[20].body = some gg := by
      simp [repeatCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
        gg,g,ff,f,ee,e,d,c,b,a,frag,fragVal,builderOwner]
    unfold advance; rw [hassign]
    change ((recWorld img child).call "nfa::Builder::epsilon" [s 1,.nat last,.nat joint] gg).bind
      (fun (v,t) => some (21,t.set 34 v)) = _
    rw [self,hwire3]; rfl
  have h21 : advance (repeatWorld img child) repeatCode[21] h = some (13,hh) := by
    simp [advance,repeatCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
      End.next,hh,h,gg,g,ff,f,ee,e,d,c,b,a,frag,fragVal,builderOwner]
  have inv' : optInv hh tree linked lo hi (i+1) entry joint := by
    simp [optInv,hh,h,gg,g,ff,f,ee,e,d,c,b,a,Store.set,builderOwner,exprOwner,tr,self,eref,minv,maxv]
  exact Within.back rfl (by decide) h13 (Within.back rfl (by decide) h14
    (Within.back rfl (by decide) h15 (Within.back rfl (by decide) h17
      (Within.back rfl (by decide) h18 (Within.back rfl (by decide) h19
        (Within.back rfl (by decide) h20 (Within.back rfl (by decide) h21 (rest hh inv'))))))))

end RegexRel.OneReader.BuilderRecRepeat
