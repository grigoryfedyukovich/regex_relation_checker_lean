import RegexRel.OneReader.BuilderRecConcatLoop
import RegexRel.OneReader.BuilderRecConcatPrefix
namespace RegexRel.OneReader.BuilderRec
open BuilderBuildCapture BuilderBuildLeaf BuilderLeaves
open EscapeLiteral (Within)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem concatFirst {img child s x xs sp owner entry exit one P fuel}
    (inv : concatHeadInv s (x::xs) sp owner)
    (built : child owner x = some (fragVal entry exit,one))
    (rest : ∀ t, concatInv t (x::xs) sp 1 entry exit one →
      Within (recWorld img child) buildCode fuel 23 t P) :
    Within (recWorld img child) buildCode (fuel+4) 18 s P := by
  rcases inv with ⟨held,tree,self,iter,first⟩
  change s 180 = owner at held
  change s 181 = listKind "Concat" (x::xs) sp at tree
  change s 17 = iterVal listRef 1 at iter
  change s 20 = .node "Some" [firstRef] at first
  let a := s.set 22 (.nat 1)
  let aa := a.set 19 firstRef
  let b := (aa.set builderOwner one).set 23 (fragVal entry exit)
  let bb := b.set 25 (iterVal listRef 1)
  let c := bb.set 24 (iterVal listRef 1)
  let d := c.set 26 (iterVal listRef 1)
  have h18 : advance (recWorld img child) buildCode[18] s = some (19,a) := by
    simp [advance,buildCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,
      a,first,recWorld,tagNumber,truth]
  have hbuild := callBuild (img:=img) (child:=child) aa owner x (fragVal entry exit) one firstRef
    (by simp [aa,a,Store.set,builderOwner,held])
    (itemRead aa "Concat" (x::xs) sp (by simp [aa,a,Store.set,exprOwner,tree]) 0 x rfl) built
  have h19 : advance (recWorld img child) buildCode[19] a = some (21,b) := by
    have ha : assignAll (recWorld img child) a buildCode[19].body = some aa := by
      simp [buildCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,aa,a,first]
    unfold advance
    rw [ha]
    change ((recWorld img child).call "nfa::Builder::build" [s 1,firstRef] aa).bind
      (fun (v,t) => some (21,t.set 23 v)) = _
    rw [self,hbuild]; rfl
  have h21 : advance (recWorld img child) buildCode[21] b = some (22,c) := by
    have hi : b 17 = iterVal listRef 1 := by simp [b,aa,a,Store.set,builderOwner,iter]
    have ha : assignAll (recWorld img child) b buildCode[21].body = some bb := by
      simp [buildCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,bb,hi]
    unfold advance
    rw [ha]
    change ((recWorld img child).call "<std::slice::Iter<'_, Expr> as IntoIterator>::into_iter"
      [iterVal listRef 1] bb).bind (fun (v,t) => some (22,t.set 24 v)) = _
    rw [callIntoIter]; rfl
  have h22 : advance (recWorld img child) buildCode[22] c = some (23,d) := rfl
  have inv' : concatInv d (x::xs) sp 1 entry exit one := by
    simp [concatInv,d,c,bb,b,aa,a,Store.set,builderOwner,exprOwner,tree,self]
  exact Within.back rfl (by decide) h18 (Within.back rfl (by decide) h19
    (Within.back rfl (by decide) h21 (Within.back rfl (by decide) h22 (rest d inv'))))

theorem concatEmpty {img child s sp owner result final}
    (inv : concatHeadInv s [] sp owner)
    (built : runEmpty img owner = some (result,final)) :
    Within (recWorld img child) buildCode 3 18 s (concatPost result final) := by
  rcases inv with ⟨held,tree,self,iter,first⟩
  change s 180 = owner at held
  change s 20 = .node "None" [] at first
  let a := s.set 22 (.nat 0)
  let b := (a.set builderOwner final).set 0 result
  have h18 : advance (recWorld img child) buildCode[18] s = some (20,a) := by
    simp [advance,buildCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,
      a,first,recWorld,tagNumber,truth]
  have hempty := callEmpty (img:=img) (child:=child) a owner result final
    (by simp [a,Store.set,builderOwner,held]) built
  have h20 : advance (recWorld img child) buildCode[20] a = some (38,b) := by
    change ((recWorld img child).call "nfa::Builder::empty" [s 1] a).bind
      (fun (v,t) => some (38,t.set 0 v)) = _
    rw [self,hempty]; rfl
  exact Within.back rfl (by decide) h18 (Within.back rfl (by decide) h20
    (Within.done rfl rfl rfl (by simp [concatPost,b,a,builderOwner,Store.set])))

theorem concatWithin {img child owner values sp result final}
    (spec : concatSpec img child owner values = some (result,final)) :
    Within (recWorld img child) buildCode (5*values.length+7) 0
      (buildFrame owner (listKind "Concat" values sp)) (concatPost result final) := by
  cases values with
  | nil =>
    exact concatInit (fun s inv => concatEmpty inv spec)
  | cons x xs =>
    obtain ⟨entry,exit,one,first,tail⟩ := concatSpec_split spec
    rw [show 5*(x::xs).length+7 = (5*xs.length+4)+4+4 by simp; omega]
    exact concatInit (fun s inv => concatFirst inv first
      (fun t inv' => concatLoop xs 1 exit t one (by simp) inv' tail))

/-- Every successful sequential concatenation is realized by the actual
captured build arm, including the empty-list branch. -/
theorem concat_checked {img child owner values sp result final}
    (cap : gate img = true) (spec : concatSpec img child owner values = some (result,final)) :
    ∀ extra, runBody img child (5*values.length+7+extra) owner (listKind "Concat" values sp) =
      some (result,final) := by
  intro extra
  obtain ⟨t,⟨value,owned⟩,run⟩ := concatWithin (sp:=sp) spec
  have body : buildCheck img = true := by
    simp only [gate,Bool.and_eq_true] at cap
    exact cap.1.1.1.1.1
  have ran := run_add_fuel run extra
  unfold runBody
  rw [cap,buildLowered body]
  simp [guard,ran,value,owned]

end RegexRel.OneReader.BuilderRec
