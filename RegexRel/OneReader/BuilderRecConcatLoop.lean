import RegexRel.OneReader.BuilderRecConcatServices
namespace RegexRel.OneReader.BuilderRec
open BuilderBuildCapture BuilderBuildLeaf BuilderLeaves
open EscapeLiteral (Within)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- Live owner, iterator and accumulated fragment at bb23. -/
def concatInv (s : Store) (values : List Val) (sp : Val) (i entry exit : Nat) (owner : Val) : Prop :=
  s builderOwner = owner ∧ s exprOwner = listKind "Concat" values sp ∧ s 1 = builderRef ∧
  s 26 = iterVal listRef i ∧ s 23 = fragVal entry exit

def concatPost (result final : Val) (t : Store) : Prop :=
  t 0 = result ∧ t builderOwner = final

theorem concatDone {img child s values sp i entry exit owner}
    (inv : concatInv s values sp i entry exit owner) (after : values.length ≤ i) :
    Within (recWorld img child) buildCode 4 23 s (concatPost (fragVal entry exit) owner) := by
  rcases inv with ⟨held,tree,self,iter,frag⟩
  change s 180 = owner at held
  change s 181 = listKind "Concat" values sp at tree
  let a := s.set 28 (.ref 26 [])
  let b := a.set 27 (.node "None" [])
  let c := b.set 29 (.nat 0)
  let d := c.set 0 (fragVal entry exit)
  have hcall := callNextNone (img:=img) (child:=child) a "Concat" values sp
    (by simp [a,Store.set,exprOwner,tree]) 26 i (by simp [a,Store.set,iter]) after
  have h23 : advance (recWorld img child) buildCode[23] s = some (24,b) := by
    change ((recWorld img child).call "<std::slice::Iter<'_, Expr> as Iterator>::next" [.ref 26 []] a).bind
      (fun (v,t) => some (24,t.set 27 v)) = _
    rw [hcall]; rfl
  have h24 : advance (recWorld img child) buildCode[24] b = some (26,c) := rfl
  have h26 : advance (recWorld img child) buildCode[26] c = some (38,d) := by
    simp [advance,buildCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,
      c,b,a,d,frag]
  refine Within.back rfl (by decide) h23 (Within.back rfl (by decide) h24
    (Within.back rfl (by decide) h26 ?_))
  exact Within.done rfl rfl rfl (by simp [concatPost,d,c,b,a,held,builderOwner,Store.set])

theorem concatStep {img child s values sp i entry exit owner x begin last after linked P fuel}
    (inv : concatInv s values sp i entry exit owner)
    (item : values[i]? = some x)
    (built : child owner x = some (fragVal begin last,after))
    (wired : runEpsilon img after exit begin = some linked)
    (next : ∀ t, concatInv t values sp (i+1) entry last linked →
      Within (recWorld img child) buildCode fuel 23 t P) :
    Within (recWorld img child) buildCode (fuel+5) 23 s P := by
  rcases inv with ⟨held,tree,self,iter,frag⟩
  change s 180 = owner at held
  change s 181 = listKind "Concat" values sp at tree
  let r := Val.ref exprOwner ([0,0]++[i])
  let a := s.set 28 (.ref 26 [])
  let b := (a.set 26 (iterVal listRef (i+1))).set 27 (.node "Some" [r])
  let c := b.set 29 (.nat 1)
  let cc := c.set 30 r
  let d := (cc.set builderOwner after).set 31 (fragVal begin last)
  let dd := (d.set 33 (.nat exit)).set 34 (.nat begin)
  let e := (dd.set builderOwner linked).set 32 unit
  let f := (e.set 35 (.nat last)).set 23 (fragVal entry last)
  have before : i < values.length := (List.getElem?_eq_some_iff.mp item).1
  have hcall := callNextSome (img:=img) (child:=child) a "Concat" values sp
    (by simp [a,Store.set,exprOwner,tree]) 26 i (by simp [a,Store.set,iter]) before
  have h23 : advance (recWorld img child) buildCode[23] s = some (24,b) := by
    change ((recWorld img child).call "<std::slice::Iter<'_, Expr> as Iterator>::next" [.ref 26 []] a).bind
      (fun (v,t) => some (24,t.set 27 v)) = _
    rw [hcall]; rfl
  have h24 : advance (recWorld img child) buildCode[24] b = some (25,c) := rfl
  have hbuild := callBuild (img:=img) (child:=child) cc owner x (fragVal begin last) after r
    (by simp [cc,c,b,a,Store.set,builderOwner,held])
    (itemRead cc "Concat" values sp (by simp [cc,c,b,a,Store.set,exprOwner,tree]) i x item) built
  have h25 : advance (recWorld img child) buildCode[25] c = some (27,d) := by
    change ((recWorld img child).call "nfa::Builder::build" [s 1,r] cc).bind
      (fun (v,t) => some (27,t.set 31 v)) = _
    rw [self,hbuild]; rfl
  have heps := callEpsilon (img:=img) (child:=child) dd after linked exit begin
    (by simp [dd,d,builderOwner,Store.set]) wired
  have h27 : advance (recWorld img child) buildCode[27] d = some (28,e) := by
    have hfrag : d 23 = fragVal entry exit := by simp [d,cc,c,b,a,Store.set,builderOwner,frag]
    have hbegin : d 31 = fragVal begin last := rfl
    have hself : d 1 = builderRef := by simp [d,cc,c,b,a,Store.set,builderOwner,self]
    have ha : assignAll (recWorld img child) d buildCode[27].body = some dd := by
      simp [buildCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,dd,
        hfrag,hbegin,fragVal]
    unfold advance
    rw [ha]
    change ((recWorld img child).call "nfa::Builder::epsilon" [d 1,.nat exit,.nat begin] dd).bind
      (fun (v,t) => some (28,t.set 32 v)) = _
    rw [hself,heps]; rfl
  have h28 : advance (recWorld img child) buildCode[28] e = some (23,f) := by
    simp [advance,buildCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,
      f,e,dd,d,cc,c,b,a,builderOwner,frag,fragVal]
  have inv' : concatInv f values sp (i+1) entry last linked := by
    simp [concatInv,f,e,dd,d,cc,c,b,a,builderOwner,exprOwner,Store.set,tree,self]
  exact Within.back rfl (by decide) h23 (Within.back rfl (by decide) h24
    (Within.back rfl (by decide) h25 (Within.back rfl (by decide) h27
      (Within.back rfl (by decide) h28 (next f inv')))))

theorem concatLoop {img child values sp entry result final}
    (remaining : List Val) (i exit : Nat) (s : Store) (owner : Val)
    (shape : values.drop i = remaining) (inv : concatInv s values sp i entry exit owner)
    (spec : concatTail img child entry exit owner remaining = some (result,final)) :
    Within (recWorld img child) buildCode (5*remaining.length+4) 23 s (concatPost result final) := by
  induction remaining generalizing i exit s owner with
  | nil =>
    have len := congrArg List.length shape
    simp only [List.length_drop,List.length_nil] at len
    simp only [concatTail,Option.some.injEq,Prod.mk.injEq] at spec
    obtain ⟨rfl,rfl⟩ := spec.symm
    simpa using (concatDone (img:=img) (child:=child) inv (by omega))
  | cons x xs ih =>
    have item : values[i]? = some x := by
      have h := congrArg (fun l : List Val => l[0]?) shape
      simpa [List.getElem?_drop] using h
    have tailShape : values.drop (i+1) = xs := by
      have h := congrArg (List.drop 1) shape
      simpa [List.drop_drop,Nat.add_comm] using h
    obtain ⟨begin,last,after,linked,built,wired,tailSpec⟩ := concatTail_split spec
    rw [show 5*(x::xs).length+4 = (5*xs.length+4)+5 by simp; omega]
    apply concatStep inv item built wired
    intro t nextInv
    exact ih (i+1) last t linked tailShape nextInv tailSpec

end RegexRel.OneReader.BuilderRec
