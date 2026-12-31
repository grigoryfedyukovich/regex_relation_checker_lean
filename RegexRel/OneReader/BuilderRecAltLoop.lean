import RegexRel.OneReader.BuilderRecServices

namespace RegexRel.OneReader.BuilderRec
open BuilderBuildCapture BuilderBuildLeaf BuilderLeaves
open EscapeLiteral (Within)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- Live owner, cursor and shared fragment locals at bb32 of 52317. -/
def altInv (s : Store) (values : List Val) (sp : Val) (i entry exit : Nat) (owner : Val) : Prop :=
  s builderOwner = owner ∧ s exprOwner = listKind "Alt" values sp ∧ s 1 = builderRef ∧
  s 40 = iterVal listRef i ∧ s 37 = .nat entry ∧ s 38 = .nat exit

def altPost (entry exit : Nat) (final : Val) (t : Store) : Prop :=
  t 0 = fragVal entry exit ∧ t builderOwner = final

theorem altDone {img child s values sp i entry exit owner}
    (inv : altInv s values sp i entry exit owner) (after : values.length ≤ i) :
    Within (recWorld img child) buildCode 4 32 s (altPost entry exit owner) := by
  rcases inv with ⟨held,tree,self,iter,ent,ex⟩
  change s 180 = owner at held
  change s 181 = listKind "Alt" values sp at tree
  let a := s.set 42 (.ref 40 [])
  let b := a.set 41 (.node "None" [])
  let c := b.set 43 (.nat 0)
  let d := c.set 0 (fragVal entry exit)
  have hcall := callNextNone (img:=img) (child:=child) a "Alt" values sp
    (by simp [a,Store.set,exprOwner,tree]) 40 i (by simp [a,Store.set,iter]) after
  have h32 : advance (recWorld img child) buildCode[32] s = some (33,b) := by
    change ((recWorld img child).call "<std::slice::Iter<'_, Expr> as Iterator>::next" [.ref 40 []] a).bind
      (fun (v,t) => some (33,t.set 41 v)) = _
    rw [hcall]; rfl
  have h33 : advance (recWorld img child) buildCode[33] b = some (35,c) := rfl
  have h35 : advance (recWorld img child) buildCode[35] c = some (38,d) := by
    simp [advance,buildCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,
      c,b,a,d,ent,ex,fragVal]
  refine Within.back rfl (by decide) h32 (Within.back rfl (by decide) h33
    (Within.back rfl (by decide) h35 ?_))
  exact Within.done rfl rfl rfl (by simp [altPost,d,c,b,a,held,builderOwner,Store.set])

theorem altStep {img child s values sp i entry exit owner x begin last after enter leave P fuel}
    (inv : altInv s values sp i entry exit owner)
    (item : values[i]? = some x)
    (built : child owner x = some (fragVal begin last,after))
    (wired1 : runEpsilon img after entry begin = some enter)
    (wired2 : runEpsilon img enter last exit = some leave)
    (next : ∀ t, altInv t values sp (i+1) entry exit leave →
      Within (recWorld img child) buildCode fuel 32 t P) :
    Within (recWorld img child) buildCode (fuel+5) 32 s P := by
  rcases inv with ⟨held,tree,self,iter,ent,ex⟩
  change s 180 = owner at held
  change s 181 = listKind "Alt" values sp at tree
  let r := Val.ref exprOwner ([0,0]++[i])
  let a := s.set 42 (.ref 40 [])
  let b := (a.set 40 (iterVal listRef (i+1))).set 41 (.node "Some" [r])
  let c := b.set 43 (.nat 1)
  let cc := c.set 44 r
  let d := (cc.set builderOwner after).set 45 (fragVal begin last)
  let dd := d.set 47 (.nat begin)
  let e := (dd.set builderOwner enter).set 46 unit
  let ee := e.set 49 (.nat last)
  let f := (ee.set builderOwner leave).set 48 unit
  have before : i < values.length := (List.getElem?_eq_some_iff.mp item).1
  have hcall := callNextSome (img:=img) (child:=child) a "Alt" values sp
    (by simp [a,Store.set,exprOwner,tree]) 40 i (by simp [a,Store.set,iter]) before
  have h32 : advance (recWorld img child) buildCode[32] s = some (33,b) := by
    change ((recWorld img child).call "<std::slice::Iter<'_, Expr> as Iterator>::next" [.ref 40 []] a).bind
      (fun (v,t) => some (33,t.set 41 v)) = _
    rw [hcall]; rfl
  have h33 : advance (recWorld img child) buildCode[33] b = some (34,c) := rfl
  have hbuild := callBuild (img:=img) (child:=child) cc owner x (fragVal begin last) after r
    (by simp [cc,c,b,a,Store.set,builderOwner,held])
    (itemRead cc "Alt" values sp (by simp [cc,c,b,a,Store.set,exprOwner,tree]) i x item) built
  have h34 : advance (recWorld img child) buildCode[34] c = some (36,d) := by
    change ((recWorld img child).call "nfa::Builder::build" [s 1,r] cc).bind
      (fun (v,t) => some (36,t.set 45 v)) = _
    rw [self,hbuild]; rfl
  have heps1 := callEpsilon (img:=img) (child:=child) dd after enter entry begin
    (by simp [dd,d,builderOwner,Store.set]) wired1
  have h36 : advance (recWorld img child) buildCode[36] d = some (37,e) := by
    change ((recWorld img child).call "nfa::Builder::epsilon" [s 1,s 37,.nat begin] dd).bind
      (fun (v,t) => some (37,t.set 46 v)) = _
    rw [self,ent,heps1]; rfl
  have heps2 := callEpsilon (img:=img) (child:=child) ee enter leave last exit
    (by simp [ee,e,builderOwner,Store.set]) wired2
  have h37 : advance (recWorld img child) buildCode[37] e = some (32,f) := by
    change ((recWorld img child).call "nfa::Builder::epsilon" [s 1,.nat last,s 38] ee).bind
      (fun (v,t) => some (32,t.set 48 v)) = _
    rw [self,ex,heps2]; rfl
  have inv' : altInv f values sp (i+1) entry exit leave := by
    simp [altInv,f,ee,e,dd,d,cc,c,b,a,builderOwner,exprOwner,Store.set,tree,self,ent,ex]
  exact Within.back rfl (by decide) h32 (Within.back rfl (by decide) h33
    (Within.back rfl (by decide) h34 (Within.back rfl (by decide) h36
      (Within.back rfl (by decide) h37 (next f inv')))))

/-- Arbitrarily long alternation loop, with every actual first-party child
result supplied separately by the child interpreter. All writes use the
compiled epsilon service, and traversal order follows the selected path. -/
theorem altLoop {img child values sp entry exit final}
    (remaining : List Val) (i : Nat) (s : Store) (owner : Val)
    (shape : values.drop i = remaining) (inv : altInv s values sp i entry exit owner)
    (spec : altTail img child entry exit owner remaining = some final) :
    Within (recWorld img child) buildCode (5*remaining.length+4) 32 s (altPost entry exit final) := by
  induction remaining generalizing i s owner with
  | nil =>
    have len := congrArg List.length shape
    simp only [List.length_drop,List.length_nil] at len
    have eq : final = owner := by simpa [altTail] using spec.symm
    subst final
    simpa using (altDone (img:=img) (child:=child) inv (by omega))
  | cons x xs ih =>
    have item : values[i]? = some x := by
      have h := congrArg (fun l : List Val => l[0]?) shape
      simpa [List.getElem?_drop] using h
    have tailShape : values.drop (i+1) = xs := by
      have h := congrArg (List.drop 1) shape
      simpa [List.drop_drop,Nat.add_comm] using h
    obtain ⟨begin,last,after,enter,leave,built,wired1,wired2,tailSpec⟩ := altTail_split spec
    rw [show 5*(x::xs).length+4 = (5*xs.length+4)+5 by simp; omega]
    apply altStep inv item built wired1 wired2
    intro t nextInv
    exact ih (i+1) t leave tailShape nextInv tailSpec

end RegexRel.OneReader.BuilderRec
