import RegexRel.OneReader.BuilderRecServices
namespace RegexRel.OneReader.BuilderRec
open BuilderBuildCapture BuilderBuildLeaf BuilderLeaves
open EscapeLiteral (Within)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def firstRef : Val := .ref exprOwner [0,0,0]
def firstVal : List Val → Val
  | [] => .node "None" []
  | _::_ => .node "Some" [firstRef]
def firstIdx : List Val → Nat
  | [] => 0
  | _::_ => 1

def concatHeadInv (s : Store) (values : List Val) (sp owner : Val) : Prop :=
  s builderOwner = owner ∧ s exprOwner = listKind "Concat" values sp ∧ s 1 = builderRef ∧
    s 17 = iterVal listRef (firstIdx values) ∧ s 20 = firstVal values

theorem concatInit {img child owner values sp P fuel}
    (rest : ∀ s, concatHeadInv s values sp owner →
      Within (recWorld img child) buildCode fuel 18 s P) :
    Within (recWorld img child) buildCode (fuel+4) 0
      (buildFrame owner (listKind "Concat" values sp)) P := by
  let f := buildFrame owner (listKind "Concat" values sp)
  let a := (f.set 3 (.ref exprOwner [0])).set 4 (.nat 3)
  let aa := a.set 16 listRef
  let b := aa.set 18 listRef
  let c := b.set 17 (iterVal listRef 0)
  let cc := c.set 21 (.ref 17 [])
  let d := (cc.set 17 (iterVal listRef (firstIdx values))).set 20 (firstVal values)
  have h0 : advance (recWorld img child) buildCode[0] f = some (4,a) := rfl
  have hDeref := callDeref (img:=img) (child:=child) aa values listRef
    (listRead aa "Concat" values sp (by simp [aa,a,f,buildFrame,frame,Store.set,builderOwner,exprOwner]))
  have h4 : advance (recWorld img child) buildCode[4] a = some (16,b) := by
    change ((recWorld img child).call "<Vec<Expr> as Deref>::deref" [listRef] aa).bind
      (fun (v,t) => some (16,t.set 18 v)) = _
    rw [hDeref]; rfl
  have hIter := callIter (img:=img) (child:=child) b values listRef
    (listRead b "Concat" values sp (by simp [b,aa,a,f,buildFrame,frame,Store.set,builderOwner,exprOwner]))
    "core::slice::<impl [Expr]>::iter" (Or.inl rfl)
  have h16 : advance (recWorld img child) buildCode[16] b = some (17,c) := by
    change ((recWorld img child).call "core::slice::<impl [Expr]>::iter" [listRef] b).bind
      (fun (v,t) => some (17,t.set 17 v)) = _
    rw [hIter]; rfl
  have h17 : advance (recWorld img child) buildCode[17] c = some (18,d) := by
    cases values with
    | nil =>
      have hnext := callNextNone (img:=img) (child:=child) cc "Concat" [] sp
        (by simp [cc,c,b,aa,a,f,buildFrame,frame,Store.set,builderOwner,exprOwner]) 17 0
        (by rfl) (by decide)
      change ((recWorld img child).call "<std::slice::Iter<'_, Expr> as Iterator>::next"
        [.ref 17 []] cc).bind (fun (v,t) => some (18,t.set 20 v)) = _
      rw [hnext]
      have same : cc.set 17 (iterVal listRef 0) = cc := by
        funext n
        by_cases h : n = 17
        · subst n; rfl
        · simp [Store.set,h]
      change some (18,cc.set 20 (.node "None" [])) = some (18,d)
      simp [d,firstIdx,firstVal,same]
    | cons x xs =>
      have hnext := callNextSome (img:=img) (child:=child) cc "Concat" (x::xs) sp
        (by simp [cc,c,b,aa,a,f,buildFrame,frame,Store.set,builderOwner,exprOwner]) 17 0
        (by rfl) (by simp)
      change ((recWorld img child).call "<std::slice::Iter<'_, Expr> as Iterator>::next"
        [.ref 17 []] cc).bind (fun (v,t) => some (18,t.set 20 v)) = _
      rw [hnext]
      rfl
  have inv : concatHeadInv d values sp owner := by
    simp [concatHeadInv,d,cc,c,b,aa,a,f,buildFrame,frame,Store.set,builderOwner,exprOwner]
  exact Within.back rfl (by decide) h0 (Within.back rfl (by decide) h4
    (Within.back rfl (by decide) h16 (Within.back rfl (by decide) h17 (rest d inv))))

end RegexRel.OneReader.BuilderRec
