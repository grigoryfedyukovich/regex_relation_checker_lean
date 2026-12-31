import RegexRel.OneReader.BuilderRecAltLoop
namespace RegexRel.OneReader.BuilderRec
open BuilderBuildCapture BuilderBuildLeaf BuilderLeaves
open EscapeLiteral (Within)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem altPrefix {img child owner values sp entry exit one two P fuel}
    (state1 : runState img owner = some (.nat entry,one))
    (state2 : runState img one = some (.nat exit,two))
    (rest : ∀ s, altInv s values sp 0 entry exit two →
      Within (recWorld img child) buildCode fuel 32 s P) :
    Within (recWorld img child) buildCode (fuel+5) 0 (buildFrame owner (listKind "Alt" values sp)) P := by
  let f := buildFrame owner (listKind "Alt" values sp)
  let a := (f.set 3 (.ref exprOwner [0])).set 4 (.nat 4)
  let aa := a.set 36 listRef
  let b := (aa.set builderOwner one).set 37 (.nat entry)
  let c := (b.set builderOwner two).set 38 (.nat exit)
  let d := c.set 39 (iterVal listRef 0)
  let e := d.set 40 (iterVal listRef 0)
  have step0 : advance (recWorld img child) buildCode[0] f = some (3,a) := rfl
  have hstate1 := callState (img:=img) (child:=child) aa owner one entry
    (by simp [aa,a,f,buildFrame,frame,Store.set,builderOwner,exprOwner]) state1
  have step3 : advance (recWorld img child) buildCode[3] a = some (29,b) := by
    change ((recWorld img child).call "nfa::Builder::state" [builderRef] aa).bind
      (fun (v,t) => some (29,t.set 37 v)) = _
    rw [hstate1]; rfl
  have hstate2 := callState (img:=img) (child:=child) b one two exit
    (by simp [b,Store.set,builderOwner]) state2
  have step29 : advance (recWorld img child) buildCode[29] b = some (30,c) := by
    change ((recWorld img child).call "nfa::Builder::state" [builderRef] b).bind
      (fun (v,t) => some (30,t.set 38 v)) = _
    rw [hstate2]; rfl
  have hiter := callIter (img:=img) (child:=child) c values listRef
    (listRead c "Alt" values sp (by simp [c,b,aa,a,f,buildFrame,frame,Store.set,builderOwner,exprOwner]))
    "<&Vec<Expr> as IntoIterator>::into_iter" (Or.inr rfl)
  have step30 : advance (recWorld img child) buildCode[30] c = some (31,d) := by
    change ((recWorld img child).call "<&Vec<Expr> as IntoIterator>::into_iter" [listRef] c).bind
      (fun (v,t) => some (31,t.set 39 v)) = _
    rw [hiter]; rfl
  have step31 : advance (recWorld img child) buildCode[31] d = some (32,e) := rfl
  have inv : altInv e values sp 0 entry exit two := by
    simp [altInv,e,d,c,b,aa,a,f,buildFrame,frame,Store.set,builderOwner,exprOwner]
  exact Within.back rfl (by decide) step0 (Within.back rfl (by decide) step3
    (Within.back rfl (by decide) step29 (Within.back rfl (by decide) step30
      (Within.back rfl (by decide) step31 (rest e inv)))))

/-- Every successful sequential alternation spec is realized by the
whole actual pinned Builder::build alt arm, for arbitrary list length. -/
theorem alt_checked {img child owner values sp result final}
    (cap : gate img = true) (spec : altSpec img child owner values = some (result,final)) :
    ∀ extra, runBody img child (5*values.length+9+extra) owner (listKind "Alt" values sp) =
      some (result,final) := by
  obtain ⟨entry,exit,one,two,state1,state2,tail,rfl⟩ := altSpec_split spec
  obtain ⟨t,post,run⟩ := altPrefix (img:=img) (child:=child) (values:=values) (sp:=sp) state1 state2
    (fun s inv => altLoop values 0 s two (by simp) inv tail)
  have body : buildCheck img = true := by
    simp only [gate,Bool.and_eq_true] at cap
    exact cap.1.1.1.1.1
  obtain ⟨value,owner'⟩ := post
  intro extra
  have ran := run_add_fuel run extra
  unfold runBody
  rw [cap,buildLowered body]
  simp [guard,show 5*values.length+4+5+extra = 5*values.length+9+extra from by omega] at ran ⊢
  rw [ran]; simp [value,owner']

end RegexRel.OneReader.BuilderRec
