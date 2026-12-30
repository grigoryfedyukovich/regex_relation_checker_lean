import RegexRel.OneReader.BuilderBuildLeafFacts

namespace RegexRel.OneReader.BuilderBuildLeaf
open BuilderBuildCapture BuilderLeaves BuilderLeavesCode RustNfaArena
open EscapeLiteral (Within)
open Decimal (bound readRef)
open RustNfaBuilderPrimitives (blank)
open RustNfaBuilderAtoms (entryState literalLabel)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem stateCall {img} (ok : stateGate img = true) (s : Store) (arena : Arena)
    (held : s builderOwner = builderVal arena) (fit : arena.length+1 < bound) :
      (world img).call "nfa::Builder::state" [builderRef] s =
      some (.nat arena.length,s.set builderOwner (builderVal (arena++[blank]))) := by
  exact stateService ok s arena held fit

theorem singletonCall {img} (ok : EscapeLiteralCode.singletonCheck img = true)
    (intr : EscapeLiteralCode.intervalNewCheck img = true) (s : Store) (c : Char) :
    (world img).call "CharSet::singleton" [.char c] s =
      some (CharSets.charset (literalLabel (RustDebugChar.ofChar c)).val,s) := by
  change (do let out ← EscapeLiteral.ConstructorWorld.runSingleton img c; return (out,s)) = _
  rw [EscapeLiteral.ConstructorWorld.singleton_exact ok intr]; rfl

theorem cloneCall {img} (ok : EscapeLiteral.Adjacent.charsetCloneGate img = true)
    (s : Store) (r : Val) (xs : List Interval) (read : readRef s r = some (CharSets.charset xs)) :
    (world img).call "<CharSet as Clone>::clone" [r] s =
      some (CharSets.charset xs,s) := by
  change (do let v ← readRef s r
             let (out,_) ← EscapeLiteral.Adjacent.runClone img v
             return (out,s)) = _
  rw [read]; simp [EscapeLiteral.Adjacent.clone_exact ok xs]

theorem transitionFreshCall {img} (ok : transitionGate img = true) (s : Store) (arena : Arena)
    (label : RustAstAdapter.CheckedSet) (held : s builderOwner = builderVal (arena++[blank,blank]))
    (fit : arena.length+2 < bound) :
    (world img).call "nfa::Builder::transition"
      [builderRef,.nat arena.length,.nat (arena.length+1),CharSets.charset label.val] s =
      some (unit,s.set builderOwner (builderVal (arena++[entryState (.label label) (arena.length+1),blank]))) := by
  change (do
    guard (builderOwner = builderOwner)
    let (next,_) ← runTransition img (s builderOwner) arena.length (arena.length+1) (CharSets.charset label.val)
    return (unit,s.set builderOwner next)) = _
  rw [held]
  cases emp : label.val.isEmpty with
  | true =>
    have eq : label.val = [] := List.isEmpty_iff.mp emp
    rw [eq]
    simp [guard,transition_empty_exact ok,entryState,emp]
  | false =>
    have read : readState (arena++[blank,blank]) arena.length = some blank := by simp [readState]
    rw [transition_nonempty_exact ok _ _ _ blank label read emp (by omega) (by decide)]
    simp [guard,entryState,emp,setFresh,blank]

def literalKind (c : Char) : Val := .node "Literal" [.char c]
def charsetKind (label : RustAstAdapter.CheckedSet) : Val := .node "CharSet" [CharSets.charset label.val]

theorem literalBranch_exact {img} (cap : gate img = true) (arena : Arena) (sp : Val) (ch : Char)
    (fit : arena.length+2 < bound) :
    runLeaf img (builderVal arena) (expr (literalKind ch) sp) =
      some (fragVal arena.length (arena.length+1),
        builderVal (arena++[entryState (.label (literalLabel (RustDebugChar.ofChar ch))) (arena.length+1),blank])) := by
  have ready := cap
  simp only [gate,emptyGate,Bool.and_eq_true] at ready
  obtain ⟨⟨⟨⟨⟨body,⟨⟨_,alloc⟩,_⟩⟩,trans⟩,sing⟩,intr⟩,_⟩ := ready
  let label := literalLabel (RustDebugChar.ofChar ch)
  let one := arena++[blank]
  let two := arena++[blank,blank]
  let final := arena++[entryState (.label label) (arena.length+1),blank]
  let f := buildFrame (builderVal arena) (expr (literalKind ch) sp)
  let a := (f.set 3 (.ref exprOwner [0])).set 4 (.nat 1)
  let aa := a.set 5 (.ref exprOwner [0,0])
  let b := (aa.set builderOwner (builderVal one)).set 6 (.nat arena.length)
  let c := (b.set builderOwner (builderVal two)).set 7 (.nat (arena.length+1))
  let cc := c.set 10 (.char ch)
  let d := cc.set 9 (CharSets.charset label.val)
  let e := (d.set builderOwner (builderVal final)).set 8 unit
  have oneLength : one.length = arena.length+1 := by simp [one]
  have twoEq : one++[blank] = two := by simp [one,two,List.append_assoc]
  have step6 := stateCall alloc aa arena (by simp [aa,a,f,buildFrame,frame,exprOwner,builderOwner,Store.set]) (by omega)
  have step8 := stateCall alloc b one (by simp [b,builderOwner,Store.set]) (by omega)
  rw [oneLength,twoEq] at step8
  have step9 := singletonCall sing intr cc ch
  have step10 := transitionFreshCall trans d arena label (by simp [d,cc,c,two,builderOwner,Store.set]) fit
  have ran : Within (world img) buildCode 9 0 f
      (fun t => t 0 = fragVal arena.length (arena.length+1) ∧ t builderOwner = builderVal final) := by
    refine Within.back (next := 6) (t := a) rfl (by decide) rfl ?_
    refine Within.back (next := 8) (t := b) rfl (by decide) ?_ ?_
    · change ((world img).call "nfa::Builder::state" [builderRef] aa).bind
        (fun (v,t) => some (8,t.set 6 v)) = some (8,b)
      rw [step6]; rfl
    · refine Within.back (next := 9) (t := c) rfl (by decide) ?_ ?_
      · change ((world img).call "nfa::Builder::state" [builderRef] b).bind
          (fun (v,t) => some (9,t.set 7 v)) = some (9,c)
        rw [step8]; rfl
      · refine Within.back (next := 10) (t := d) rfl (by decide) ?_ ?_
        · change ((world img).call "CharSet::singleton" [.char ch] cc).bind
            (fun (v,t) => some (10,t.set 9 v)) = some (10,d)
          rw [step9]; rfl
        · refine Within.back (next := 11) (t := e) rfl (by decide) ?_ ?_
          · change ((world img).call "nfa::Builder::transition" [builderRef,.nat arena.length,.nat (arena.length+1),CharSets.charset label.val] d).bind
              (fun (v,t) => some (11,t.set 8 v)) = some (11,e)
            rw [step10]; rfl
          · refine Within.back rfl (by decide) rfl ?_
            exact Within.done rfl rfl rfl (by simp [e,d,cc,c,b,builderOwner,Store.set,fragVal,local_])
  obtain ⟨t,⟨value,owner⟩,ran⟩ := ran
  unfold runLeaf
  rw [cap,buildLowered body]
  simp [guard,ran,f,value,owner,final,label]

end RegexRel.OneReader.BuilderBuildLeaf
