import RegexRel.OneReader.BuilderRecWorld

/-! Leaf arms under the actual recursive-call dispatcher. No recursive call
is reached on these paths. Their block and allocation proofs are kept the same
as the leaf implementation, with the expanded world and arbitrary excess fuel. -/
namespace RegexRel.OneReader.BuilderRec
open BuilderBuildLeaf BuilderBuildCapture BuilderLeaves BuilderLeavesCode RustNfaArena
open EscapeLiteral (Within)
open Decimal (bound readRef)
open RustNfaBuilderPrimitives (blank)
open RustNfaBuilderAtoms (entryState literalLabel)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem epsilonBranch_exact {img} (child : Child) (extra : Nat) (cap : gate img = true) (arena : Arena) (sp : Val) (kind : String)
    (tag : kind = "Empty" ∨ kind = "AnchorStart" ∨ kind = "AnchorEnd")
    (fit : arena.length+2 < bound) :
    runBody img child (9+extra) (builderVal arena) (expr (.node kind []) sp) =
      some (fragVal arena.length (arena.length+1),
        builderVal (arena++[⟨[arena.length+1],[]⟩,RustNfaBuilderPrimitives.blank])) := by
  have ready := cap
  simp only [gate,Bool.and_eq_true] at ready
  obtain ⟨⟨⟨⟨⟨body,empty⟩,_⟩,_⟩,_⟩,_⟩ := ready
  let f := buildFrame (builderVal arena) (expr (.node kind []) sp)
  let a := (f.set 3 (.ref exprOwner [0])).set 4 (.nat (kindTag kind))
  let final := arena++[⟨[arena.length+1],[]⟩,RustNfaBuilderPrimitives.blank]
  let b := (a.set builderOwner (builderVal final)).set 0 (fragVal arena.length (arena.length+1))
  have step0 : advance (recWorld img child) buildCode[0] f = some (7,a) := by
    rcases tag with rfl|rfl|rfl <;> rfl
  have step7 := emptyService empty a arena (by simp [a,f,buildFrame,frame,exprOwner,builderOwner,Store.set]) fit
  have ran : Within (recWorld img child) buildCode 9 0 f
      (fun t => t 0 = fragVal arena.length (arena.length+1) ∧ t builderOwner = builderVal final) := by
    refine Within.back (next := 7) (t := a) rfl (by decide) step0 ?_
    refine Within.back (next := 38) (t := b) rfl (by decide) ?_ ?_
    · change ((world img).call "nfa::Builder::empty" [builderRef] a).bind
        (fun (v,t) => some (38,t.set 0 v)) = some (38,b)
      rw [step7]; rfl
    · exact Within.done rfl rfl rfl (by simp [b,builderOwner,Store.set])
  obtain ⟨t,⟨value,owner⟩,ran⟩ := ran
  have ranExtra := run_add_fuel ran extra
  unfold runBody
  rw [cap,buildLowered body]
  simp [guard,ranExtra,f,value,owner,final]


theorem literalBranch_exact {img} (child : Child) (extra : Nat) (cap : gate img = true) (arena : Arena) (sp : Val) (ch : Char)
    (fit : arena.length+2 < bound) :
    runBody img child (9+extra) (builderVal arena) (expr (literalKind ch) sp) =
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
  have ran : Within (recWorld img child) buildCode 9 0 f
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
  have ranExtra := run_add_fuel ran extra
  unfold runBody
  rw [cap,buildLowered body]
  simp [guard,ranExtra,f,value,owner,final,label]


theorem charsetBranch_exact {img} (child : Child) (extra : Nat) (cap : gate img = true) (arena : Arena) (sp : Val) (label : RustAstAdapter.CheckedSet)
    (fit : arena.length+2 < bound) :
    runBody img child (9+extra) (builderVal arena) (expr (charsetKind label) sp) =
      some (fragVal arena.length (arena.length+1),
        builderVal (arena++[entryState (.label label) (arena.length+1),blank])) := by
  have ready := cap
  simp only [gate,emptyGate,Bool.and_eq_true] at ready
  obtain ⟨⟨⟨⟨⟨body,⟨⟨_,alloc⟩,_⟩⟩,trans⟩,_⟩,_⟩,clone⟩ := ready
  let one := arena++[blank]
  let two := arena++[blank,blank]
  let final := arena++[entryState (.label label) (arena.length+1),blank]
  let f := buildFrame (builderVal arena) (expr (charsetKind label) sp)
  let a := (f.set 3 (.ref exprOwner [0])).set 4 (.nat 2)
  let aa := a.set 11 (.ref exprOwner [0,0])
  let b := (aa.set builderOwner (builderVal one)).set 12 (.nat arena.length)
  let c := (b.set builderOwner (builderVal two)).set 13 (.nat (arena.length+1))
  let d := c.set 15 (CharSets.charset label.val)
  let e := (d.set builderOwner (builderVal final)).set 14 unit
  have oneLength : one.length = arena.length+1 := by simp [one]
  have twoEq : one++[blank] = two := by simp [one,two,List.append_assoc]
  have step5 := stateCall alloc aa arena (by simp [aa,a,f,buildFrame,frame,exprOwner,builderOwner,Store.set]) (by omega)
  have step12 := stateCall alloc b one (by simp [b,builderOwner,Store.set]) (by omega)
  rw [oneLength,twoEq] at step12
  have step13 := cloneCall clone c (.ref exprOwner [0,0]) label.val (by rfl)
  have step14 := transitionFreshCall trans d arena label (by simp [d,c,two,builderOwner,Store.set]) fit
  have ran : Within (recWorld img child) buildCode 9 0 f
      (fun t => t 0 = fragVal arena.length (arena.length+1) ∧ t builderOwner = builderVal final) := by
    refine Within.back (next := 5) (t := a) rfl (by decide) rfl ?_
    refine Within.back (next := 12) (t := b) rfl (by decide) ?_ ?_
    · change ((world img).call "nfa::Builder::state" [builderRef] aa).bind
        (fun (v,t) => some (12,t.set 12 v)) = some (12,b)
      rw [step5]; rfl
    · refine Within.back (next := 13) (t := c) rfl (by decide) ?_ ?_
      · change ((world img).call "nfa::Builder::state" [builderRef] b).bind
          (fun (v,t) => some (13,t.set 13 v)) = some (13,c)
        rw [step12]; rfl
      · refine Within.back (next := 14) (t := d) rfl (by decide) ?_ ?_
        · change ((world img).call "<CharSet as Clone>::clone" [.ref exprOwner [0,0]] c).bind
            (fun (v,t) => some (14,t.set 15 v)) = some (14,d)
          rw [step13]; rfl
        · refine Within.back (next := 15) (t := e) rfl (by decide) ?_ ?_
          · change ((world img).call "nfa::Builder::transition" [builderRef,.nat arena.length,.nat (arena.length+1),CharSets.charset label.val] d).bind
              (fun (v,t) => some (15,t.set 14 v)) = some (15,e)
            rw [step14]; rfl
          · refine Within.back rfl (by decide) rfl ?_
            exact Within.done rfl rfl rfl (by simp [e,d,c,b,builderOwner,Store.set,fragVal,local_])
  obtain ⟨t,⟨value,owner⟩,ran⟩ := ran
  have ranExtra := run_add_fuel ran extra
  unfold runBody
  rw [cap,buildLowered body]
  simp [guard,ranExtra,f,value,owner,final]



end RegexRel.OneReader.BuilderRec
