import RegexRel.OneReader.BuilderBuildLabelFacts

namespace RegexRel.OneReader.BuilderBuildLeaf
open BuilderBuildCapture BuilderLeaves BuilderLeavesCode RustNfaArena
open EscapeLiteral (Within)
open Decimal (bound readRef)
open RustNfaBuilderPrimitives (blank)
open RustNfaBuilderAtoms (entryState literalLabel)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem charsetBranch_exact {img} (cap : gate img = true) (arena : Arena) (sp : Val) (label : RustAstAdapter.CheckedSet)
    (fit : arena.length+2 < bound) :
    runLeaf img (builderVal arena) (expr (charsetKind label) sp) =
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
  have ran : Within (world img) buildCode 9 0 f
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
  unfold runLeaf
  rw [cap,buildLowered body]
  simp [guard,ran,f,value,owner,final]


theorem charsetBranch_model {img} (cap : gate img = true) (r : Resources) (arena : Arena)
    (sp : Val) (label : RustAstAdapter.CheckedSet)
    (wf : ArenaWF r arena) (slots : arena.length+2 ≤ r.stateSlots)
    (word : arena.length+2 ≤ r.wordMax)
    (edgeRoom : RustNfaBuilderAtoms.needsEdge (.label label) = true → edgeCount arena < r.edgeSlots)
    (admitted : labelAdmitted label = true) (fit : arena.length+2 < bound) :
    runLeaf img (builderVal arena) (expr (charsetKind label) sp) =
      (RustNfaBuilderAtoms.build r arena (.label label)).map (fun nfa =>
        (fragVal nfa.start nfa.accept,builderVal nfa.states)) := by
  rw [charsetBranch_exact cap arena sp label fit]
  have exactBuild := (RustNfaBuilderAtoms.build_contract r arena (.label label) wf slots word edgeRoom admitted).1
  rw [exactBuild]; rfl

theorem literalBranch_model {img} (cap : gate img = true) (r : Resources) (arena : Arena)
    (sp : Val) (ch : Char)
    (wf : ArenaWF r arena) (slots : arena.length+2 ≤ r.stateSlots)
    (word : arena.length+2 ≤ r.wordMax)
    (edgeRoom : edgeCount arena < r.edgeSlots)
    (admitted : labelAdmitted (literalLabel (RustDebugChar.ofChar ch)) = true)
    (fit : arena.length+2 < bound) :
    runLeaf img (builderVal arena) (expr (literalKind ch) sp) =
      (RustNfaBuilderAtoms.build r arena (.label (literalLabel (RustDebugChar.ofChar ch)))).map (fun nfa =>
        (fragVal nfa.start nfa.accept,builderVal nfa.states)) := by
  rw [literalBranch_exact cap arena sp ch fit]
  have exactBuild := (RustNfaBuilderAtoms.build_contract r arena (.label (literalLabel (RustDebugChar.ofChar ch)))
    wf slots word (fun _ => edgeRoom) admitted).1
  rw [exactBuild]; rfl

end RegexRel.OneReader.BuilderBuildLeaf
