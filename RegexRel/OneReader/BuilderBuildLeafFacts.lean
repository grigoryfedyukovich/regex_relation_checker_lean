import RegexRel.OneReader.BuilderBuildLeafWorld
import RegexRel.OneReader.BuilderLeavesEmpty

namespace RegexRel.OneReader.BuilderBuildLeaf
open BuilderBuildCapture
open BuilderLeaves
open RustNfaArena
open EscapeLiteral (Within)
open Decimal (bound)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem emptyService {img} (ok : emptyGate img = true) (s : Store) (arena : Arena)
    (held : s builderOwner = builderVal arena) (fit : arena.length+2 < bound) :
      (world img).call "nfa::Builder::empty" [builderRef] s =
      some (fragVal arena.length (arena.length+1),
        s.set builderOwner (builderVal (arena++[⟨[arena.length+1],[]⟩,RustNfaBuilderPrimitives.blank]))) := by
  change (do
    guard (builderOwner = builderOwner)
    let (out,next) ← runEmpty img (s builderOwner)
    return (out,s.set builderOwner next)) = _
  simp [guard,held,empty_exact ok arena fit]

theorem epsilonBranch_exact {img} (cap : gate img = true) (arena : Arena) (sp : Val) (kind : String)
    (tag : kind = "Empty" ∨ kind = "AnchorStart" ∨ kind = "AnchorEnd")
    (fit : arena.length+2 < bound) :
    runLeaf img (builderVal arena) (expr (.node kind []) sp) =
      some (fragVal arena.length (arena.length+1),
        builderVal (arena++[⟨[arena.length+1],[]⟩,RustNfaBuilderPrimitives.blank])) := by
  have ready := cap
  simp only [gate,Bool.and_eq_true] at ready
  obtain ⟨⟨⟨⟨⟨body,empty⟩,_⟩,_⟩,_⟩,_⟩ := ready
  let f := buildFrame (builderVal arena) (expr (.node kind []) sp)
  let a := (f.set 3 (.ref exprOwner [0])).set 4 (.nat (kindTag kind))
  let final := arena++[⟨[arena.length+1],[]⟩,RustNfaBuilderPrimitives.blank]
  let b := (a.set builderOwner (builderVal final)).set 0 (fragVal arena.length (arena.length+1))
  have step0 : advance (world img) buildCode[0] f = some (7,a) := by
    rcases tag with rfl|rfl|rfl <;> rfl
  have step7 := emptyService empty a arena (by simp [a,f,buildFrame,frame,exprOwner,builderOwner,Store.set]) fit
  have ran : Within (world img) buildCode 9 0 f
      (fun t => t 0 = fragVal arena.length (arena.length+1) ∧ t builderOwner = builderVal final) := by
    refine Within.back (next := 7) (t := a) rfl (by decide) step0 ?_
    refine Within.back (next := 38) (t := b) rfl (by decide) ?_ ?_
    · change ((world img).call "nfa::Builder::empty" [builderRef] a).bind
        (fun (v,t) => some (38,t.set 0 v)) = some (38,b)
      rw [step7]; rfl
    · exact Within.done rfl rfl rfl (by simp [b,builderOwner,Store.set])
  obtain ⟨t,⟨value,owner⟩,ran⟩ := ran
  unfold runLeaf
  rw [cap,buildLowered body]
  simp [guard,ran,f,value,owner,final]

theorem epsilonBranch_model {img} (cap : gate img = true) (r : Resources) (arena : Arena)
    (sp : Val) (kind : String) (tag : kind = "Empty" ∨ kind = "AnchorStart" ∨ kind = "AnchorEnd")
    (wf : ArenaWF r arena) (slots : arena.length+2 ≤ r.stateSlots)
    (word : arena.length+2 ≤ r.wordMax) (edgeRoom : edgeCount arena < r.edgeSlots)
    (fit : arena.length+2 < bound) :
    runLeaf img (builderVal arena) (expr (.node kind []) sp) =
      (RustNfaBuilderAtoms.build r arena .epsilon).map (fun nfa =>
        (fragVal nfa.start nfa.accept,builderVal nfa.states)) := by
  rw [epsilonBranch_exact cap arena sp kind tag fit]
  have exactBuild := (RustNfaBuilderAtoms.build_contract r arena .epsilon wf slots word
    (fun _ => edgeRoom) rfl).1
  rw [exactBuild]; rfl

end RegexRel.OneReader.BuilderBuildLeaf
