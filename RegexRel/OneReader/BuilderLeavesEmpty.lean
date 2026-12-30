import RegexRel.OneReader.BuilderLeavesFacts
import RegexRel.RustNfaBuilderAtoms

namespace RegexRel.OneReader.BuilderLeaves
open BuilderLeavesCode
open RustNfaArena
open Decimal (bound)
open EscapeLiteral (Within)
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

theorem stateService {img} (cap : stateGate img = true) (s : Store) (arena : Arena)
    (held : s builderOwner = builderVal arena) (fit : arena.length+1 < bound) :
    (emptyWorld img).call "nfa::Builder::state" [builderRef] s =
      some (.nat arena.length,s.set builderOwner (builderVal (arena++[RustNfaBuilderPrimitives.blank]))) := by
  change (do
    guard (builderOwner = builderOwner)
    let (out,next) ← runState img (s builderOwner)
    return (out,s.set builderOwner next)) = _
  simp [guard,held,state_exact cap arena fit]

theorem epsilonService {img} (cap : epsilonGate img = true) (s : Store) (arena : Arena)
    (source target : Nat) (old : State) (held : s builderOwner = builderVal arena)
    (read : readState arena source = some old) (sourceFit : source < bound)
    (edgeFit : old.epsilon.length+1 < bound) :
    (emptyWorld img).call "nfa::Builder::epsilon" [builderRef,.nat source,.nat target] s =
      some (unit,s.set builderOwner (builderVal (arena.set source {old with epsilon := old.epsilon++[target]}))) := by
  change (do
    guard (builderOwner = builderOwner)
    let next ← runEpsilon img (s builderOwner) source target
    return (unit,s.set builderOwner next)) = _
  simp [guard,held,epsilon_exact cap arena source target old read sourceFit edgeFit]

theorem setFresh (arena : Arena) (updated : State) :
    (arena++[RustNfaBuilderPrimitives.blank,RustNfaBuilderPrimitives.blank]).set arena.length updated =
      arena++[updated,RustNfaBuilderPrimitives.blank] := by
  induction arena with
  | nil => rfl
  | cons a as ih =>
    change a :: (as++[RustNfaBuilderPrimitives.blank,RustNfaBuilderPrimitives.blank]).set as.length updated = _
    rw [ih]; rfl

theorem empty_exact {img} (cap : emptyGate img = true) (arena : Arena)
    (fit : arena.length+2 < bound) :
    runEmpty img (builderVal arena) =
      some (fragVal arena.length (arena.length+1),
        builderVal (arena++[⟨[arena.length+1],[]⟩,RustNfaBuilderPrimitives.blank])) := by
  have cap' := cap
  simp only [emptyGate,Bool.and_eq_true] at cap'
  obtain ⟨⟨body,alloc⟩,epsilon⟩ := cap'
  let one := arena++[RustNfaBuilderPrimitives.blank]
  let two := arena++[RustNfaBuilderPrimitives.blank,RustNfaBuilderPrimitives.blank]
  let f := frame (builderVal arena)
  let a := (f.set builderOwner (builderVal one)).set 2 (.nat arena.length)
  let b := (a.set builderOwner (builderVal two)).set 3 (.nat (arena.length+1))
  let final := arena++[⟨[arena.length+1],[]⟩,RustNfaBuilderPrimitives.blank]
  let c := (b.set builderOwner (builderVal final)).set 4 unit
  have oneLength : one.length = arena.length+1 := by simp [one]
  have twoEq : one++[RustNfaBuilderPrimitives.blank] = two := by simp [one,two,List.append_assoc]
  have read : readState two arena.length = some RustNfaBuilderPrimitives.blank := by
    simp [two,readState]
  have step0 := stateService alloc f arena (by simp [f,frame,builderOwner,Store.set]) (by omega)
  have step1 := stateService alloc a one (by simp [a,builderOwner,Store.set]) (by omega)
  rw [oneLength,twoEq] at step1
  have step2 := epsilonService epsilon b two arena.length (arena.length+1) RustNfaBuilderPrimitives.blank
    (by simp [b,builderOwner,Store.set]) read (by omega) (by decide)
  have updated : two.set arena.length { RustNfaBuilderPrimitives.blank with epsilon :=
      RustNfaBuilderPrimitives.blank.epsilon++[arena.length+1] } = final := by
    exact setFresh arena ⟨[arena.length+1],[]⟩
  rw [updated] at step2
  have ran : Within (emptyWorld img) builderEmptyCode 4 0 f
      (fun t => t 0 = fragVal arena.length (arena.length+1) ∧ t builderOwner = builderVal final) := by
    refine Within.back (next := 1) (t := a) rfl (by decide) ?_ ?_
    · change ((emptyWorld img).call "nfa::Builder::state" [builderRef] f).bind
        (fun (v,t) => some (1,t.set 2 v)) = some (1,a)
      rw [step0]; rfl
    · refine Within.back (next := 2) (t := b) rfl (by decide) ?_ ?_
      · change ((emptyWorld img).call "nfa::Builder::state" [builderRef] a).bind
          (fun (v,t) => some (2,t.set 3 v)) = some (2,b)
        rw [step1]; rfl
      · refine Within.back (next := 3) (t := c) rfl (by decide) ?_ ?_
        · change ((emptyWorld img).call "nfa::Builder::epsilon" [builderRef,.nat arena.length,.nat (arena.length+1)] b).bind
            (fun (v,t) => some (3,t.set 4 v)) = some (3,c)
          rw [step2]; rfl
        · exact Within.done rfl rfl rfl (by simp [c,b,a,f,Store.set,builderOwner,fragVal,local_])
  obtain ⟨t,⟨value,owner⟩,ran⟩ := ran
  unfold runEmpty
  rw [cap,builderEmptyLowered body]
  simp [guard,ran,f,value,owner,final]

theorem empty_model {img} (cap : emptyGate img = true) (r : Resources) (arena : Arena)
    (wf : ArenaWF r arena) (slots : arena.length+2 ≤ r.stateSlots)
    (word : arena.length+2 ≤ r.wordMax) (edgeRoom : edgeCount arena < r.edgeSlots)
    (fit : arena.length+2 < bound) :
    runEmpty img (builderVal arena) =
      (RustNfaBuilderAtoms.build r arena .epsilon).map (fun nfa =>
        (fragVal nfa.start nfa.accept,builderVal nfa.states)) := by
  rw [empty_exact cap arena fit]
  have exactBuild := (RustNfaBuilderAtoms.build_contract r arena .epsilon wf slots word
    (fun _ => edgeRoom) rfl).1
  rw [exactBuild]; rfl

end RegexRel.OneReader.BuilderLeaves
