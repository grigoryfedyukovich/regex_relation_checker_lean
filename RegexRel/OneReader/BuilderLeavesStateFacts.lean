import RegexRel.OneReader.BuilderLeavesWorld

namespace RegexRel.OneReader.BuilderLeaves
open BuilderLeavesCode
open RustNfaArena
open Decimal (blank readRef bound)
open RustNfaBuilderPrimitives (allocate appendEpsilon appendTransition)
open EscapeLiteral (decodeCharset_exact)
set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false
set_option pp.deepTerms false

theorem default_exact {img} (cap : stateDefaultCheck img = true) :
    runDefault img = some (stateVal RustNfaBuilderPrimitives.blank) := by
  unfold runDefault
  rw [cap,stateDefaultLowered cap]
  rfl

theorem stateLenCall (img : Array String) (s : Store) (arena : Arena)
    (held : s builderOwner = builderVal arena) (fit : arena.length < bound) :
    (basicWorld img).call "Vec::<State>::len" [.ref builderOwner [0]] s =
      some (.nat arena.length,s) := by
  simp [basicWorld,readRef,held,builderVal,arenaVal,vec,sub,guard,fit]

theorem statePushCall (img : Array String) (s : Store) (arena : Arena)
    (held : s builderOwner = builderVal arena) (fit : arena.length+1 < bound) :
    (basicWorld img).call "Vec::<State>::push" [.ref builderOwner [0],stateVal RustNfaBuilderPrimitives.blank] s =
      some (unit,s.set builderOwner (builderVal (arena++[RustNfaBuilderPrimitives.blank]))) := by
  simp [basicWorld,pushVec,held,builderVal,arenaVal,vec,sub,put,guard,fit,List.map_append]

theorem state_exact {img} (cap : stateGate img = true) (arena : Arena)
    (fit : arena.length+1 < bound) :
    runState img (builderVal arena) =
      some (.nat arena.length,builderVal (arena++[RustNfaBuilderPrimitives.blank])) := by
  obtain ⟨body,dep⟩ := Bool.and_eq_true_iff.mp cap
  have len : arena.length < bound := by omega
  let f := frame (builderVal arena)
  let g := f.set 2 (.ref builderOwner [0])
  let a := g.set 0 (.nat arena.length)
  let h := a.set 4 (.ref builderOwner [0])
  let b := h.set 5 (stateVal RustNfaBuilderPrimitives.blank)
  let next := builderVal (arena++[RustNfaBuilderPrimitives.blank])
  let c := (b.set builderOwner next).set 3 unit
  have lenCall := stateLenCall img g arena (by simp [g,f,frame,builderOwner,Store.set]) len
  have pushCall := statePushCall img b arena (by simp [b,h,a,g,f,frame,builderOwner,Store.set]) fit
  have ran : EscapeLiteral.Within (basicWorld img) builderStateCode 4 0 f
      (fun t => t 0 = .nat arena.length ∧ t builderOwner = next) := by
    refine EscapeLiteral.Within.back (next := 1) (t := a) rfl (by decide) ?_ ?_
    · change ((basicWorld img).call "Vec::<State>::len" [.ref builderOwner [0]] g).bind
        (fun (v,t) => some (1,t.set 0 v)) = some (1,a)
      rw [lenCall]; rfl
    · refine EscapeLiteral.Within.back (next := 2) (t := b) rfl (by decide) ?_ ?_
      · change ((basicWorld img).call "<State as Default>::default" [] h).bind
          (fun (v,t) => some (2,t.set 5 v)) = some (2,b)
        have call : (basicWorld img).call "<State as Default>::default" [] h =
            some (stateVal RustNfaBuilderPrimitives.blank,h) := by
          change (do let v ← runDefault img; return (v,h)) = _
          rw [default_exact dep]; rfl
        rw [call]; rfl
      · refine EscapeLiteral.Within.back (next := 3) (t := c) rfl (by decide) ?_ ?_
        · change ((basicWorld img).call "Vec::<State>::push" [.ref builderOwner [0],stateVal RustNfaBuilderPrimitives.blank] b).bind
            (fun (v,t) => some (3,t.set 3 v)) = some (3,c)
          rw [pushCall]; rfl
        · exact EscapeLiteral.Within.done rfl rfl rfl (by simp [c,b,h,a,g,f,builderOwner,Store.set])
  obtain ⟨t,⟨out,owner⟩,ran⟩ := ran
  unfold runState
  rw [cap,builderStateLowered body]
  simp [guard,ran,f,out,owner,next]

theorem allocate_model {img} (cap : stateGate img = true) (r : Resources) (arena : Arena)
    (room : arena.length < r.stateSlots) (word : arena.length < r.wordMax)
    (fit : arena.length+1 < bound) :
    runState img (builderVal arena) =
      (allocate r arena).map (fun (id,next) => (.nat id,builderVal next)) := by
  simp [allocate,room,word,state_exact cap arena fit]


end RegexRel.OneReader.BuilderLeaves
