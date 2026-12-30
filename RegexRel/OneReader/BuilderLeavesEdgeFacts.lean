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

theorem indexCall (img : Array String) (s : Store) (arena : Arena)
    (source : Nat) (old : State) (held : s builderOwner = builderVal arena)
    (read : readState arena source = some old) (fit : source < bound) :
    (basicWorld img).call "<Vec<State> as IndexMut<usize>>::index_mut" [.ref builderOwner [0],.nat source] s =
      some (.ref builderOwner [0,source],s) := by
  change arena[source]? = some old at read
  simp [basicWorld,indexMut,held,builderVal,arenaVal,vec,sub,guard,fit,List.getElem?_map,read]

theorem epsilonPushCall (img : Array String) (s : Store) (arena : Arena)
    (source target : Nat) (old : State) (held : s builderOwner = builderVal arena)
    (read : readState arena source = some old) (fit : old.epsilon.length+1 < bound) :
    (basicWorld img).call "Vec::<usize>::push" [.ref builderOwner [0,source,0],.nat target] s =
      some (unit,s.set builderOwner (builderVal (arena.set source {old with epsilon := old.epsilon++[target]}))) := by
  change arena[source]? = some old at read
  simp [basicWorld,pushVec,held,builderVal,arenaVal,stateVal,vec,sub,put,guard,fit,
    List.getElem?_map,read,List.map_set,List.map_append]

theorem transitionPushCall (img : Array String) (s : Store) (arena : Arena)
    (source target : Nat) (old : State) (label : RustAstAdapter.CheckedSet)
    (held : s builderOwner = builderVal arena) (read : readState arena source = some old)
    (fit : old.transitions.length+1 < bound) :
    (basicWorld img).call "Vec::<Transition>::push" [.ref builderOwner [0,source,1],edgeVal ⟨label,target⟩] s =
      some (unit,s.set builderOwner (builderVal (arena.set source {old with transitions := old.transitions++[⟨label,target⟩]}))) := by
  change arena[source]? = some old at read
  simp [basicWorld,pushVec,held,builderVal,arenaVal,stateVal,vec,sub,put,guard,fit,
    List.getElem?_map,read,List.map_set,List.map_append]

theorem emptyCall {img} (cap : CharSets.checkIsEmpty img = true) (s : Store)
    (xs : List Interval) (held : s 4 = CharSets.charset xs) :
    (basicWorld img).call "CharSet::is_empty" [.ref 4 []] s = some (.bool xs.isEmpty,s) := by
  change (do let ys ← EscapeLiteral.decodeCharset (← readRef s (.ref 4 []))
             return (← CharSets.runIsEmpty img blank ys,s)) = _
  simp [readRef,sub,held,decodeCharset_exact,CharSets.isEmpty_exact img blank xs cap]

theorem epsilon_exact {img} (cap : epsilonGate img = true) (arena : Arena)
    (source target : Nat) (old : State) (read : readState arena source = some old)
    (sourceFit : source < bound) (edgeFit : old.epsilon.length+1 < bound) :
    runEpsilon img (builderVal arena) source target =
      some (builderVal (arena.set source {old with epsilon := old.epsilon++[target]})) := by
  let f := edgeFrame (builderVal arena) source target
  let g := f.set 7 (.ref builderOwner [0])
  let a := g.set 6 (.ref builderOwner [0,source])
  let h := a.set 5 (.ref builderOwner [0,source,0])
  let next := builderVal (arena.set source {old with epsilon := old.epsilon++[target]})
  let b := (h.set builderOwner next).set 4 unit
  have idx := indexCall img g arena source old (by simp [g,f,edgeFrame,frame,builderOwner,Store.set]) read sourceFit
  have push := epsilonPushCall img h arena source target old
    (by simp [h,a,g,f,edgeFrame,frame,builderOwner,Store.set]) read edgeFit
  have ran : EscapeLiteral.Within (basicWorld img) builderEpsilonCode 3 0 f (fun t => t builderOwner = next) := by
    refine EscapeLiteral.Within.back (next := 1) (t := a) rfl (by decide) ?_ ?_
    · change ((basicWorld img).call "<Vec<State> as IndexMut<usize>>::index_mut" [.ref builderOwner [0],.nat source] g).bind
        (fun (v,t) => some (1,t.set 6 v)) = some (1,a)
      rw [idx]; rfl
    · refine EscapeLiteral.Within.back (next := 2) (t := b) rfl (by decide) ?_ ?_
      · change ((basicWorld img).call "Vec::<usize>::push" [.ref builderOwner [0,source,0],.nat target] h).bind
          (fun (v,t) => some (2,t.set 4 v)) = some (2,b)
        rw [push]; rfl
      · exact EscapeLiteral.Within.done rfl rfl rfl (by simp [b,builderOwner,Store.set])
  obtain ⟨t,owner,ran⟩ := ran
  unfold runEpsilon
  rw [cap,builderEpsilonLowered cap]
  simp [guard,ran,f,owner,next]

theorem transition_empty_exact {img} (cap : transitionGate img = true) (arena : Arena)
    (source target : Nat) : runTransition img (builderVal arena) source target (CharSets.charset []) =
      some (builderVal arena,.released) := by
  obtain ⟨body,dep⟩ := Bool.and_eq_true_iff.mp cap
  let f := (edgeFrame (builderVal arena) source target).set 4 (CharSets.charset [])
  let g := ((f.set 13 (.bool false)).set 13 (.bool true)).set 6 (.ref 4 [])
  let a := g.set 5 (.bool true)
  have called := emptyCall dep g [] (by simp [g,f,Store.set])
  have ran : EscapeLiteral.Within (basicWorld img) builderTransitionCode 7 0 f
      (fun t => t builderOwner = builderVal arena ∧ t 4 = .released) := by
    refine EscapeLiteral.Within.back (next := 1) (t := a) rfl (by decide) ?_ ?_
    · change ((basicWorld img).call "CharSet::is_empty" [.ref 4 []] g).bind
        (fun (v,t) => some (1,t.set 5 v)) = some (1,a)
      rw [called]; rfl
    · refine EscapeLiteral.Within.back rfl (by decide) rfl ?_
      refine EscapeLiteral.Within.back rfl (by decide) rfl ?_
      refine EscapeLiteral.Within.back rfl (by decide) rfl ?_
      exact EscapeLiteral.Within.done rfl rfl rfl (by simp [a,g,f,edgeFrame,frame,builderOwner,Store.set,local_])
  obtain ⟨t,⟨owner,dropped⟩,ran⟩ := ran
  unfold runTransition
  rw [cap,builderTransitionLowered body]
  simp [guard,ran,f,owner,dropped]

theorem transition_nonempty_exact {img} (cap : transitionGate img = true) (arena : Arena)
    (source target : Nat) (old : State) (label : RustAstAdapter.CheckedSet)
    (read : readState arena source = some old) (nonempty : label.val.isEmpty = false)
    (sourceFit : source < bound) (edgeFit : old.transitions.length+1 < bound) :
    runTransition img (builderVal arena) source target (CharSets.charset label.val) =
      some (builderVal (arena.set source {old with transitions := old.transitions++[⟨label,target⟩]}),
        CharSets.charset label.val) := by
  obtain ⟨body,dep⟩ := Bool.and_eq_true_iff.mp cap
  let f := (edgeFrame (builderVal arena) source target).set 4 (CharSets.charset label.val)
  let g := ((f.set 13 (.bool false)).set 13 (.bool true)).set 6 (.ref 4 [])
  let a := g.set 5 (.bool false)
  let h := a.set 10 (.ref builderOwner [0])
  let b := h.set 9 (.ref builderOwner [0,source])
  let u := (((b.set 8 (.ref builderOwner [0,source,1])).set 13 (.bool false)).set 12 (CharSets.charset label.val)).set 11 (edgeVal ⟨label,target⟩)
  let next := builderVal (arena.set source {old with transitions := old.transitions++[⟨label,target⟩]})
  let c := (u.set builderOwner next).set 7 unit
  have called := emptyCall dep g label.val (by simp [g,f,Store.set])
  rw [nonempty] at called
  have idx := indexCall img h arena source old (by
    simp [h,a,g,f,edgeFrame,frame,builderOwner,Store.set]) read sourceFit
  have push := transitionPushCall img u arena source target old label (by
    simp [u,b,h,a,g,f,edgeFrame,frame,builderOwner,Store.set]) read edgeFit
  have ran : EscapeLiteral.Within (basicWorld img) builderTransitionCode 7 0 f
      (fun t => t builderOwner = next ∧ t 4 = CharSets.charset label.val) := by
    refine EscapeLiteral.Within.back (next := 1) (t := a) rfl (by decide) ?_ ?_
    · change ((basicWorld img).call "CharSet::is_empty" [.ref 4 []] g).bind
        (fun (v,t) => some (1,t.set 5 v)) = some (1,a)
      rw [called]; rfl
    · refine EscapeLiteral.Within.back rfl (by decide) rfl ?_
      refine EscapeLiteral.Within.back (next := 3) (t := b) rfl (by decide) ?_ ?_
      · change ((basicWorld img).call "<Vec<State> as IndexMut<usize>>::index_mut" [.ref builderOwner [0],.nat source] h).bind
          (fun (v,t) => some (3,t.set 9 v)) = some (3,b)
        rw [idx]; rfl
      · refine EscapeLiteral.Within.back (next := 4) (t := c) rfl (by decide) ?_ ?_
        · change ((basicWorld img).call "Vec::<Transition>::push" [.ref builderOwner [0,source,1],edgeVal ⟨label,target⟩] u).bind
            (fun (v,t) => some (4,t.set 7 v)) = some (4,c)
          rw [push]; rfl
        · refine EscapeLiteral.Within.back rfl (by decide) rfl ?_
          exact EscapeLiteral.Within.done rfl rfl rfl (by
            simp [c,u,b,h,a,g,f,edgeFrame,frame,builderOwner,Store.set])
  obtain ⟨t,⟨owner,labelOut⟩,ran⟩ := ran
  unfold runTransition
  rw [cap,builderTransitionLowered body]
  simp [guard,ran,f,owner,labelOut,next]

theorem epsilon_model {img} (cap : epsilonGate img = true) (r : Resources) (arena : Arena)
    (source target : Nat) (old : State) (read : readState arena source = some old)
    (live : target < arena.length) (room : edgeCount arena < r.edgeSlots)
    (sourceFit : source < bound) (edgeFit : old.epsilon.length+1 < bound) :
    runEpsilon img (builderVal arena) source target =
      (appendEpsilon r arena source target).map builderVal := by
  simp [appendEpsilon,read,live,room,epsilon_exact cap arena source target old read sourceFit edgeFit]

theorem transition_model {img} (cap : transitionGate img = true) (r : Resources) (arena : Arena)
    (source target : Nat) (old : State) (label : RustAstAdapter.CheckedSet)
    (read : readState arena source = some old) (live : target < arena.length)
    (admitted : labelAdmitted label = true)
    (room : label.val.isEmpty = false → edgeCount arena < r.edgeSlots)
    (sourceFit : source < bound) (edgeFit : old.transitions.length+1 < bound) :
    (runTransition img (builderVal arena) source target (CharSets.charset label.val)).map Prod.fst =
      (appendTransition r arena source target label).map builderVal := by
  cases test : label.val.isEmpty
  · rw [transition_nonempty_exact cap arena source target old label read test sourceFit edgeFit]
    simp [appendTransition,read,live,admitted,test,room test]
  · have nil : label.val = [] := List.isEmpty_iff.mp test
    rw [nil,transition_empty_exact cap arena source target]
    simp [appendTransition,read,live,admitted,test]


end RegexRel.OneReader.BuilderLeaves
