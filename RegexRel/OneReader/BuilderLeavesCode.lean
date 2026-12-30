import RegexRel.OneReader.ParserGroupCode

namespace RegexRel.OneReader.BuilderLeavesCode
open LinkedBodies (Capture)
open ParserGroupCode (Body)
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

def stateDefaultCapture : Capture := ⟨51103, 51108, "fn nfa::<impl at src/nfa.rs:10:24: 10:31>::default() -> State {", [
  ([], "_1 = <Vec<usize> as Default>::default() -> [return: bb1, unwind unreachable];"),
  ([], "_2 = <Vec<Transition> as Default>::default() -> [return: bb2, unwind unreachable];"),
  (["_0 = State { epsilon: move _1, transitions: move _2 };"], "return;")]⟩
def stateDefaultHeader : Array String := #[
  "    let mut _0: nfa::State;",
  "    let mut _1: std::vec::Vec<usize>;",
  "    let mut _2: std::vec::Vec<nfa::Transition>;",
  ""]
def stateDefaultTypes : List (Nat × String) := [(0, "nfa::State"), (1, "std::vec::Vec<usize>"), (2, "std::vec::Vec<nfa::Transition>")]
def stateDefaultBody : Body := ⟨stateDefaultCapture, stateDefaultHeader, stateDefaultTypes⟩
def stateDefaultRead := stateDefaultBody.lower

def builderStateCapture : Capture := ⟨52178, 52189, "fn nfa::<impl at src/nfa.rs:150:1: 150:13>::state(_1: &mut nfa::Builder) -> usize {", [
  (["_2 = &((*_1).0: std::vec::Vec<nfa::State>);"], "_0 = Vec::<State>::len(move _2) -> [return: bb1, unwind unreachable];"),
  (["_4 = &mut ((*_1).0: std::vec::Vec<nfa::State>);"], "_5 = <State as Default>::default() -> [return: bb2, unwind unreachable];"),
  ([], "_3 = Vec::<State>::push(move _4, move _5) -> [return: bb3, unwind unreachable];"),
  ([], "return;")]⟩
def builderStateHeader : Array String := #[
  "    debug self => _1;",
  "    let mut _0: usize;",
  "    let mut _2: &std::vec::Vec<nfa::State>;",
  "    let _3: ();",
  "    let mut _4: &mut std::vec::Vec<nfa::State>;",
  "    let mut _5: nfa::State;",
  "    scope 1 {",
  "        debug id => _0;",
  "    }",
  ""]
def builderStateTypes : List (Nat × String) := [(0, "usize"), (1, "&mut Builder"), (2, "&std::vec::Vec<nfa::State>"), (3, "()"), (4, "&mut std::vec::Vec<nfa::State>"), (5, "nfa::State")]
def builderStateBody : Body := ⟨builderStateCapture, builderStateHeader, builderStateTypes⟩
def builderStateRead := builderStateBody.lower

def builderEpsilonCapture : Capture := ⟨52208, 52218, "fn nfa::<impl at src/nfa.rs:150:1: 150:13>::epsilon(_1: &mut nfa::Builder, _2: usize, _3: usize) -> () {", [
  (["_7 = &mut ((*_1).0: std::vec::Vec<nfa::State>);"], "_6 = <Vec<State> as IndexMut<usize>>::index_mut(move _7, copy _2) -> [return: bb1, unwind unreachable];"),
  (["_5 = &mut ((*_6).0: std::vec::Vec<usize>);"], "_4 = Vec::<usize>::push(move _5, copy _3) -> [return: bb2, unwind unreachable];"),
  ([], "return;")]⟩
def builderEpsilonHeader : Array String := #[
  "    debug self => _1;",
  "    debug from => _2;",
  "    debug to => _3;",
  "    let mut _0: ();",
  "    let _4: ();",
  "    let mut _5: &mut std::vec::Vec<usize>;",
  "    let mut _6: &mut nfa::State;",
  "    let mut _7: &mut std::vec::Vec<nfa::State>;",
  ""]
def builderEpsilonTypes : List (Nat × String) := [(0, "()"), (1, "&mut Builder"), (2, "usize"), (3, "usize"), (4, "()"), (5, "&mut std::vec::Vec<usize>"), (6, "&mut nfa::State"), (7, "&mut std::vec::Vec<nfa::State>")]
def builderEpsilonBody : Body := ⟨builderEpsilonCapture, builderEpsilonHeader, builderEpsilonTypes⟩
def builderEpsilonRead := builderEpsilonBody.lower

def builderTransitionCapture : Capture := ⟨52233, 52249, "fn nfa::<impl at src/nfa.rs:150:1: 150:13>::transition(_1: &mut nfa::Builder, _2: usize, _3: usize, _4: CharSet) -> () {", [
  (["_13 = const false;", "_13 = const true;", "_6 = &_4;"], "_5 = CharSet::is_empty(move _6) -> [return: bb1, unwind unreachable];"),
  ([], "switchInt(move _5) -> [0: bb2, otherwise: bb4];"),
  (["_10 = &mut ((*_1).0: std::vec::Vec<nfa::State>);"], "_9 = <Vec<State> as IndexMut<usize>>::index_mut(move _10, copy _2) -> [return: bb3, unwind unreachable];"),
  (["_8 = &mut ((*_9).1: std::vec::Vec<nfa::Transition>);", "_13 = const false;", "_12 = move _4;", "_11 = Transition { set: move _12, target: copy _3 };"], "_7 = Vec::<Transition>::push(move _8, move _11) -> [return: bb4, unwind unreachable];"),
  ([], "switchInt(copy _13) -> [0: bb5, otherwise: bb6];"),
  ([], "return;"),
  ([], "drop(_4) -> [return: bb5, unwind unreachable];")]⟩
def builderTransitionHeader : Array String := #[
  "    debug self => _1;",
  "    debug from => _2;",
  "    debug to => _3;",
  "    debug set => _4;",
  "    let mut _0: ();",
  "    let mut _5: bool;",
  "    let mut _6: &charset::CharSet;",
  "    let _7: ();",
  "    let mut _8: &mut std::vec::Vec<nfa::Transition>;",
  "    let mut _9: &mut nfa::State;",
  "    let mut _10: &mut std::vec::Vec<nfa::State>;",
  "    let mut _11: nfa::Transition;",
  "    let mut _12: charset::CharSet;",
  "    let mut _13: bool;",
  ""]
def builderTransitionTypes : List (Nat × String) := [(0, "()"), (1, "&mut Builder"), (2, "usize"), (3, "usize"), (4, "CharSet"), (5, "bool"), (6, "&charset::CharSet"), (7, "()"), (8, "&mut std::vec::Vec<nfa::Transition>"), (9, "&mut nfa::State"), (10, "&mut std::vec::Vec<nfa::State>"), (11, "nfa::Transition"), (12, "charset::CharSet"), (13, "bool")]
def builderTransitionBody : Body := ⟨builderTransitionCapture, builderTransitionHeader, builderTransitionTypes⟩
def builderTransitionRead := builderTransitionBody.lower

def builderEmptyCapture : Capture := ⟨52286, 52299, "fn nfa::<impl at src/nfa.rs:150:1: 150:13>::empty(_1: &mut nfa::Builder) -> Fragment {", [
  ([], "_2 = nfa::Builder::state(copy _1) -> [return: bb1, unwind unreachable];"),
  ([], "_3 = nfa::Builder::state(copy _1) -> [return: bb2, unwind unreachable];"),
  ([], "_4 = nfa::Builder::epsilon(copy _1, copy _2, copy _3) -> [return: bb3, unwind unreachable];"),
  (["_0 = Fragment { start: copy _2, end: copy _3 };"], "return;")]⟩
def builderEmptyHeader : Array String := #[
  "    debug self => _1;",
  "    let mut _0: nfa::Fragment;",
  "    let _2: usize;",
  "    let _4: ();",
  "    scope 1 {",
  "        debug start => _2;",
  "        let _3: usize;",
  "        scope 2 {",
  "            debug end => _3;",
  "        }",
  "    }",
  ""]
def builderEmptyTypes : List (Nat × String) := [(0, "nfa::Fragment"), (1, "&mut Builder"), (2, "usize"), (3, "usize"), (4, "()")]
def builderEmptyBody : Body := ⟨builderEmptyCapture, builderEmptyHeader, builderEmptyTypes⟩
def builderEmptyRead := builderEmptyBody.lower

end RegexRel.OneReader.BuilderLeavesCode

namespace RegexRel.OneReader.BuilderLeavesCode
def arg (n : Nat) : Arg := .at ⟨n,[]⟩
def local_ (n : Nat) : Loc := ⟨n,[]⟩

def stateDefaultCode : List Code :=
  [⟨[],.call ⟨1,[]⟩ "<Vec<usize> as Default>::default" [] 1⟩,
   ⟨[],.call ⟨2,[]⟩ "<Vec<Transition> as Default>::default" [] 2⟩,
   ⟨[(local_ 0,.make "State" [arg 1,arg 2])],.ret⟩]

def builderStateCode : List Code :=
  [⟨[(local_ 2,.ref ⟨1,[.deref,.field 0]⟩)],.call (local_ 0) "Vec::<State>::len" [arg 2] 1⟩,
   ⟨[(local_ 4,.ref ⟨1,[.deref,.field 0]⟩)],.call (local_ 5) "<State as Default>::default" [] 2⟩,
   ⟨[],.call (local_ 3) "Vec::<State>::push" [arg 4,arg 5] 3⟩,
   ⟨[],.ret⟩]

def builderEpsilonCode : List Code :=
  [⟨[(local_ 7,.ref ⟨1,[.deref,.field 0]⟩)],.call (local_ 6) "<Vec<State> as IndexMut<usize>>::index_mut" [arg 7,arg 2] 1⟩,
   ⟨[(local_ 5,.ref ⟨6,[.deref,.field 0]⟩)],.call (local_ 4) "Vec::<usize>::push" [arg 5,arg 3] 2⟩,
   ⟨[],.ret⟩]

def builderTransitionCode : List Code :=
  [⟨[(local_ 13,.use (.bool false)),(local_ 13,.use (.bool true)),(local_ 6,.ref (local_ 4))],
      .call (local_ 5) "CharSet::is_empty" [arg 6] 1⟩,
   ⟨[],.switch (arg 5) [(0,2)] (some 4)⟩,
   ⟨[(local_ 10,.ref ⟨1,[.deref,.field 0]⟩)],.call (local_ 9) "<Vec<State> as IndexMut<usize>>::index_mut" [arg 10,arg 2] 3⟩,
   ⟨[(local_ 8,.ref ⟨9,[.deref,.field 1]⟩),(local_ 13,.use (.bool false)),(local_ 12,.use (arg 4)),
      (local_ 11,.make "Transition" [arg 12,arg 3])],.call (local_ 7) "Vec::<Transition>::push" [arg 8,arg 11] 4⟩,
   ⟨[],.switch (arg 13) [(0,5)] (some 6)⟩,
   ⟨[],.ret⟩,
   ⟨[],.drop (local_ 4) 5⟩]

def builderEmptyCode : List Code :=
  [⟨[],.call (local_ 2) "nfa::Builder::state" [arg 1] 1⟩,
   ⟨[],.call (local_ 3) "nfa::Builder::state" [arg 1] 2⟩,
   ⟨[],.call (local_ 4) "nfa::Builder::epsilon" [arg 1,arg 2,arg 3] 3⟩,
   ⟨[(local_ 0,.make "Fragment" [arg 2,arg 3])],.ret⟩]

def stateDefaultCheck (img : Array String) := stateDefaultBody.check img && decide (stateDefaultRead = some stateDefaultCode)
def builderStateCheck (img : Array String) := builderStateBody.check img && decide (builderStateRead = some builderStateCode)
def builderEpsilonCheck (img : Array String) := builderEpsilonBody.check img && decide (builderEpsilonRead = some builderEpsilonCode)
def builderTransitionCheck (img : Array String) := builderTransitionBody.check img && decide (builderTransitionRead = some builderTransitionCode)
def builderEmptyCheck (img : Array String) := builderEmptyBody.check img && decide (builderEmptyRead = some builderEmptyCode)

theorem stateDefaultLowered {img} (ok : stateDefaultCheck img = true) : stateDefaultRead = some stateDefaultCode := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
theorem builderStateLowered {img} (ok : builderStateCheck img = true) : builderStateRead = some builderStateCode := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
theorem builderEpsilonLowered {img} (ok : builderEpsilonCheck img = true) : builderEpsilonRead = some builderEpsilonCode := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
theorem builderTransitionLowered {img} (ok : builderTransitionCheck img = true) : builderTransitionRead = some builderTransitionCode := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
theorem builderEmptyLowered {img} (ok : builderEmptyCheck img = true) : builderEmptyRead = some builderEmptyCode := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
end RegexRel.OneReader.BuilderLeavesCode
