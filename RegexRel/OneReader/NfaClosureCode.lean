import RegexRel.OneReader.NfaMatches
import RegexRel.OneReader.NfaStep

/-! Captures for the generic epsilon-closure body and its filter-map callback. -/
namespace RegexRel.OneReader.NfaClosure
open LinkedBodies (Capture)

def capture : Capture := ⟨51939, 52009,
  "fn nfa::<impl at src/nfa.rs:29:1: 29:9>::epsilon_closure(_1: &Nfa, _2: I) -> Vec<usize> {",
  [(["_5 = &((*_1).0: std::vec::Vec<nfa::State>);"], "_4 = Vec::<State>::len(move _5) -> [return: bb1, unwind unreachable];"),
   ([], "_3 = std::vec::from_elem::<bool>(const false, move _4) -> [return: bb2, unwind unreachable];"),
   ([], "_6 = Vec::<usize>::new() -> [return: bb3, unwind unreachable];"),
   ([], "_7 = <I as IntoIterator>::into_iter(copy _2) -> [return: bb4, unwind unreachable];"),
   (["_8 = move _7;"], "goto -> bb5;"),
   (["_10 = &mut _8;"], "_9 = <<I as IntoIterator>::IntoIter as Iterator>::next(copy _10) -> [return: bb6, unwind unreachable];"),
   (["_11 = discriminant(_9);"], "switchInt(move _11) -> [0: bb9, 1: bb8, otherwise: bb7];"),
   ([], "unreachable;"),
   (["_12 = copy ((_9 as Some).0: usize);", "_15 = &_3;"], "_14 = <Vec<bool> as std::ops::Index<usize>>::index(move _15, copy _12) -> [return: bb10, unwind unreachable];"),
   ([], "drop(_8) -> [return: bb13, unwind unreachable];"),
   (["_13 = copy (*_14);"], "switchInt(move _13) -> [0: bb11, otherwise: bb5];"),
   (["_17 = &mut _3;"], "_16 = <Vec<bool> as IndexMut<usize>>::index_mut(move _17, copy _12) -> [return: bb12, unwind unreachable];"),
   (["(*_16) = const true;", "_19 = &mut _6;"], "_18 = Vec::<usize>::push(move _19, copy _12) -> [return: bb5, unwind unreachable];"),
   (["_21 = &mut _6;"], "_20 = Vec::<usize>::pop(move _21) -> [return: bb14, unwind unreachable];"),
   (["_22 = discriminant(_20);"], "switchInt(move _22) -> [1: bb15, 0: bb24, otherwise: bb7];"),
   (["_23 = copy ((_20 as Some).0: usize);", "_27 = &((*_1).0: std::vec::Vec<nfa::State>);"], "_26 = <Vec<State> as std::ops::Index<usize>>::index(move _27, copy _23) -> [return: bb16, unwind unreachable];"),
   (["_25 = &((*_26).0: std::vec::Vec<usize>);"], "_24 = <&Vec<usize> as IntoIterator>::into_iter(move _25) -> [return: bb17, unwind unreachable];"),
   (["_28 = move _24;"], "goto -> bb18;"),
   (["_30 = &mut _28;"], "_29 = <std::slice::Iter<'_, usize> as Iterator>::next(copy _30) -> [return: bb19, unwind unreachable];"),
   (["_31 = discriminant(_29);"], "switchInt(move _31) -> [0: bb13, 1: bb20, otherwise: bb7];"),
   (["_32 = copy ((_29 as Some).0: &usize);", "_35 = &_3;", "_36 = copy (*_32);"], "_34 = <Vec<bool> as std::ops::Index<usize>>::index(move _35, move _36) -> [return: bb21, unwind unreachable];"),
   (["_33 = copy (*_34);"], "switchInt(move _33) -> [0: bb22, otherwise: bb18];"),
   (["_38 = &mut _3;", "_39 = copy (*_32);"], "_37 = <Vec<bool> as IndexMut<usize>>::index_mut(move _38, move _39) -> [return: bb23, unwind unreachable];"),
   (["(*_37) = const true;", "_41 = &mut _6;", "_42 = copy (*_32);"], "_40 = Vec::<usize>::push(move _41, move _42) -> [return: bb18, unwind unreachable];"),
   (["_46 = move _3;"], "_45 = <Vec<bool> as IntoIterator>::into_iter(move _46) -> [return: bb25, unwind unreachable];"),
   ([], "_44 = <std::vec::IntoIter<bool> as Iterator>::enumerate(move _45) -> [return: bb26, unwind unreachable];"),
   ([], "_43 = <Enumerate<std::vec::IntoIter<bool>> as Iterator>::filter_map::<usize, {closure@src/nfa.rs:141:25: 141:44}>(move _44, const ZeroSized: {closure@src/nfa.rs:141:25: 141:44}) -> [return: bb27, unwind unreachable];"),
   ([], "_0 = <FilterMap<Enumerate<std::vec::IntoIter<bool>>, {closure@src/nfa.rs:141:25: 141:44}> as Iterator>::collect::<Vec<usize>>(move _43) -> [return: bb28, unwind unreachable];"),
   ([], "drop(_6) -> [return: bb29, unwind unreachable];"),
   ([], "return;")]⟩

def callbackCapture : Capture := ⟨52158, 52167,
  "fn nfa::<impl at src/nfa.rs:29:1: 29:9>::epsilon_closure::{closure#0}(_1: &mut {closure@src/nfa.rs:141:25: 141:44}, _2: (usize, bool)) -> std::option::Option<usize> {",
  [(["_3 = copy (_2.0: usize);", "_4 = copy (_2.1: bool);"], "_0 = core::bool::<impl bool>::then_some::<usize>(copy _4, copy _3) -> [return: bb1, unwind unreachable];"),
   ([], "return;")]⟩

def lenName := "Vec::<State>::len"
def marksName := "std::vec::from_elem::<bool>"
def stackName := "Vec::<usize>::new"
def initSeedsName := "<I as IntoIterator>::into_iter"
def nextSeedName := "<<I as IntoIterator>::IntoIter as Iterator>::next"
def stateName := "<Vec<State> as std::ops::Index<usize>>::index"
def initEdgesName := "<&Vec<usize> as IntoIterator>::into_iter"
def nextEdgeName := "<std::slice::Iter<'_, usize> as Iterator>::next"
def markName := "<Vec<bool> as std::ops::Index<usize>>::index"
def markMutName := "<Vec<bool> as IndexMut<usize>>::index_mut"
def pushName := "Vec::<usize>::push"
def popName := "Vec::<usize>::pop"
def markIterName := "<Vec<bool> as IntoIterator>::into_iter"
def enumerateName := "<std::vec::IntoIter<bool> as Iterator>::enumerate"
def filterName := "<Enumerate<std::vec::IntoIter<bool>> as Iterator>::filter_map::<usize, {closure@src/nfa.rs:141:25: 141:44}>"
def collectName := "<FilterMap<Enumerate<std::vec::IntoIter<bool>>, {closure@src/nfa.rs:141:25: 141:44}> as Iterator>::collect::<Vec<usize>>"
def callbackName := "core::bool::<impl bool>::then_some::<usize>"
def closureConst := "ZeroSized: {closure@src/nfa.rs:141:25: 141:44}"

def arg (base : Nat) (path : List Step := []) : Arg := .at ⟨base, path⟩
def set (dst : Nat) (rhs : Rhs) : Loc × Rhs := (⟨dst, []⟩, rhs)
def copyFrom (dst src : Nat) (path : List Step := []) : Loc × Rhs := set dst (.use (arg src path))
def borrow (dst src : Nat) (path : List Step := []) : Loc × Rhs := set dst (.ref ⟨src, path⟩)
def disc (dst src : Nat) : Loc × Rhs := set dst (.disc ⟨src, []⟩)
def call (dst : Nat) (callee : String) (args : List Arg) (next : Nat) : End :=
  .call ⟨dst, []⟩ callee args next

def code : List Code :=
  [⟨[borrow 5 1 [.deref, .field 0]], call 4 lenName [arg 5] 1⟩,
   ⟨[], call 3 marksName [.bool false, arg 4] 2⟩,
   ⟨[], call 6 stackName [] 3⟩,
   ⟨[], call 7 initSeedsName [arg 2] 4⟩,
   ⟨[copyFrom 8 7], .goto 5⟩,
   ⟨[borrow 10 8], call 9 nextSeedName [arg 10] 6⟩,
   ⟨[disc 11 9], .switch (arg 11) [(0, 9), (1, 8)] (some 7)⟩,
   ⟨[], .stop⟩,
   ⟨[copyFrom 12 9 [.variant "Some", .field 0], borrow 15 3], call 14 markName [arg 15, arg 12] 10⟩,
   ⟨[], .drop ⟨8, []⟩ 13⟩,
   ⟨[copyFrom 13 14 [.deref]], .switch (arg 13) [(0, 11)] (some 5)⟩,
   ⟨[borrow 17 3], call 16 markMutName [arg 17, arg 12] 12⟩,
   ⟨[(⟨16, [.deref]⟩, .use (.bool true)), borrow 19 6], call 18 pushName [arg 19, arg 12] 5⟩,
   ⟨[borrow 21 6], call 20 popName [arg 21] 14⟩,
   ⟨[disc 22 20], .switch (arg 22) [(1, 15), (0, 24)] (some 7)⟩,
   ⟨[copyFrom 23 20 [.variant "Some", .field 0], borrow 27 1 [.deref, .field 0]],
    call 26 stateName [arg 27, arg 23] 16⟩,
   ⟨[borrow 25 26 [.deref, .field 0]], call 24 initEdgesName [arg 25] 17⟩,
   ⟨[copyFrom 28 24], .goto 18⟩,
   ⟨[borrow 30 28], call 29 nextEdgeName [arg 30] 19⟩,
   ⟨[disc 31 29], .switch (arg 31) [(0, 13), (1, 20)] (some 7)⟩,
   ⟨[copyFrom 32 29 [.variant "Some", .field 0], borrow 35 3, copyFrom 36 32 [.deref]],
    call 34 markName [arg 35, arg 36] 21⟩,
   ⟨[copyFrom 33 34 [.deref]], .switch (arg 33) [(0, 22)] (some 18)⟩,
   ⟨[borrow 38 3, copyFrom 39 32 [.deref]], call 37 markMutName [arg 38, arg 39] 23⟩,
   ⟨[(⟨37, [.deref]⟩, .use (.bool true)), borrow 41 6, copyFrom 42 32 [.deref]],
    call 40 pushName [arg 41, arg 42] 18⟩,
   ⟨[copyFrom 46 3], call 45 markIterName [arg 46] 25⟩,
   ⟨[], call 44 enumerateName [arg 45] 26⟩,
   ⟨[], call 43 filterName [arg 44, .named closureConst] 27⟩,
   ⟨[], call 0 collectName [arg 43] 28⟩,
   ⟨[], .drop ⟨6, []⟩ 29⟩,
   ⟨[], .ret⟩]

def callbackCode : List Code :=
  [⟨[copyFrom 3 2 [.field 0], copyFrom 4 2 [.field 1]], call 0 callbackName [arg 4, arg 3] 1⟩,
   ⟨[], .ret⟩]

def check (image : Array String) : Bool :=
  capture.check image && callbackCapture.check image &&
    decide (compile capture.text = some code) && decide (compile callbackCapture.text = some callbackCode)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
#guard decide (compile capture.text = some code)

#guard decide (compile callbackCapture.text = some callbackCode)

end RegexRel.OneReader.NfaClosure
