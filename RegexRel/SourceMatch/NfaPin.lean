module

public import RegexRel.SourceMatch.Binding

/-!
# Typed control flow for the pinned NFA methods

This is a closed grammar. Only the eight rendered bodies can be admitted.
The block order determines the labels. Every target, including the invalid
discriminant and assertion successors, is part of rendering. The opaque
local declarations and assignment strings are matched losslessly. Their
Rust meaning is part of the reviewed frontend contract.
-/

@[expose] public section
namespace RegexRel.SourceMatch.NfaPin

inductive Exit where
  | call (operands : String) (next : Nat)
  | drop (place : String) (next : Nat)
  | guard (condition : String) (next : Nat)
  | jump (next : Nat)
  | boolean (place : String) (onZero nonzero : Nat)
  | tag (place : String) (first : Bool) (yes no invalid : Nat)
  | panic (operands : String)
  | dead
  | done

def Exit.targets : Exit → List Nat
  | .call _ k | .guard _ k | .drop _ k | .jump k => [k]
  | .boolean _ a b => [a,b]
  | .tag _ _ a b c => [a,b,c]
  | .dead | .done | .panic _ => []

def Exit.render : Exit → String
  | .call args k => args ++ " -> [return: bb" ++ toString k ++ ", unwind unreachable];"
  | .drop v k => "drop(" ++ v ++ ") -> [return: bb" ++ toString k ++ ", unwind unreachable];"
  | .guard c k => "assert(" ++ c ++ ") -> [success: bb" ++ toString k ++ ", unwind unreachable];"
  | .jump k => "goto -> bb" ++ toString k ++ ";"
  | .boolean p a b => "switchInt(" ++ p ++ ") -> [0: bb" ++ toString a ++
      ", otherwise: bb" ++ toString b ++ "];"
  | .tag p first a b c => "switchInt(" ++ p ++ ") -> [" ++
      (if first then "1" else "0") ++ ": bb" ++ toString a ++
      (if first then ", 0" else ", 1") ++ ": bb" ++ toString b ++
      ", otherwise: bb" ++ toString c ++ "];"
  | .panic args => args ++ " -> unwind unreachable;"
  | .dead => "unreachable;"
  | .done => "return;"

structure Block where
  locals : List String
  exit : Exit

def Block.render (idx : Nat) (b : Block) : String :=
  "    bb" ++ toString idx ++ ": {\n" ++
    String.join ((b.locals ++ [b.exit.render]).map fun s => "        " ++ s ++ "\n") ++ "    }\n"

structure Body where
  line : Nat
  signature : String
  declarations : String
  code : List Block

def Body.render (b : Body) : String :=
  b.signature ++ "\n" ++ b.declarations ++
    String.intercalate "\n" (b.code.mapIdx Block.render) ++ "}\n"

def body0 : Body where
  line := 51490
  signature := "fn nfa::<impl at src/nfa.rs:29:1: 29:9>::start_subset(_1: &Nfa) -> Vec<usize> {"
  declarations := r###"    debug self => _1;
    let mut _0: std::vec::Vec<usize>;
    let mut _2: [usize; 1];
    let mut _3: usize;

"###
  code := [
    ⟨["_3 = copy ((*_1).1: usize);", "_2 = [move _3];"], .call "_0 = Nfa::epsilon_closure::<[usize; 1]>(copy _1, move _2)" 1⟩,
    ⟨[], .done⟩]

def body1 : Body where
  line := 51939
  signature := "fn nfa::<impl at src/nfa.rs:29:1: 29:9>::epsilon_closure(_1: &Nfa, _2: I) -> Vec<usize> {"
  declarations := r###"    debug self => _1;
    debug initial => _2;
    let mut _0: std::vec::Vec<usize>;
    let mut _3: std::vec::Vec<bool>;
    let mut _4: usize;
    let mut _5: &std::vec::Vec<nfa::State>;
    let mut _7: <I as std::iter::IntoIterator>::IntoIter;
    let mut _9: std::option::Option<usize>;
    let mut _10: &mut <I as std::iter::IntoIterator>::IntoIter;
    let mut _11: isize;
    let mut _13: bool;
    let mut _14: &bool;
    let mut _15: &std::vec::Vec<bool>;
    let mut _16: &mut bool;
    let mut _17: &mut std::vec::Vec<bool>;
    let _18: ();
    let mut _19: &mut std::vec::Vec<usize>;
    let mut _20: std::option::Option<usize>;
    let mut _21: &mut std::vec::Vec<usize>;
    let mut _22: isize;
    let mut _24: std::slice::Iter<'_, usize>;
    let mut _25: &std::vec::Vec<usize>;
    let _26: &nfa::State;
    let mut _27: &std::vec::Vec<nfa::State>;
    let mut _29: std::option::Option<&usize>;
    let mut _30: &mut std::slice::Iter<'_, usize>;
    let mut _31: isize;
    let mut _33: bool;
    let mut _34: &bool;
    let mut _35: &std::vec::Vec<bool>;
    let mut _36: usize;
    let mut _37: &mut bool;
    let mut _38: &mut std::vec::Vec<bool>;
    let mut _39: usize;
    let _40: ();
    let mut _41: &mut std::vec::Vec<usize>;
    let mut _42: usize;
    let mut _43: std::iter::FilterMap<std::iter::Enumerate<std::vec::IntoIter<bool>>, {closure@src/nfa.rs:141:25: 141:44}>;
    let mut _44: std::iter::Enumerate<std::vec::IntoIter<bool>>;
    let mut _45: std::vec::IntoIter<bool>;
    let mut _46: std::vec::Vec<bool>;
    scope 1 {
        debug visited => _3;
        let mut _6: std::vec::Vec<usize>;
        scope 2 {
            debug stack => _6;
            let mut _8: <I as std::iter::IntoIterator>::IntoIter;
            scope 3 {
                debug iter => _8;
                let _12: usize;
                scope 4 {
                    debug state => _12;
                }
            }
            scope 5 {
                debug state => _23;
                let _23: usize;
                let mut _28: std::slice::Iter<'_, usize>;
                scope 6 {
                    debug iter => _28;
                    let _32: &usize;
                    scope 7 {
                        debug target => _32;
                    }
                }
            }
        }
    }

"###
  code := [
    ⟨["_5 = &((*_1).0: std::vec::Vec<nfa::State>);"], .call "_4 = Vec::<State>::len(move _5)" 1⟩,
    ⟨[], .call "_3 = std::vec::from_elem::<bool>(const false, move _4)" 2⟩,
    ⟨[], .call "_6 = Vec::<usize>::new()" 3⟩,
    ⟨[], .call "_7 = <I as IntoIterator>::into_iter(copy _2)" 4⟩,
    ⟨["_8 = move _7;"], .jump 5⟩,
    ⟨["_10 = &mut _8;"], .call "_9 = <<I as IntoIterator>::IntoIter as Iterator>::next(copy _10)" 6⟩,
    ⟨["_11 = discriminant(_9);"], .tag "move _11" false 9 8 7⟩,
    ⟨[], .dead⟩,
    ⟨["_12 = copy ((_9 as Some).0: usize);", "_15 = &_3;"], .call "_14 = <Vec<bool> as std::ops::Index<usize>>::index(move _15, copy _12)" 10⟩,
    ⟨[], .drop "_8" 13⟩,
    ⟨["_13 = copy (*_14);"], .boolean "move _13" 11 5⟩,
    ⟨["_17 = &mut _3;"], .call "_16 = <Vec<bool> as IndexMut<usize>>::index_mut(move _17, copy _12)" 12⟩,
    ⟨["(*_16) = const true;", "_19 = &mut _6;"], .call "_18 = Vec::<usize>::push(move _19, copy _12)" 5⟩,
    ⟨["_21 = &mut _6;"], .call "_20 = Vec::<usize>::pop(move _21)" 14⟩,
    ⟨["_22 = discriminant(_20);"], .tag "move _22" true 15 24 7⟩,
    ⟨["_23 = copy ((_20 as Some).0: usize);", "_27 = &((*_1).0: std::vec::Vec<nfa::State>);"], .call "_26 = <Vec<State> as std::ops::Index<usize>>::index(move _27, copy _23)" 16⟩,
    ⟨["_25 = &((*_26).0: std::vec::Vec<usize>);"], .call "_24 = <&Vec<usize> as IntoIterator>::into_iter(move _25)" 17⟩,
    ⟨["_28 = move _24;"], .jump 18⟩,
    ⟨["_30 = &mut _28;"], .call "_29 = <std::slice::Iter<'_, usize> as Iterator>::next(copy _30)" 19⟩,
    ⟨["_31 = discriminant(_29);"], .tag "move _31" false 13 20 7⟩,
    ⟨["_32 = copy ((_29 as Some).0: &usize);", "_35 = &_3;", "_36 = copy (*_32);"], .call "_34 = <Vec<bool> as std::ops::Index<usize>>::index(move _35, move _36)" 21⟩,
    ⟨["_33 = copy (*_34);"], .boolean "move _33" 22 18⟩,
    ⟨["_38 = &mut _3;", "_39 = copy (*_32);"], .call "_37 = <Vec<bool> as IndexMut<usize>>::index_mut(move _38, move _39)" 23⟩,
    ⟨["(*_37) = const true;", "_41 = &mut _6;", "_42 = copy (*_32);"], .call "_40 = Vec::<usize>::push(move _41, move _42)" 18⟩,
    ⟨["_46 = move _3;"], .call "_45 = <Vec<bool> as IntoIterator>::into_iter(move _46)" 25⟩,
    ⟨[], .call "_44 = <std::vec::IntoIter<bool> as Iterator>::enumerate(move _45)" 26⟩,
    ⟨[], .call "_43 = <Enumerate<std::vec::IntoIter<bool>> as Iterator>::filter_map::<usize, {closure@src/nfa.rs:141:25: 141:44}>(move _44, const ZeroSized: {closure@src/nfa.rs:141:25: 141:44})" 27⟩,
    ⟨[], .call "_0 = <FilterMap<Enumerate<std::vec::IntoIter<bool>>, {closure@src/nfa.rs:141:25: 141:44}> as Iterator>::collect::<Vec<usize>>(move _43)" 28⟩,
    ⟨[], .drop "_6" 29⟩,
    ⟨[], .done⟩]

def body2 : Body where
  line := 52158
  signature := "fn nfa::<impl at src/nfa.rs:29:1: 29:9>::epsilon_closure::{closure#0}(_1: &mut {closure@src/nfa.rs:141:25: 141:44}, _2: (usize, bool)) -> std::option::Option<usize> {"
  declarations := r###"    let mut _0: std::option::Option<usize>;
    let _3: usize;
    let _4: bool;
    scope 1 {
        debug state => _3;
        debug included => _4;
    }

"###
  code := [
    ⟨["_3 = copy (_2.0: usize);", "_4 = copy (_2.1: bool);"], .call "_0 = core::bool::<impl bool>::then_some::<usize>(copy _4, copy _3)" 1⟩,
    ⟨[], .done⟩]

def body3 : Body where
  line := 51507
  signature := "fn nfa::<impl at src/nfa.rs:29:1: 29:9>::step(_1: &Nfa, _2: &[usize], _3: char) -> Vec<usize> {"
  declarations := r###"    debug self => _1;
    debug subset => _2;
    debug ch => _3;
    let mut _0: std::vec::Vec<usize>;
    let mut _4: std::vec::Vec<bool>;
    let mut _5: usize;
    let mut _6: &std::vec::Vec<nfa::State>;
    let mut _8: std::slice::Iter<'_, usize>;
    let mut _10: std::option::Option<&usize>;
    let mut _11: &mut std::slice::Iter<'_, usize>;
    let mut _12: isize;
    let mut _14: std::slice::Iter<'_, nfa::Transition>;
    let mut _15: &std::vec::Vec<nfa::Transition>;
    let _16: &nfa::State;
    let mut _17: &std::vec::Vec<nfa::State>;
    let mut _18: usize;
    let mut _20: std::option::Option<&nfa::Transition>;
    let mut _21: &mut std::slice::Iter<'_, nfa::Transition>;
    let mut _22: isize;
    let mut _24: bool;
    let mut _25: &charset::CharSet;
    let mut _26: bool;
    let mut _27: &bool;
    let mut _28: &std::vec::Vec<bool>;
    let mut _29: usize;
    let mut _30: &mut bool;
    let mut _31: &mut std::vec::Vec<bool>;
    let mut _32: usize;
    let _33: ();
    let mut _34: &mut std::vec::Vec<usize>;
    let mut _35: usize;
    let mut _36: std::vec::Vec<usize>;
    scope 1 {
        debug seen => _4;
        let mut _7: std::vec::Vec<usize>;
        scope 2 {
            debug targets => _7;
            let mut _9: std::slice::Iter<'_, usize>;
            scope 3 {
                debug iter => _9;
                let _13: &usize;
                scope 4 {
                    debug state_id => _13;
                    let mut _19: std::slice::Iter<'_, nfa::Transition>;
                    scope 5 {
                        debug iter => _19;
                        let _23: &nfa::Transition;
                        scope 6 {
                            debug transition => _23;
                        }
                    }
                }
            }
        }
    }

"###
  code := [
    ⟨["_6 = &((*_1).0: std::vec::Vec<nfa::State>);"], .call "_5 = Vec::<State>::len(move _6)" 1⟩,
    ⟨[], .call "_4 = std::vec::from_elem::<bool>(const false, move _5)" 2⟩,
    ⟨[], .call "_7 = Vec::<usize>::new()" 3⟩,
    ⟨[], .call "_8 = <&[usize] as IntoIterator>::into_iter(copy _2)" 4⟩,
    ⟨["_9 = move _8;"], .jump 5⟩,
    ⟨["_11 = &mut _9;"], .call "_10 = <std::slice::Iter<'_, usize> as Iterator>::next(copy _11)" 6⟩,
    ⟨["_12 = discriminant(_10);"], .tag "move _12" false 9 8 7⟩,
    ⟨[], .dead⟩,
    ⟨["_13 = copy ((_10 as Some).0: &usize);", "_17 = &((*_1).0: std::vec::Vec<nfa::State>);", "_18 = copy (*_13);"], .call "_16 = <Vec<State> as std::ops::Index<usize>>::index(move _17, move _18)" 10⟩,
    ⟨["_36 = move _7;"], .call "_0 = Nfa::epsilon_closure::<Vec<usize>>(copy _1, move _36)" 20⟩,
    ⟨["_15 = &((*_16).1: std::vec::Vec<nfa::Transition>);"], .call "_14 = <&Vec<Transition> as IntoIterator>::into_iter(move _15)" 11⟩,
    ⟨["_19 = move _14;"], .jump 12⟩,
    ⟨["_21 = &mut _19;"], .call "_20 = <std::slice::Iter<'_, Transition> as Iterator>::next(copy _21)" 13⟩,
    ⟨["_22 = discriminant(_20);"], .tag "move _22" false 5 14 7⟩,
    ⟨["_23 = copy ((_20 as Some).0: &nfa::Transition);", "_25 = &((*_23).0: charset::CharSet);"], .call "_24 = CharSet::contains(move _25, copy _3)" 15⟩,
    ⟨[], .boolean "move _24" 12 16⟩,
    ⟨["_28 = &_4;", "_29 = copy ((*_23).1: usize);"], .call "_27 = <Vec<bool> as std::ops::Index<usize>>::index(move _28, move _29)" 17⟩,
    ⟨["_26 = copy (*_27);"], .boolean "move _26" 18 12⟩,
    ⟨["_31 = &mut _4;", "_32 = copy ((*_23).1: usize);"], .call "_30 = <Vec<bool> as IndexMut<usize>>::index_mut(move _31, move _32)" 19⟩,
    ⟨["(*_30) = const true;", "_34 = &mut _7;", "_35 = copy ((*_23).1: usize);"], .call "_33 = Vec::<usize>::push(move _34, move _35)" 12⟩,
    ⟨[], .drop "_4" 21⟩,
    ⟨[], .done⟩]

def body4 : Body where
  line := 51675
  signature := "fn nfa::<impl at src/nfa.rs:29:1: 29:9>::is_accepting(_1: &Nfa, _2: &[usize]) -> bool {"
  declarations := r###"    debug self => _1;
    debug subset => _2;
    let mut _0: bool;
    let mut _3: bool;
    let mut _4: &mut std::slice::Windows<'_, usize>;
    let mut _5: std::slice::Windows<'_, usize>;
    let _6: !;
    let mut _7: std::fmt::Arguments<'_>;
    let mut _8: &std::result::Result<usize, usize>;
    let _9: std::result::Result<usize, usize>;
    let _10: &usize;

"###
  code := [
    ⟨[], .call "_5 = core::slice::<impl [usize]>::windows(copy _2, const 2_usize)" 1⟩,
    ⟨["_4 = &mut _5;"], .call "_3 = <Windows<'_, usize> as Iterator>::all::<{closure@src/nfa.rs:92:35: 92:43}>(move _4, const ZeroSized: {closure@src/nfa.rs:92:35: 92:43})" 2⟩,
    ⟨[], .boolean "move _3" 3 5⟩,
    ⟨[], .call "_7 = Arguments::<'_>::from_str(const \"NFA subsets must be sorted and duplicate-free\")" 4⟩,
    ⟨[], .panic "_6 = panic_fmt(move _7)"⟩,
    ⟨["_10 = &((*_1).2: usize);"], .call "_9 = core::slice::<impl [usize]>::binary_search(copy _2, copy _10)" 6⟩,
    ⟨["_8 = &_9;"], .call "_0 = Result::<usize, usize>::is_ok(move _8)" 7⟩,
    ⟨[], .done⟩]

def body5 : Body where
  line := 51730
  signature := "fn nfa::<impl at src/nfa.rs:29:1: 29:9>::is_accepting::{closure#0}(_1: &mut {closure@src/nfa.rs:92:35: 92:43}, _2: &[usize]) -> bool {"
  declarations := r###"    debug window => _2;
    let mut _0: bool;
    let mut _3: usize;
    let _4: usize;
    let mut _5: usize;
    let mut _6: bool;
    let mut _7: usize;
    let _8: usize;
    let mut _9: usize;
    let mut _10: bool;

"###
  code := [
    ⟨["_4 = const 0_usize;", "_5 = PtrMetadata(copy _2);", "_6 = Lt(copy _4, copy _5);"], .guard "move _6, \"index out of bounds: the length is {} but the index is {}\", move _5, copy _4" 1⟩,
    ⟨["_3 = copy (*_2)[_4];", "_8 = const 1_usize;", "_9 = PtrMetadata(copy _2);", "_10 = Lt(copy _8, copy _9);"], .guard "move _10, \"index out of bounds: the length is {} but the index is {}\", move _9, copy _8" 2⟩,
    ⟨["_7 = copy (*_2)[_8];", "_0 = Lt(move _3, move _7);"], .done⟩]

def body6 : Body where
  line := 51832
  signature := "fn nfa::<impl at src/nfa.rs:29:1: 29:9>::matches(_1: &Nfa, _2: &str) -> bool {"
  declarations := r###"    debug self => _1;
    debug input => _2;
    let mut _0: bool;
    let mut _3: std::vec::Vec<usize>;
    let mut _4: std::str::Chars<'_>;
    let mut _5: std::str::Chars<'_>;
    let mut _7: std::option::Option<char>;
    let mut _8: &mut std::str::Chars<'_>;
    let mut _9: isize;
    let mut _11: std::vec::Vec<usize>;
    let _12: &[usize];
    let _13: &std::vec::Vec<usize>;
    let mut _14: bool;
    let mut _15: &std::vec::Vec<usize>;
    let _16: &[usize];
    let _17: &std::vec::Vec<usize>;
    scope 1 {
        debug subset => _3;
        let mut _6: std::str::Chars<'_>;
        scope 2 {
            debug iter => _6;
            let _10: char;
            scope 3 {
                debug ch => _10;
            }
        }
    }

"###
  code := [
    ⟨[], .call "_3 = Nfa::start_subset(copy _1)" 1⟩,
    ⟨[], .call "_5 = core::str::<impl str>::chars(copy _2)" 2⟩,
    ⟨[], .call "_4 = <Chars<'_> as IntoIterator>::into_iter(move _5)" 3⟩,
    ⟨["_6 = move _4;"], .jump 4⟩,
    ⟨["_8 = &mut _6;"], .call "_7 = <Chars<'_> as Iterator>::next(copy _8)" 5⟩,
    ⟨["_9 = discriminant(_7);"], .tag "move _9" false 8 7 6⟩,
    ⟨[], .dead⟩,
    ⟨["_10 = copy ((_7 as Some).0: char);", "_13 = &_3;"], .call "_12 = <Vec<usize> as Deref>::deref(copy _13)" 9⟩,
    ⟨["_17 = &_3;"], .call "_16 = <Vec<usize> as Deref>::deref(copy _17)" 14⟩,
    ⟨[], .call "_11 = Nfa::step(copy _1, copy _12, copy _10)" 10⟩,
    ⟨[], .drop "_3" 11⟩,
    ⟨["_3 = move _11;", "_15 = &_3;"], .call "_14 = Vec::<usize>::is_empty(move _15)" 12⟩,
    ⟨[], .boolean "move _14" 4 13⟩,
    ⟨["_0 = const false;"], .drop "_3" 16⟩,
    ⟨[], .call "_0 = Nfa::is_accepting(copy _1, copy _16)" 15⟩,
    ⟨[], .drop "_3" 16⟩,
    ⟨[], .done⟩]

def body7 : Body where
  line := 6609
  signature := "fn nfa_match_input(_1: &Nfa, _2: &str, _3: &Config) -> BackendResult {"
  declarations := r###"    debug nfa => _1;
    debug input => _2;
    debug config => _3;
    let mut _0: analysis::BackendResult;
    let _4: std::time::Instant;
    let mut _6: u64;
    let _9: bool;
    let mut _10: &mut std::collections::HashSet<std::vec::Vec<usize>>;
    let mut _11: std::vec::Vec<usize>;
    let mut _12: &std::vec::Vec<usize>;
    let mut _14: std::str::Chars<'_>;
    let mut _15: std::str::Chars<'_>;
    let mut _17: std::option::Option<char>;
    let mut _18: &mut std::str::Chars<'_>;
    let mut _19: isize;
    let mut _21: bool;
    let mut _22: &std::time::Duration;
    let _23: std::time::Duration;
    let mut _24: &std::time::Instant;
    let mut _25: &std::time::Duration;
    let mut _26: analysis::BackendStatus;
    let mut _27: std::option::Option<std::string::String>;
    let mut _28: std::option::Option<std::string::String>;
    let mut _29: usize;
    let mut _30: &std::collections::HashSet<std::vec::Vec<usize>>;
    let mut _31: usize;
    let mut _32: u128;
    let mut _33: &std::time::Duration;
    let _34: std::time::Duration;
    let mut _35: &std::time::Instant;
    let mut _36: (usize, bool);
    let _38: &[usize];
    let _39: &std::vec::Vec<usize>;
    let mut _40: bool;
    let mut _41: &std::collections::HashSet<std::vec::Vec<usize>>;
    let _42: &std::vec::Vec<usize>;
    let mut _43: bool;
    let mut _44: usize;
    let mut _45: &std::collections::HashSet<std::vec::Vec<usize>>;
    let mut _46: usize;
    let mut _47: analysis::BackendStatus;
    let mut _48: std::option::Option<std::string::String>;
    let mut _49: std::option::Option<std::string::String>;
    let mut _50: usize;
    let mut _51: &std::collections::HashSet<std::vec::Vec<usize>>;
    let mut _52: usize;
    let mut _53: u128;
    let mut _54: &std::time::Duration;
    let _55: std::time::Duration;
    let mut _56: &std::time::Instant;
    let _57: bool;
    let mut _58: &mut std::collections::HashSet<std::vec::Vec<usize>>;
    let mut _59: std::vec::Vec<usize>;
    let mut _60: &std::vec::Vec<usize>;
    let mut _61: std::vec::Vec<usize>;
    let mut _63: &std::time::Duration;
    let _64: std::time::Duration;
    let mut _65: &std::time::Instant;
    let mut _66: bool;
    let _67: &[usize];
    let _68: &std::vec::Vec<usize>;
    let mut _69: analysis::BackendStatus;
    let mut _70: std::option::Option<std::string::String>;
    let mut _71: std::string::String;
    let mut _72: std::option::Option<std::string::String>;
    let mut _73: std::string::String;
    let mut _74: &str;
    let mut _75: usize;
    let mut _76: &std::collections::HashSet<std::vec::Vec<usize>>;
    let mut _77: usize;
    let mut _78: analysis::BackendStatus;
    let mut _79: std::option::Option<std::string::String>;
    let mut _80: std::option::Option<std::string::String>;
    let mut _81: usize;
    let mut _82: &std::collections::HashSet<std::vec::Vec<usize>>;
    let mut _83: usize;
    scope 1 {
        debug started => _4;
        let _5: std::time::Duration;
        scope 2 {
            debug deadline => _5;
            let mut _7: std::vec::Vec<usize>;
            scope 3 {
                debug subset => _7;
                let mut _8: std::collections::HashSet<std::vec::Vec<usize>>;
                scope 4 {
                    debug seen => _8;
                    let mut _13: usize;
                    scope 5 {
                        debug generated => _13;
                        let mut _16: std::str::Chars<'_>;
                        let _62: u128;
                        scope 6 {
                            debug iter => _16;
                            let _20: char;
                            scope 7 {
                                debug ch => _20;
                                let _37: std::vec::Vec<usize>;
                                scope 8 {
                                    debug next => _37;
                                }
                            }
                        }
                        scope 9 {
                            debug analysis_ms => _62;
                        }
                    }
                }
            }
        }
    }

"###
  code := [
    ⟨[], .call "_4 = Instant::now()" 1⟩,
    ⟨["_6 = copy ((*_3).2: u64);"], .call "_5 = Duration::from_millis(move _6)" 2⟩,
    ⟨[], .call "_7 = Nfa::start_subset(copy _1)" 3⟩,
    ⟨[], .call "_8 = HashSet::<Vec<usize>>::new()" 4⟩,
    ⟨["_10 = &mut _8;", "_12 = &_7;"], .call "_11 = <Vec<usize> as Clone>::clone(move _12)" 5⟩,
    ⟨[], .call "_9 = HashSet::<Vec<usize>>::insert(move _10, move _11)" 6⟩,
    ⟨["_13 = const 0_usize;"], .call "_15 = core::str::<impl str>::chars(copy _2)" 7⟩,
    ⟨[], .call "_14 = <Chars<'_> as IntoIterator>::into_iter(move _15)" 8⟩,
    ⟨["_16 = move _14;"], .jump 9⟩,
    ⟨["_18 = &mut _16;"], .call "_17 = <Chars<'_> as Iterator>::next(copy _18)" 10⟩,
    ⟨["_19 = discriminant(_17);"], .tag "move _19" false 13 12 11⟩,
    ⟨[], .dead⟩,
    ⟨["_20 = copy ((_17 as Some).0: char);", "_24 = &_4;"], .call "_23 = Instant::elapsed(move _24)" 14⟩,
    ⟨["_65 = &_4;"], .call "_64 = Instant::elapsed(move _65)" 35⟩,
    ⟨["_22 = &_23;", "_25 = &_5;"], .call "_21 = <Duration as PartialOrd>::ge(move _22, move _25)" 15⟩,
    ⟨[], .boolean "move _21" 20 16⟩,
    ⟨["_26 = BackendStatus::Timeout;", "_27 = std::option::Option::<std::string::String>::None;", "_28 = std::option::Option::<std::string::String>::None;", "_30 = &_8;"], .call "_29 = HashSet::<Vec<usize>>::len(move _30)" 17⟩,
    ⟨["_31 = copy _13;", "_35 = &_4;"], .call "_34 = Instant::elapsed(move _35)" 18⟩,
    ⟨["_33 = &_34;"], .call "_32 = Duration::as_millis(move _33)" 19⟩,
    ⟨["_0 = BackendResult { status: move _26, witness: move _27, relation: move _28, visited_states: move _29, generated_transitions: move _31, analysis_ms: move _32, witness_extraction_ms: const 0_u128 };"], .jump 47⟩,
    ⟨["_36 = AddWithOverflow(copy _13, const 1_usize);"], .guard "!move (_36.1: bool), \"attempt to compute `{} + {}`, which would overflow\", copy _13, const 1_usize" 21⟩,
    ⟨["_13 = move (_36.0: usize);", "_39 = &_7;"], .call "_38 = <Vec<usize> as Deref>::deref(copy _39)" 22⟩,
    ⟨[], .call "_37 = Nfa::step(copy _1, copy _38, copy _20)" 23⟩,
    ⟨["_41 = &_8;", "_42 = &_37;"], .call "_40 = HashSet::<Vec<usize>>::contains::<Vec<usize>>(move _41, copy _42)" 24⟩,
    ⟨[], .boolean "move _40" 25 33⟩,
    ⟨["_45 = &_8;"], .call "_44 = HashSet::<Vec<usize>>::len(move _45)" 26⟩,
    ⟨["_46 = copy ((*_3).1: usize);", "_43 = Ge(move _44, move _46);"], .boolean "move _43" 31 27⟩,
    ⟨["_47 = BackendStatus::StateLimit;", "_48 = std::option::Option::<std::string::String>::None;", "_49 = std::option::Option::<std::string::String>::None;", "_51 = &_8;"], .call "_50 = HashSet::<Vec<usize>>::len(move _51)" 28⟩,
    ⟨["_52 = copy _13;", "_56 = &_4;"], .call "_55 = Instant::elapsed(move _56)" 29⟩,
    ⟨["_54 = &_55;"], .call "_53 = Duration::as_millis(move _54)" 30⟩,
    ⟨["_0 = BackendResult { status: move _47, witness: move _48, relation: move _49, visited_states: move _50, generated_transitions: move _52, analysis_ms: move _53, witness_extraction_ms: const 0_u128 };"], .drop "_37" 47⟩,
    ⟨["_58 = &mut _8;", "_60 = &_37;"], .call "_59 = <Vec<usize> as Clone>::clone(move _60)" 32⟩,
    ⟨[], .call "_57 = HashSet::<Vec<usize>>::insert(move _58, move _59)" 33⟩,
    ⟨["_61 = move _37;"], .drop "_7" 34⟩,
    ⟨["_7 = move _61;"], .jump 9⟩,
    ⟨["_63 = &_64;"], .call "_62 = Duration::as_millis(move _63)" 36⟩,
    ⟨["_68 = &_7;"], .call "_67 = <Vec<usize> as Deref>::deref(copy _68)" 37⟩,
    ⟨[], .call "_66 = Nfa::is_accepting(copy _1, copy _67)" 38⟩,
    ⟨[], .boolean "move _66" 43 39⟩,
    ⟨["_69 = BackendStatus::Found;"], .call "_71 = <str as ToOwned>::to_owned(copy _2)" 40⟩,
    ⟨["_70 = std::option::Option::<std::string::String>::Some(move _71);", "_74 = const report::relation::IN_LANGUAGE;"], .call "_73 = <str as ToOwned>::to_owned(move _74)" 41⟩,
    ⟨["_72 = std::option::Option::<std::string::String>::Some(move _73);", "_76 = &_8;"], .call "_75 = HashSet::<Vec<usize>>::len(move _76)" 42⟩,
    ⟨["_77 = copy _13;", "_0 = BackendResult { status: move _69, witness: move _70, relation: move _72, visited_states: move _75, generated_transitions: move _77, analysis_ms: copy _62, witness_extraction_ms: const 0_u128 };"], .jump 45⟩,
    ⟨["_78 = BackendStatus::Exhausted;", "_79 = std::option::Option::<std::string::String>::None;", "_80 = std::option::Option::<std::string::String>::None;", "_82 = &_8;"], .call "_81 = HashSet::<Vec<usize>>::len(move _82)" 44⟩,
    ⟨["_83 = copy _13;", "_0 = BackendResult { status: move _78, witness: move _79, relation: move _80, visited_states: move _81, generated_transitions: move _83, analysis_ms: copy _62, witness_extraction_ms: const 0_u128 };"], .jump 45⟩,
    ⟨[], .drop "_8" 46⟩,
    ⟨[], .drop "_7" 49⟩,
    ⟨[], .drop "_8" 48⟩,
    ⟨[], .drop "_7" 49⟩,
    ⟨[], .done⟩]

def bodies : List Body := [body0, body1, body2, body3, body4, body5, body6, body7]

def succ (id bb : Nat) : List Nat :=
  (((bodies[id]?).bind fun b => b.code[bb]?).map (·.exit.targets)).getD []

def closed (b : Body) : Bool := b.code.all fun k => k.exit.targets.all (· < b.code.length)

set_option maxHeartbeats 800000 in
theorem complete :
    bodies.map (·.code.length) = [2,30,2,22,8,3,17,50] ∧ bodies.all closed = true := by
  decide +kernel

theorem target_in_range {b : Body} (member : b ∈ bodies) {block : Block}
    (atBlock : block ∈ b.code) {target : Nat} (edge : target ∈ block.exit.targets) :
    target < b.code.length := by
  have h := List.all_eq_true.mp complete.2 b member
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h block atBlock) target edge)

end RegexRel.SourceMatch.NfaPin
