module

public import RegexRel.SourceRelation.Checked.StartupRoute

/-! The benchmark branch before Clap. The checked blocks select the final
argument, strip header lines, tokenize the remaining scalars and replace the
last argument. Both captures share this branch. Filesystem probing, the
read-to-string result and its error Display, Clap, and normal allocation
and I/O returns are service boundaries. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.FailureRoute

open SourceMatch
open SourceMatch.Trust.LexicalRoute (bytes shortLiteral)
open SourceMatch.Emit (Script play)
open MatchRelG3CliEndpoint (Format)

def reservedNames : StartupRoute.Body :=
  ⟨r###"const RESERVED_SUBCOMMAND_NAMES: [&str; 7] = {"###, r###"    bb0: {
        _0 = [const "empty", const "match", const "overlap", const "includes", const "equivalent", const "syntax", const "draw"];
        return;
    }
"###⟩

def reservedRef : StartupRoute.Body :=
  ⟨r###"const expand_benchmark_file::promoted[0]: &[&str; 7] = {"###, r###"    bb0: {
        _1 = const RESERVED_SUBCOMMAND_NAMES;
        _0 = &_1;
        return;
    }
"###⟩

def expandBody : StartupRoute.Body :=
  ⟨r###"fn expand_benchmark_file(_1: &[std::string::String]) -> Result<Option<Vec<std::string::String>>, std::string::String> {"###, r###"    bb0: {
        _3 = PtrMetadata(copy _1);
        _2 = Lt(move _3, const 2_usize);
        switchInt(move _2) -> [0: bb2, otherwise: bb1];
    }

    bb1: {
        _4 = Option::<Vec<std::string::String>>::None;
        _0 = Result::<Option<Vec<std::string::String>>, std::string::String>::Ok(move _4);
        goto -> bb45;
    }

    bb2: {
        _6 = core::slice::<impl [std::string::String]>::last(copy _1) -> [return: bb3, unwind unreachable];
    }

    bb3: {
        _5 = Option::<&std::string::String>::unwrap(move _6) -> [return: bb4, unwind unreachable];
    }

    bb4: {
        _9 = const expand_benchmark_file::promoted[0];
        _8 = move _9 as &[&str] (PointerCoercion(Unsize, Implicit));
        _11 = std::string::String::as_str(copy _5) -> [return: bb5, unwind unreachable];
    }

    bb5: {
        _10 = &_11;
        _7 = core::slice::<impl [&str]>::contains(move _8, copy _10) -> [return: bb6, unwind unreachable];
    }

    bb6: {
        switchInt(move _7) -> [0: bb8, otherwise: bb7];
    }

    bb7: {
        _12 = Option::<Vec<std::string::String>>::None;
        _0 = Result::<Option<Vec<std::string::String>>, std::string::String>::Ok(move _12);
        goto -> bb45;
    }

    bb8: {
        _14 = Path::new::<std::string::String>(copy _5) -> [return: bb9, unwind unreachable];
    }

    bb9: {
        _13 = Path::is_file(copy _14) -> [return: bb10, unwind unreachable];
    }

    bb10: {
        switchInt(move _13) -> [0: bb12, otherwise: bb11];
    }

    bb11: {
        _19 = std::fs::read_to_string::<&std::string::String>(copy _5) -> [return: bb13, unwind unreachable];
    }

    bb12: {
        _15 = Option::<Vec<std::string::String>>::None;
        _0 = Result::<Option<Vec<std::string::String>>, std::string::String>::Ok(move _15);
        goto -> bb45;
    }

    bb13: {
        _21 = &_5;
        _20 = {closure@src/main.rs:325:18: 325:25} { candidate: move _21 };
        _18 = Result::<std::string::String, std::io::Error>::map_err::<std::string::String, {closure@src/main.rs:325:18: 325:25}>(move _19, move _20) -> [return: bb14, unwind unreachable];
    }

    bb14: {
        _17 = <Result<std::string::String, std::string::String> as Try>::branch(move _18) -> [return: bb15, unwind unreachable];
    }

    bb15: {
        _22 = discriminant(_17);
        switchInt(move _22) -> [0: bb17, 1: bb18, otherwise: bb16];
    }

    bb16: {
        unreachable;
    }

    bb17: {
        _24 = move ((_17 as Continue).0: std::string::String);
        _16 = move _24;
        _27 = &_16;
        _26 = <std::string::String as Deref>::deref(copy _27) -> [return: bb19, unwind unreachable];
    }

    bb18: {
        _23 = move ((_17 as Break).0: std::result::Result<!, std::string::String>);
        _0 = <Result<Option<Vec<std::string::String>>, std::string::String> as FromResidual<Result<!, std::string::String>>>::from_residual(copy _23) -> [return: bb45, unwind unreachable];
    }

    bb19: {
        _25 = strip_comment_lines(copy _26) -> [return: bb20, unwind unreachable];
    }

    bb20: {
        _33 = &_25;
        _32 = <std::string::String as Deref>::deref(copy _33) -> [return: bb21, unwind unreachable];
    }

    bb21: {
        _31 = tokenize_args(copy _32) -> [return: bb22, unwind unreachable];
    }

    bb22: {
        _35 = &_5;
        _34 = {closure@src/main.rs:328:18: 328:25} { candidate: move _35 };
        _30 = Result::<Vec<std::string::String>, std::string::String>::map_err::<std::string::String, {closure@src/main.rs:328:18: 328:25}>(move _31, move _34) -> [return: bb23, unwind unreachable];
    }

    bb23: {
        _29 = <Result<Vec<std::string::String>, std::string::String> as Try>::branch(move _30) -> [return: bb24, unwind unreachable];
    }

    bb24: {
        _36 = discriminant(_29);
        switchInt(move _36) -> [0: bb25, 1: bb26, otherwise: bb16];
    }

    bb25: {
        _38 = move ((_29 as Continue).0: std::vec::Vec<std::string::String>);
        _28 = move _38;
        _40 = &_28;
        _39 = Vec::<std::string::String>::is_empty(move _40) -> [return: bb27, unwind unreachable];
    }

    bb26: {
        _37 = move ((_29 as Break).0: std::result::Result<!, std::string::String>);
        _0 = <Result<Option<Vec<std::string::String>>, std::string::String> as FromResidual<Result<!, std::string::String>>>::from_residual(copy _37) -> [return: bb43, unwind unreachable];
    }

    bb27: {
        switchInt(move _39) -> [0: bb33, otherwise: bb28];
    }

    bb28: {
        _45 = &_5;
        _44 = (move _45,);
        _70 = no_retag copy (_44.0: &&std::string::String);
        _47 = core::fmt::rt::Argument::<'_>::new_display::<&std::string::String>(copy _70) -> [return: bb29, unwind unreachable];
    }

    bb29: {
        _46 = [move _47];
        _48 = const b"\x10benchmark file \'\xc0:\' has no command left after stripping comment/header lines\x00";
        _49 = &_46;
        _43 = Arguments::<'_>::new::<78, 1>(move _48, copy _49) -> [return: bb30, unwind unreachable];
    }

    bb30: {
        _42 = format(move _43) -> [return: bb31, unwind unreachable];
    }

    bb31: {
        _41 = must_use::<std::string::String>(move _42) -> [return: bb32, unwind unreachable];
    }

    bb32: {
        _0 = Result::<Option<Vec<std::string::String>>, std::string::String>::Err(move _41);
        drop(_28) -> [return: bb43, unwind unreachable];
    }

    bb33: {
        _53 = PtrMetadata(copy _1);
        _54 = SubWithOverflow(copy _53, const 1_usize);
        assert(!move (_54.1: bool), "attempt to compute `{} - {}`, which would overflow", move _53, const 1_usize) -> [success: bb34, unwind unreachable];
    }

    bb34: {
        _52 = move (_54.0: usize);
        _56 = &_28;
        _55 = Vec::<std::string::String>::len(move _56) -> [return: bb35, unwind unreachable];
    }

    bb35: {
        _57 = AddWithOverflow(copy _52, copy _55);
        assert(!move (_57.1: bool), "attempt to compute `{} + {}`, which would overflow", move _52, move _55) -> [success: bb36, unwind unreachable];
    }

    bb36: {
        _51 = move (_57.0: usize);
        _50 = Vec::<std::string::String>::with_capacity(move _51) -> [return: bb37, unwind unreachable];
    }

    bb37: {
        _59 = &mut _50;
        _63 = PtrMetadata(copy _1);
        _64 = SubWithOverflow(copy _63, const 1_usize);
        assert(!move (_64.1: bool), "attempt to compute `{} - {}`, which would overflow", move _63, const 1_usize) -> [success: bb38, unwind unreachable];
    }

    bb38: {
        _62 = move (_64.0: usize);
        _61 = RangeTo::<usize> { end: move _62 };
        _60 = <[std::string::String] as std::ops::Index<RangeTo<usize>>>::index(copy _1, move _61) -> [return: bb39, unwind unreachable];
    }

    bb39: {
        _58 = Vec::<std::string::String>::extend_from_slice(move _59, copy _60) -> [return: bb40, unwind unreachable];
    }

    bb40: {
        _66 = &mut _50;
        _67 = move _28;
        _65 = <Vec<std::string::String> as Extend<std::string::String>>::extend::<Vec<std::string::String>>(move _66, move _67) -> [return: bb41, unwind unreachable];
    }

    bb41: {
        _69 = move _50;
        _68 = Option::<Vec<std::string::String>>::Some(move _69);
        _0 = Result::<Option<Vec<std::string::String>>, std::string::String>::Ok(move _68);
        drop(_25) -> [return: bb42, unwind unreachable];
    }

    bb42: {
        drop(_16) -> [return: bb45, unwind unreachable];
    }

    bb43: {
        drop(_25) -> [return: bb44, unwind unreachable];
    }

    bb44: {
        drop(_16) -> [return: bb45, unwind unreachable];
    }

    bb45: {
        return;
    }
"###⟩

def readFailureBody : StartupRoute.Body :=
  ⟨r###"fn expand_benchmark_file::{closure#0}(_1: {closure@src/main.rs:325:18: 325:25}, _2: std::io::Error) -> std::string::String {"###, r###"    bb0: {
        _12 = no_retag copy (_1.0: &&std::string::String);
        _6 = &_2;
        _5 = (copy _12, move _6);
        _13 = no_retag copy (_5.0: &&std::string::String);
        _8 = core::fmt::rt::Argument::<'_>::new_display::<&std::string::String>(copy _13) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _14 = no_retag copy (_5.1: &std::io::Error);
        _9 = core::fmt::rt::Argument::<'_>::new_display::<std::io::Error>(copy _14) -> [return: bb2, unwind unreachable];
    }

    bb2: {
        _7 = [move _8, move _9];
        _10 = const b"\x1fcould not read benchmark file \'\xc0\x03\': \xc0\x00";
        _11 = &_7;
        _4 = Arguments::<'_>::new::<39, 2>(move _10, copy _11) -> [return: bb3, unwind unreachable];
    }

    bb3: {
        _3 = format(move _4) -> [return: bb4, unwind unreachable];
    }

    bb4: {
        _0 = must_use::<std::string::String>(move _3) -> [return: bb5, unwind unreachable];
    }

    bb5: {
        drop(_2) -> [return: bb6, unwind unreachable];
    }

    bb6: {
        return;
    }
"###⟩

def syntaxFailureBody : StartupRoute.Body :=
  ⟨r###"fn expand_benchmark_file::{closure#1}(_1: {closure@src/main.rs:328:18: 328:25}, _2: std::string::String) -> std::string::String {"###, r###"    bb0: {
        _12 = no_retag copy (_1.0: &&std::string::String);
        _6 = &_2;
        _5 = (copy _12, move _6);
        _13 = no_retag copy (_5.0: &&std::string::String);
        _8 = core::fmt::rt::Argument::<'_>::new_display::<&std::string::String>(copy _13) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _14 = no_retag copy (_5.1: &std::string::String);
        _9 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _14) -> [return: bb2, unwind unreachable];
    }

    bb2: {
        _7 = [move _8, move _9];
        _10 = const b"\x13in benchmark file \'\xc0\x03\': \xc0\x00";
        _11 = &_7;
        _4 = Arguments::<'_>::new::<27, 2>(move _10, copy _11) -> [return: bb3, unwind unreachable];
    }

    bb3: {
        _3 = format(move _4) -> [return: bb4, unwind unreachable];
    }

    bb4: {
        _0 = must_use::<std::string::String>(move _3) -> [return: bb5, unwind unreachable];
    }

    bb5: {
        drop(_2) -> [return: bb6, unwind unreachable];
    }

    bb6: {
        return;
    }
"###⟩

def filterBody : StartupRoute.Body :=
  ⟨r###"fn strip_comment_lines(_1: &str) -> std::string::String {"###, r###"    bb0: {
        _6 = core::str::<impl str>::lines(copy _1) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _5 = <std::str::Lines<'_> as Iterator>::filter::<{closure@src/main.rs:378:17: 378:23}>(move _6, const ZeroSized: {closure@src/main.rs:378:17: 378:23}) -> [return: bb2, unwind unreachable];
    }

    bb2: {
        _4 = <Filter<std::str::Lines<'_>, {closure@src/main.rs:378:17: 378:23}> as Iterator>::collect::<Vec<&str>>(move _5) -> [return: bb3, unwind unreachable];
    }

    bb3: {
        _3 = &_4;
        _2 = <Vec<&str> as Deref>::deref(move _3) -> [return: bb4, unwind unreachable];
    }

    bb4: {
        _7 = const "\n";
        _0 = std::slice::<impl [&str]>::join::<&str>(copy _2, move _7) -> [return: bb5, unwind unreachable];
    }

    bb5: {
        drop(_4) -> [return: bb6, unwind unreachable];
    }

    bb6: {
        return;
    }
"###⟩

def filterPredicate : StartupRoute.Body :=
  ⟨r###"fn strip_comment_lines::{closure#0}(_1: &mut {closure@src/main.rs:378:17: 378:23}, _2: &&str) -> bool {"###, r###"    bb0: {
        _5 = no_retag copy (*_2);
        _4 = core::str::<impl str>::trim_start(copy _5) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _3 = core::str::<impl str>::starts_with::<char>(copy _4, const '#') -> [return: bb2, unwind unreachable];
    }

    bb2: {
        _0 = Not(move _3);
        return;
    }
"###⟩

def tokenizerBody : StartupRoute.Body :=
  ⟨r###"fn tokenize_args(_1: &str) -> Result<Vec<std::string::String>, std::string::String> {"###, r###"    bb0: {
        _52 = const false;
        _2 = Vec::<std::string::String>::new() -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _3 = std::string::String::new() -> [return: bb2, unwind unreachable];
    }

    bb2: {
        _52 = const true;
        _4 = const false;
        _5 = core::str::<impl str>::chars(copy _1) -> [return: bb3, unwind unreachable];
    }

    bb3: {
        _8 = &mut _5;
        _7 = <Chars<'_> as Iterator>::next(move _8) -> [return: bb4, unwind unreachable];
    }

    bb4: {
        _9 = discriminant(_7);
        switchInt(move _9) -> [1: bb5, 0: bb37, otherwise: bb16];
    }

    bb5: {
        _10 = copy ((_7 as Some).0: char);
        _11 = char::methods::<impl char>::is_whitespace(copy _10) -> [return: bb6, unwind unreachable];
    }

    bb6: {
        switchInt(move _11) -> [0: bb11, otherwise: bb7];
    }

    bb7: {
        _12 = copy _4;
        switchInt(move _12) -> [0: bb3, otherwise: bb8];
    }

    bb8: {
        _14 = &mut _2;
        _16 = &mut _3;
        _15 = std::mem::take::<std::string::String>(copy _16) -> [return: bb9, unwind unreachable];
    }

    bb9: {
        _13 = Vec::<std::string::String>::push(move _14, move _15) -> [return: bb10, unwind unreachable];
    }

    bb10: {
        _4 = const false;
        goto -> bb3;
    }

    bb11: {
        _17 = Eq(copy _10, const '\'');
        switchInt(move _17) -> [0: bb13, otherwise: bb12];
    }

    bb12: {
        _4 = const true;
        goto -> bb14;
    }

    bb13: {
        _25 = Eq(copy _10, const '"');
        switchInt(move _25) -> [0: bb22, otherwise: bb21];
    }

    bb14: {
        _19 = &mut _5;
        _18 = <Chars<'_> as Iterator>::next(move _19) -> [return: bb15, unwind unreachable];
    }

    bb15: {
        _20 = discriminant(_18);
        switchInt(move _20) -> [0: bb18, 1: bb17, otherwise: bb16];
    }

    bb16: {
        unreachable;
    }

    bb17: {
        switchInt(copy ((_18 as Some).0: char)) -> [39: bb3, otherwise: bb19];
    }

    bb18: {
        _24 = const "unterminated ' quote";
        _23 = <str as ToOwned>::to_owned(move _24) -> [return: bb20, unwind unreachable];
    }

    bb19: {
        _21 = copy ((_18 as Some).0: char);
        _22 = &mut _3;
        _6 = std::string::String::push(move _22, copy _21) -> [return: bb14, unwind unreachable];
    }

    bb20: {
        _0 = Result::<Vec<std::string::String>, std::string::String>::Err(move _23);
        goto -> bb41;
    }

    bb21: {
        _4 = const true;
        goto -> bb23;
    }

    bb22: {
        _4 = const true;
        _46 = &mut _3;
        _45 = std::string::String::push(move _46, copy _10) -> [return: bb3, unwind unreachable];
    }

    bb23: {
        _27 = &mut _5;
        _26 = <Chars<'_> as Iterator>::next(move _27) -> [return: bb24, unwind unreachable];
    }

    bb24: {
        _28 = discriminant(_26);
        switchInt(move _28) -> [0: bb26, 1: bb25, otherwise: bb16];
    }

    bb25: {
        switchInt(copy ((_26 as Some).0: char)) -> [34: bb3, 92: bb28, otherwise: bb27];
    }

    bb26: {
        _44 = const "unterminated \" quote";
        _43 = <str as ToOwned>::to_owned(move _44) -> [return: bb36, unwind unreachable];
    }

    bb27: {
        _41 = copy ((_26 as Some).0: char);
        _42 = &mut _3;
        _6 = std::string::String::push(move _42, copy _41) -> [return: bb23, unwind unreachable];
    }

    bb28: {
        _30 = &mut _5;
        _29 = <Chars<'_> as Iterator>::next(move _30) -> [return: bb29, unwind unreachable];
    }

    bb29: {
        _31 = discriminant(_29);
        switchInt(move _31) -> [0: bb31, 1: bb30, otherwise: bb16];
    }

    bb30: {
        switchInt(copy ((_29 as Some).0: char)) -> [34: bb33, 92: bb33, otherwise: bb32];
    }

    bb31: {
        _40 = const "unterminated \" quote";
        _39 = <str as ToOwned>::to_owned(move _40) -> [return: bb35, unwind unreachable];
    }

    bb32: {
        _34 = copy ((_29 as Some).0: char);
        _36 = &mut _3;
        _35 = std::string::String::push(move _36, const '\\') -> [return: bb34, unwind unreachable];
    }

    bb33: {
        _32 = copy ((_29 as Some).0: char);
        _33 = &mut _3;
        _6 = std::string::String::push(move _33, copy _32) -> [return: bb23, unwind unreachable];
    }

    bb34: {
        _38 = &mut _3;
        _37 = std::string::String::push(move _38, copy _34) -> [return: bb23, unwind unreachable];
    }

    bb35: {
        _0 = Result::<Vec<std::string::String>, std::string::String>::Err(move _39);
        goto -> bb41;
    }

    bb36: {
        _0 = Result::<Vec<std::string::String>, std::string::String>::Err(move _43);
        goto -> bb41;
    }

    bb37: {
        _47 = copy _4;
        switchInt(move _47) -> [0: bb39, otherwise: bb38];
    }

    bb38: {
        _49 = &mut _2;
        _52 = const false;
        _50 = move _3;
        _48 = Vec::<std::string::String>::push(move _49, move _50) -> [return: bb39, unwind unreachable];
    }

    bb39: {
        _51 = move _2;
        _0 = Result::<Vec<std::string::String>, std::string::String>::Ok(move _51);
        switchInt(copy _52) -> [0: bb40, otherwise: bb44];
    }

    bb40: {
        _52 = const false;
        goto -> bb43;
    }

    bb41: {
        drop(_3) -> [return: bb42, unwind unreachable];
    }

    bb42: {
        _52 = const false;
        drop(_2) -> [return: bb43, unwind unreachable];
    }

    bb43: {
        return;
    }

    bb44: {
        drop(_3) -> [return: bb40, unwind unreachable];
    }
"###⟩

def mainBody : StartupRoute.Body :=
  ⟨r###"fn main() -> ExitCode {"###, r###"    bb0: {
        _2 = args() -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _1 = <std::env::Args as Iterator>::collect::<Vec<std::string::String>>(move _2) -> [return: bb2, unwind unreachable];
    }

    bb2: {
        _5 = &_1;
        _4 = <Vec<std::string::String> as Deref>::deref(copy _5) -> [return: bb3, unwind unreachable];
    }

    bb3: {
        _3 = rewrite_draw_option(copy _4) -> [return: bb4, unwind unreachable];
    }

    bb4: {
        _9 = &_3;
        _8 = <Vec<std::string::String> as Deref>::deref(copy _9) -> [return: bb5, unwind unreachable];
    }

    bb5: {
        _7 = expand_benchmark_file(copy _8) -> [return: bb6, unwind unreachable];
    }

    bb6: {
        _11 = discriminant(_7);
        switchInt(move _11) -> [0: bb8, 1: bb9, otherwise: bb7];
    }

    bb7: {
        unreachable;
    }

    bb8: {
        _10 = discriminant(((_7 as Ok).0: std::option::Option<std::vec::Vec<std::string::String>>));
        switchInt(move _10) -> [0: bb10, 1: bb11, otherwise: bb7];
    }

    bb9: {
        _14 = move ((_7 as Err).0: std::string::String);
        _18 = &_14;
        _17 = (move _18,);
        _37 = no_retag copy (_17.0: &std::string::String);
        _20 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _37) -> [return: bb12, unwind unreachable];
    }

    bb10: {
        _13 = &_3;
        _6 = <Cli as Parser>::parse_from::<&Vec<std::string::String>, &std::string::String>(move _13) -> [return: bb30, unwind unreachable];
    }

    bb11: {
        _12 = move ((((_7 as Ok).0: std::option::Option<std::vec::Vec<std::string::String>>) as Some).0: std::vec::Vec<std::string::String>);
        _6 = <Cli as Parser>::parse_from::<Vec<std::string::String>, std::string::String>(copy _12) -> [return: bb30, unwind unreachable];
    }

    bb12: {
        _19 = [move _20];
        _21 = const b"\xc0\x01\n\x00";
        _22 = &_19;
        _16 = Arguments::<'_>::new::<4, 1>(move _21, copy _22) -> [return: bb13, unwind unreachable];
    }

    bb13: {
        _15 = std::io::_eprint(move _16) -> [return: bb14, unwind unreachable];
    }

    bb14: {
        _0 = <ExitCode as From<u8>>::from(const INPUT_ERROR_EXIT) -> [return: bb26, unwind unreachable];
    }

    bb15: {
        _24 = move _6;
        _23 = run(move _24) -> [return: bb16, unwind unreachable];
    }

    bb16: {
        _25 = discriminant(_23);
        switchInt(move _25) -> [0: bb18, 1: bb17, otherwise: bb7];
    }

    bb17: {
        _27 = copy (((_23 as Err).0: (u8, std::string::String)).0: u8);
        _28 = move (((_23 as Err).0: (u8, std::string::String)).1: std::string::String);
        _32 = &_28;
        _31 = (move _32,);
        _38 = no_retag copy (_31.0: &std::string::String);
        _34 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _38) -> [return: bb19, unwind unreachable];
    }

    bb18: {
        _26 = copy ((_23 as Ok).0: u8);
        _0 = <ExitCode as From<u8>>::from(copy _26) -> [return: bb23, unwind unreachable];
    }

    bb19: {
        _33 = [move _34];
        _35 = const b"\xc0\x01\n\x00";
        _36 = &_33;
        _30 = Arguments::<'_>::new::<4, 1>(move _35, copy _36) -> [return: bb20, unwind unreachable];
    }

    bb20: {
        _29 = std::io::_eprint(move _30) -> [return: bb21, unwind unreachable];
    }

    bb21: {
        _0 = <ExitCode as From<u8>>::from(copy _27) -> [return: bb22, unwind unreachable];
    }

    bb22: {
        drop(_28) -> [return: bb23, unwind unreachable];
    }

    bb23: {
        drop(_3) -> [return: bb24, unwind unreachable];
    }

    bb24: {
        drop(_1) -> [return: bb25, unwind unreachable];
    }

    bb25: {
        _40 = discriminant(_23);
        switchInt(move _40) -> [1: bb29, 0: bb29, otherwise: bb7];
    }

    bb26: {
        drop(_14) -> [return: bb27, unwind unreachable];
    }

    bb27: {
        drop(_3) -> [return: bb28, unwind unreachable];
    }

    bb28: {
        drop(_1) -> [return: bb29, unwind unreachable];
    }

    bb29: {
        return;
    }

    bb30: {
        _39 = discriminant(_7);
        switchInt(move _39) -> [0: bb15, 1: bb15, otherwise: bb7];
    }
"###⟩

def bodies : List StartupRoute.Body :=
  [reservedNames,reservedRef,expandBody,readFailureBody,syntaxFailureBody,
    filterBody,filterPredicate,tokenizerBody,mainBody]

structure FileFormat where
  leadingText : String
  followingText : String
  deriving DecidableEq

structure Code where
  minimum : Nat
  reserved : List String
  comment : Char
  lineSeparator : String
  singleQuote : Char
  doubleQuote : Char
  escape : Char
  unclosedSingle : String
  unclosedDouble : String
  strandedEscape : String
  readFailure : FileFormat
  syntaxFailure : FileFormat
  emptyFile : FileFormat
  deriving DecidableEq

def literal (encoded : String) : Option String := do
  let data ← bytes (encoded.replace "\\'" "'").toList
  if data.all (· < 128) then some (String.ofList (data.map Char.ofNat)) else none

def scalar (encoded : String) : Option Char := do
  let [c] := (← literal encoded).toList | none
  return c

def emptyFormat (code : List String) (dest : Nat := 48) : Option FileFormat := do
  let encoded ← StartupRoute.operand code s!"        _{dest} = const b\"" "\";"
  let data ← bytes (encoded.replace "\\'" "'").toList
  if data.length != 78 then none else
    let (leadingText, 192 :: rest) ← shortLiteral data | none
    let (followingText, [0]) ← shortLiteral rest | none
    return ⟨leadingText,followingText⟩

def twoArgs (code : List String) (size : Nat) : Option FileFormat := do
  let encoded ← StartupRoute.operand code "        _10 = const b\"" "\";"
  let data ← bytes (encoded.replace "\\'" "'").toList
  if data.length != size then none else
    let (leadingText, 192 :: rest) ← shortLiteral data | none
    let (followingText, [192,0]) ← shortLiteral rest | none
    return ⟨leadingText,followingText⟩

def readCodeAt (rows : List String) (reservedNames readFailureBody syntaxFailureBody : StartupRoute.Body)
    (emptyDest : Nat) : Option Code := do
  let expand ← expandBody.select rows
  let minimum ← (← StartupRoute.operand expand "        _2 = Lt(move _3, const " "_usize);").toNat?
  let entries ← StartupRoute.operand (← reservedNames.select rows) "        _0 = [" "];"
  let names ← (entries.splitOn ", ").mapM fun raw =>
    Trust.Parser.literalBetween raw "const \"" "\""
  let comment ← scalar (← StartupRoute.operand (← filterPredicate.select rows)
    "        _3 = core::str::<impl str>::starts_with::<char>(copy _4, const '"
    "') -> [return: bb2, unwind unreachable];")
  let lineSeparator ← literal (← StartupRoute.operand (← filterBody.select rows) "        _7 = const \"" "\";")
  let tokenizer ← tokenizerBody.select rows
  let singleQuote ← scalar (← StartupRoute.operand tokenizer "        _17 = Eq(copy _10, const '" "');")
  let doubleQuote ← scalar (← StartupRoute.operand tokenizer "        _25 = Eq(copy _10, const '" "');")
  let escape ← (← StartupRoute.operand tokenizer
    "        switchInt(copy ((_26 as Some).0: char)) -> [34: bb3, " ": bb28, otherwise: bb27];").toNat?
  let unclosedSingle ← literal (← StartupRoute.operand tokenizer "        _24 = const \"" "\";")
  let unclosedDouble ← literal (← StartupRoute.operand tokenizer "        _44 = const \"" "\";")
  let strandedEscape ← literal (← StartupRoute.operand tokenizer "        _40 = const \"" "\";")
  return ⟨minimum,names,comment,lineSeparator,singleQuote,doubleQuote,Char.ofNat escape,
    unclosedSingle,unclosedDouble,strandedEscape,
    ← twoArgs (← readFailureBody.select rows) 39, ← twoArgs (← syntaxFailureBody.select rows) 27,
    ← emptyFormat expand emptyDest⟩

def readCode (rows : List String) : Option Code :=
  readCodeAt rows reservedNames readFailureBody syntaxFailureBody 48

def expected : Code :=
  ⟨2,Argv.reserved,'#',"\n",'\'','"','\\',"unterminated ' quote","unterminated \" quote",
    "unterminated \" quote",⟨"could not read benchmark file '","': "⟩,⟨"in benchmark file '","': "⟩,
    ⟨"benchmark file '","' has no command left after stripping comment/header lines"⟩⟩

structure Program (cli : String) where
  code : Code
  shape : bodies.all (·.check (Artifact.rows cli)) = true
  selected : readCode (Artifact.rows cli) = some code
  exactCode : code = expected

def decode (cli : String) : Option (Program cli) :=
  let rows := Artifact.rows cli
  if h : bodies.all (·.check rows) then
    match q : readCode rows with
    | none => none
    | some code => if e : code = expected then some ⟨code,h,q,e⟩ else none
  else none

theorem admitted_body {cli : String} (p : Program cli) {site : StartupRoute.Body}
    (covered : site ∈ bodies) :
    site.select (Artifact.rows cli) = some (Artifact.rows site.blocks).dropLast := by
  simpa only [StartupRoute.Body.check,beq_iff_eq] using List.all_eq_true.mp p.shape site covered

/-- The Unicode White_Space predicate used by the Rust char and trim
contracts. In particular U+0085 is a separator and U+200B is ordinary. -/
def white (c : Char) : Bool :=
  let n := c.toNat
  decide ((9 ≤ n ∧ n ≤ 13) ∨ n = 32 ∨ n = 133 ∨ n = 160 ∨ n = 5760 ∨
    (8192 ≤ n ∧ n ≤ 8202) ∨ n = 8232 ∨ n = 8233 ∨ n = 8239 ∨ n = 8287 ∨ n = 12288)

/-- A carriage return immediately before LF is part of the terminator.
A final bare carriage return is still part of the final line. -/
def lines : List Char → List Char → List String
  | [], [] => []
  | [], buffered => [String.ofList buffered.reverse]
  | '\n' :: more, buffered =>
    let line := match buffered with
      | '\r' :: earlier => earlier
      | other => other
    String.ofList line.reverse :: lines more []
  | ch :: more, buffered => lines more (ch :: buffered)

def strip (c : Code) (input : String) : String :=
  String.intercalate c.lineSeparator ((lines input.toList []).filter fun line =>
    (line.toList.dropWhile white).head? != some c.comment)

inductive Quote where
  | ordinary | single | double

/-- The mode represents the four live iterator paths, including the
two-scalar escape read from the double-quoted path. Reversed buffers
model successive String pushes and Vec pushes. -/
def scan (c : Code) : List Char → Quote → List Char → List String → Bool →
    Except String (List String)
  | [], .ordinary, token, done, present =>
    .ok ((if present then String.ofList token.reverse :: done else done).reverse)
  | [], .single, _, _, _ => .error c.unclosedSingle
  | [], .double, _, _, _ => .error c.unclosedDouble
  | ch :: rest, .ordinary, token, done, present =>
    if white ch then
      if present then scan c rest .ordinary [] (String.ofList token.reverse :: done) false
      else scan c rest .ordinary token done false
    else if ch == c.singleQuote then scan c rest .single token done true
    else if ch == c.doubleQuote then scan c rest .double token done true
    else scan c rest .ordinary (ch :: token) done true
  | ch :: rest, .single, token, done, present =>
    if ch == c.singleQuote then scan c rest .ordinary token done present
    else scan c rest .single (ch :: token) done present
  | ch :: rest, .double, token, done, present =>
    if ch == c.doubleQuote then scan c rest .ordinary token done present
    else if ch == c.escape then
      match rest with
      | [] => .error c.strandedEscape
      | next :: more =>
        let updated := if next == c.doubleQuote || next == c.escape then next :: token
          else next :: ch :: token
        scan c more .double updated done present
    else scan c rest .double (ch :: token) done present

def tokenize (c : Code) (input : String) : Except String (List String) :=
  scan c input.toList .ordinary [] [] false

structure Reads (I : Type) where
  readText : String → Except I String
  display : I → String

def path (c : Code) (args : List String) : Option String :=
  if args.length < c.minimum then none else args.getLast?.filter fun last => !c.reserved.contains last

theorem path_exact {cli : String} (p : Program cli) (args : List String) :
    path p.code args = Argv.pathToProbe args := by
  rw [p.exactCode]
  rfl

def FileFormat.apply (f : FileFormat) (file detail : String) : String :=
  f.leadingText ++ file ++ f.followingText ++ detail

def selectedFile (c : Code) (fs : Reads I) (args : List String) (file : String) :
    Except String (Option (List String)) :=
  match fs.readText file with
  | .error reason => .error (c.readFailure.apply file (fs.display reason))
  | .ok contents =>
    match tokenize c (strip c contents) with
    | .error reason => .error (c.syntaxFailure.apply file reason)
    | .ok [] => .error (c.emptyFile.apply file "")
    | .ok (token :: rest) => .ok (some (args.dropLast ++ token :: rest))

def expand (c : Code) (isFile : String → Bool) (fs : Reads I) (args : List String) :
    Except String (Option (List String)) :=
  match path c args with
  | none => .ok none
  | some file => if isFile file then selectedFile c fs args file else .ok none

/-- Fix 04 probes a file only after the argument marker and a successful
Clap prefix parse have both admitted the final argument as a command slot. -/
structure Code04 where
  file : Code
  leadingOption : Char
  argumentMarker : String
  commandField : Nat
  drawField : Nat
  deriving DecidableEq

def imageBound04 (ls : List String) : Bool :=
  [24831,25297,25326,25391].all (fun first => (CliFix04.checkedCode ls first).isSome) &&
    [filterBody,filterPredicate,tokenizerBody].all (·.check ls)

def readCode04 (rows : List String) : Option Code04 := do
  let reserved := { reservedNames with signature := "const RESERVED_SUBCOMMAND_NAMES: [&str; 8] = {" }
  let readError := { readFailureBody with signature :=
    "fn expand_benchmark_file::{closure#1}(_1: {closure@src/main.rs:342:18: 342:25}, _2: std::io::Error) -> std::string::String {" }
  let syntaxError := { syntaxFailureBody with signature :=
    "fn expand_benchmark_file::{closure#2}(_1: {closure@src/main.rs:345:18: 345:25}, _2: std::string::String) -> std::string::String {" }
  let code ← readCodeAt rows reserved readError syntaxError 66
  let expand ← expandBody.select rows
  let lead ← scalar (← StartupRoute.operand expand
    "        _7 = core::str::<impl str>::starts_with::<char>(copy _8, const '"
    "') -> [return: bb6, unwind unreachable];")
  let command ← (← StartupRoute.operand expand
    "        _28 = discriminant((((_21 as Ok).0: Cli)."
    ": std::option::Option<Command>));").toNat?
  let draw ← (← StartupRoute.operand expand
    "        _27 = discriminant((((_21 as Ok).0: Cli)."
    ": std::option::Option<DrawKindArg>));").toNat?
  let markerBody : StartupRoute.Body :=
    ⟨"const expand_benchmark_file::{closure#0}::promoted[0]: &&str = {", ""⟩
  let marker ← StartupRoute.operand (← markerBody.select rows) "        _1 = const \"" "\";"
  let promotion : StartupRoute.Body :=
    ⟨"const expand_benchmark_file::promoted[0]: &[&str; 8] = {",
      "    bb0: {\n        _1 = const RESERVED_SUBCOMMAND_NAMES;\n        _0 = &_1;\n        return;\n    }\n"⟩
  guard (promotion.check rows)
  return ⟨code,lead,marker,command,draw⟩

structure Program04 (cli : String) where
  code : Code04
  bound : imageBound04 (Artifact.rows cli) = true
  read : readCode04 (Artifact.rows cli) = some code
  checked : code = ⟨{ expected with reserved := Argv.reserved ++ ["help"] },'-',"--",17,14⟩

def decode04 (cli : String) : Option (Program04 cli) :=
  let rows := Artifact.rows cli
  if bound : imageBound04 rows then
    match read : readCode04 rows with
    | some code =>
      if checked : code = ⟨{ expected with reserved := Argv.reserved ++ ["help"] },'-',"--",17,14⟩
      then some ⟨code,bound,read,checked⟩ else none
    | none => none
  else none

/-- The paired booleans say whether the successful Clap prefix has a
command or a draw request. Clap failure skips the file probe. -/
def path04 (p : Code04) (parsePrefix : List String → Option (Bool × Bool))
    (args : List String) : Option String := do
  if args.length < p.file.minimum then none else
    let last ← args.getLast?
    if last.startsWith p.leadingOption || p.file.reserved.contains last ||
        (args.drop 1).contains p.argumentMarker then none
    else
      let (command, draw) ← parsePrefix args.dropLast
      if command || draw then none else some last

def expand04 (c : Code04) (parsePrefix : List String → Option (Bool × Bool))
    (isFile : String → Bool) (fs : Reads I) (args : List String) :
    Except String (Option (List String)) :=
  match path04 c parsePrefix args with
  | none => .ok none
  | some file => if isFile file then selectedFile c.file fs args file else .ok none

theorem selected_ne_none (c : Code) (fs : Reads I) (args : List String) (file : String) :
    selectedFile c fs args file ≠ .ok none := by
  unfold selectedFile
  cases read : fs.readText file with
  | error => simp
  | ok contents =>
    cases tokens : tokenize c (strip c contents) with
    | error => simp [tokens]
    | ok scanned => cases scanned <;> simp [tokens]

theorem expand_none_iff {cli : String} (p : Program cli) (isFile : String → Bool)
    (fs : Reads I) (args : List String) :
    expand p.code isFile fs args = .ok none ↔ (Argv.pathToProbe args).any isFile = false := by
  rw [expand,path_exact p]
  cases Argv.pathToProbe args with
  | none => simp
  | some file =>
    cases h : isFile file <;> simp [h,selected_ne_none]

theorem selected_expansion {cli : String} (p : Program cli) (isFile : String → Bool)
    (fs : Reads I) {args argv : List String} {file contents : String}
    (probe : Argv.pathToProbe args = some file) (present : isFile file = true)
    (read : fs.readText file = .ok contents) (tokens : tokenize p.code (strip p.code contents) = .ok argv)
    (nonempty : argv ≠ []) :
    expand p.code isFile fs args = .ok (some (args.dropLast ++ argv)) := by
  cases argv with
  | nil => contradiction
  | cons a rest => simp [expand,path_exact p,probe,present,selectedFile,read,tokens]

theorem expanded_iff {cli : String} (p : Program cli) (isFile : String → Bool) (fs : Reads I)
    (args replacement : List String) :
    expand p.code isFile fs args = .ok (some replacement) ↔
      ∃ file contents tokens, Argv.pathToProbe args = some file ∧ isFile file = true ∧
        fs.readText file = .ok contents ∧ tokenize p.code (strip p.code contents) = .ok tokens ∧
        tokens ≠ [] ∧ replacement = args.dropLast ++ tokens := by
  constructor
  · intro expanded
    rw [expand,path_exact p] at expanded
    cases probe : Argv.pathToProbe args with
    | none => simp [probe] at expanded
    | some file =>
      by_cases present : isFile file = true
      · simp only [probe,present,↓reduceIte,selectedFile] at expanded
        cases read : fs.readText file with
        | error => simp [read] at expanded
        | ok contents =>
          cases parsed : tokenize p.code (strip p.code contents) with
          | error => simp [read,parsed] at expanded
          | ok tokens =>
            cases tokens with
            | nil => simp [read,parsed] at expanded
            | cons a rest =>
              simp only [read,parsed,Except.ok.injEq,Option.some.injEq] at expanded
              exact ⟨file,contents,a :: rest,rfl,present,read,parsed,List.cons_ne_nil _ _,expanded.symm⟩
      · simp [probe,present] at expanded
  · rintro ⟨file,contents,tokens,probe,present,read,parsed,nonempty,rfl⟩
    exact selected_expansion p isFile fs probe present read parsed nonempty

/-- Main now derives its expansion result before the inherited Clap and
configuration continuations. Both share the very same file probe. -/
def launch {cli : String} (p : Program cli) (delivery : Delivery.Program cli)
    (svc : Startup.Services) (files : Reads I) (args : List String)
    (fs : MatchRelG3ConfigFile.Services J S) (fmt : Format J S) (next : Delivery.Continue) : Script :=
  Delivery.launch delivery (expand p.code svc.isFile files) svc args fs fmt next

theorem launch_failure {cli : String} (p : Program cli) (delivery : Delivery.Program cli)
    (svc : Startup.Services) (files : Reads I) (args : List String)
    (fs : MatchRelG3ConfigFile.Services J S) (fmt : Format J S)
    (next : Delivery.Continue) (io : Emit.Service) {message : String}
    (failed : expand p.code svc.isFile files (Argv.rewrite args) = .error message) :
    Delivery.seen (play io (launch p delivery svc files args fs fmt next)) =
      Delivery.commit false 2 (message ++ "\n").toUTF8 (io .diagnostic (message ++ "\n").toUTF8) :=
  Delivery.launch_file delivery _ svc args fs fmt next io message failed

theorem launch_unexpanded {cli : String} (p : Program cli) (delivery : Delivery.Program cli)
    (svc : Startup.Services) (files : Reads I) (args : List String)
    (fs : MatchRelG3ConfigFile.Services J S) (fmt : Format J S) (next : Delivery.Continue)
    (noFile : (Argv.pathToProbe (Argv.rewrite args)).any svc.isFile = false) :
    launch p delivery svc files args fs fmt next =
      match Startup.start svc args fs fmt with
      | none => .unavailable
      | some (.error e) => Emit.reject e.code e.err
      | some (.ok (fields,cfg,header)) =>
        Delivery.withHeader delivery fields.options.printConfig header (fun _ => next fields cfg) :=
  Delivery.launch_ordinary delivery _ svc args fs fmt next
    ((expand_none_iff p svc.isFile files _).mpr noFile) noFile

/-- A successful expansion gives the replacement vector to Clap. If
the checked configuration then rejects, its own diagnostic is delivered
before either the header or analysis continuation. -/
theorem expanded_startup_failure {lib cli : String} (p : Program cli)
    (delivery : Delivery.Program cli) (boot : StartupRoute.Program lib cli)
    {entry : Entry.Program} (loaded : Entry.decode cli = some entry)
    (svc : Startup.Services) (files : Reads I) (args replacement : List String)
    (fs : MatchRelG3ConfigFile.Services J S) (fmt : Format J S) (next : Delivery.Continue)
    (io : Emit.Service) (fields : Startup.Parsed) (error : MatchCLI.Process)
    (expanded : expand p.code svc.isFile files (Argv.rewrite args) = .ok (some replacement))
    (parsed : svc.parseFrom replacement = some fields)
    (failed : StartupRoute.startup boot.code entry.stores fields.options fs fmt = some (.error error)) :
    Delivery.seen (play io (launch p delivery svc files args fs fmt next)) =
      Delivery.commit false error.code error.err (io .diagnostic error.err) := by
  have startup := Option.some.inj ((StartupRoute.startup_exact boot loaded fields.options fs fmt).symm.trans failed)
  rw [launch,Delivery.launch_expanded delivery _ svc args replacement fs fmt next expanded,parsed]
  simp only [Delivery.startup_exact,startup,Except.mapError]
  exact Delivery.rejection _ _ _

theorem paired_expansion {original candidate : String} (before : Program original) (after : Program candidate)
    (isFile : String → Bool) (files : Reads I) (args : List String) :
    expand before.code isFile files args = expand after.code isFile files args := by
  rw [before.exactCode,after.exactCode]

/-- The guarded executable keeps main's expansion and error branch. Its
admitted benchmark code is used with the delivery image linked to main. -/
def guarded {pin : Canonical.Capture} (pg : GuardedProcess.Program pin)
    (p : Program pg.candidate.cli) (svc : Startup.Services) (files : Reads I) (args : List String)
    (fs : MatchRelG3ConfigFile.Services J S) (fmt : Format J S) (next : Delivery.Continue) : Script :=
  Delivery.launch pg.image.delivery (expand p.code svc.isFile files) svc args fs fmt next

theorem guarded_exact {pin : Canonical.Capture} (pg : GuardedProcess.Program pin)
    (before : Program pg.image.cli) (after : Program pg.candidate.cli)
    (svc : Startup.Services) (files : Reads I) (args : List String)
    (fs : MatchRelG3ConfigFile.Services J S) (fmt : Format J S) (next : Delivery.Continue) :
    guarded pg after svc files args fs fmt next = launch before pg.image.delivery svc files args fs fmt next := by
  unfold guarded launch
  simp only [before.exactCode,after.exactCode]

theorem guarded_failure {pin : Canonical.Capture} (pg : GuardedProcess.Program pin)
    (after : Program pg.candidate.cli) (svc : Startup.Services) (files : Reads I) (args : List String)
    (fs : MatchRelG3ConfigFile.Services J S) (fmt : Format J S) (next : Delivery.Continue)
    (io : Emit.Service) {message : String}
    (failed : expand after.code svc.isFile files (Argv.rewrite args) = .error message) :
    Delivery.seen (play io (guarded pg after svc files args fs fmt next)) =
      Delivery.commit false 2 (message ++ "\n").toUTF8 (io .diagnostic (message ++ "\n").toUTF8) :=
  Delivery.launch_file pg.image.delivery _ svc args fs fmt next io message failed

end RegexRel.SourceRelation.Checked.FailureRoute
