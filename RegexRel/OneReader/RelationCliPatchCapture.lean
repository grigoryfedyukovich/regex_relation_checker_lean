import RegexRel.OneReader.RelationCliCode

namespace RegexRel.OneReader.RelationCliPatch
open LinkedBodies (Capture)
open ReportHelpers (CheckedBody)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

def patchCapture : Capture := ⟨18819,18904,
  "fn patch_json_number(_1: &mut std::string::String, _2: &str, _3: u128, _4: u128) -> Result<(), (u8, std::string::String)> {",
  [(["_9 = &_2;", "_10 = &_3;", "_8 = (move _9, move _10);", "_51 = no_retag copy (_8.0: &&str);"], "_12 = core::fmt::rt::Argument::<'_>::new_display::<&str>(copy _51) -> [return: bb1, unwind unreachable];"),
   (["_52 = no_retag copy (_8.1: &u128);"], "_13 = core::fmt::rt::Argument::<'_>::new_display::<u128>(copy _52) -> [return: bb2, unwind unreachable];"),
   (["_11 = [move _12, move _13];", "_14 = const b\"\\x01\\\"\\xc0\\x03\\\": \\xc0\\x00\";", "_15 = &_11;"], "_7 = Arguments::<'_>::new::<9, 2>(move _14, copy _15) -> [return: bb3, unwind unreachable];"),
   ([], "_6 = format(move _7) -> [return: bb4, unwind unreachable];"),
   ([], "_5 = must_use::<std::string::String>(move _6) -> [return: bb5, unwind unreachable];"),
   (["_20 = &_2;", "_21 = &_4;", "_19 = (move _20, move _21);", "_53 = no_retag copy (_19.0: &&str);"], "_23 = core::fmt::rt::Argument::<'_>::new_display::<&str>(copy _53) -> [return: bb6, unwind unreachable];"),
   (["_54 = no_retag copy (_19.1: &u128);"], "_24 = core::fmt::rt::Argument::<'_>::new_display::<u128>(copy _54) -> [return: bb7, unwind unreachable];"),
   (["_22 = [move _23, move _24];", "_25 = const b\"\\x01\\\"\\xc0\\x03\\\": \\xc0\\x00\";", "_26 = &_22;"], "_18 = Arguments::<'_>::new::<9, 2>(move _25, copy _26) -> [return: bb8, unwind unreachable];"),
   ([], "_17 = format(move _18) -> [return: bb9, unwind unreachable];"),
   ([], "_16 = must_use::<std::string::String>(move _17) -> [return: bb10, unwind unreachable];"),
   (["_40 = &(*_1);"], "_39 = <std::string::String as Deref>::deref(move _40) -> [return: bb15, unwind unreachable];"),
   (["_33 = [move _34];", "_35 = const b\"2internal error while finalizing JSON timing field \\xc0\\x00\";", "_36 = &_33;"], "_30 = Arguments::<'_>::new::<53, 1>(move _35, copy _36) -> [return: bb12, unwind unreachable];"),
   ([], "_29 = format(move _30) -> [return: bb13, unwind unreachable];"),
   ([], "_28 = must_use::<std::string::String>(move _29) -> [return: bb14, unwind unreachable];"),
   (["_27 = (const INTERNAL_ERROR_EXIT, move _28);", "_0 = Result::<(), (u8, std::string::String)>::Err(move _27);"], "drop(_16) -> [return: bb24, unwind unreachable];"),
   (["_41 = &_5;"], "_38 = core::str::<impl str>::find::<&std::string::String>(copy _39, move _41) -> [return: bb16, unwind unreachable];"),
   (["_42 = discriminant(_38);"], "switchInt(move _42) -> [1: bb17, 0: bb18, otherwise: bb26];"),
   (["_37 = copy ((_38 as Some).0: usize);", "_47 = &_5;"], "_46 = std::string::String::len(move _47) -> [return: bb19, unwind unreachable];"),
   (["_32 = &_2;", "_31 = (move _32,);", "_55 = no_retag copy (_31.0: &&str);"], "_34 = core::fmt::rt::Argument::<'_>::new_debug::<&str>(copy _55) -> [return: bb11, unwind unreachable];"),
   (["_48 = AddWithOverflow(copy _37, copy _46);"], "assert(!move (_48.1: bool), \"attempt to compute `{} + {}`, which would overflow\", copy _37, move _46) -> [success: bb20, unwind unreachable];"),
   (["_45 = move (_48.0: usize);", "_44 = std::ops::Range::<usize> { start: copy _37, end: move _45 };", "_50 = &_16;"], "_49 = <std::string::String as Deref>::deref(copy _50) -> [return: bb21, unwind unreachable];"),
   ([], "_43 = std::string::String::replace_range::<std::ops::Range<usize>>(copy _1, move _44, copy _49) -> [return: bb22, unwind unreachable];"),
   (["_0 = Result::<(), (u8, std::string::String)>::Ok(const ());"], "drop(_16) -> [return: bb23, unwind unreachable];"),
   ([], "drop(_5) -> [return: bb25, unwind unreachable];"),
   ([], "drop(_5) -> [return: bb25, unwind unreachable];"),
   ([], "return;"),
   ([], "unreachable;")]⟩

end RegexRel.OneReader.RelationCliPatch
