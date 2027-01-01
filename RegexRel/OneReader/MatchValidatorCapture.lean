import RegexRel.OneReader.ValidateCode
import RegexRel.OneReader.LinkedBodies

namespace RegexRel.OneReader.MatchValidatorService
def pinnedText : List (List String × String) := [(["_5 = discriminant(((*_1).4: report::Verdict));"], "switchInt(move _5) -> [0: bb2, 1: bb2, otherwise: bb1];"),
 (["_4 = const false;"], "goto -> bb3;"),
 (["_4 = const true;"], "goto -> bb3;"),
 ([], "switchInt(move _4) -> [0: bb4, otherwise: bb5];"),
 (["_0 = Result::<(), AnalyzeError>::Ok(const ());"], "goto -> bb25;"),
 ([], "_6 = Instant::now() -> [return: bb6, unwind unreachable];"),
 ([], "_7 = Nfa::matches(copy _2, copy _3) -> [return: bb7, unwind unreachable];"),
 (["_9 = &((*_1).4: report::Verdict);", "_10 = const analysis::validate_match_witness::promoted[0];"],
  "_8 = <Verdict as PartialEq>::eq(move _9, move _10) -> [return: bb8, unwind unreachable];"),
 (["_11 = Ne(copy _7, copy _8);"], "switchInt(move _11) -> [0: bb16, otherwise: bb9];"),
 (["_17 = &_3;", "_18 = &_8;", "_19 = &_7;", "_16 = (move _17, move _18, move _19);",
   "_38 = no_retag copy (_16.0: &&str);"],
  "_21 = core::fmt::rt::Argument::<'_>::new_debug::<&str>(copy _38) -> [return: bb10, unwind unreachable];"),
 (["_39 = no_retag copy (_16.1: &bool);"],
  "_22 = core::fmt::rt::Argument::<'_>::new_display::<bool>(copy _39) -> [return: bb11, unwind unreachable];"),
 (["_40 = no_retag copy (_16.2: &bool);"],
  "_23 = core::fmt::rt::Argument::<'_>::new_display::<bool>(copy _40) -> [return: bb12, unwind unreachable];"),
 (["_20 = [move _21, move _22, move _23];",
   "_24 = const b\"\\x06match(\\xc0\\x0b) reported \\xc0! but independent NFA replay says \\xc0\\x00\";",
   "_25 = &_20;"],
  "_15 = Arguments::<'_>::new::<57, 3>(move _24, copy _25) -> [return: bb13, unwind unreachable];"),
 ([], "_14 = format(move _15) -> [return: bb14, unwind unreachable];"),
 ([], "_13 = must_use::<std::string::String>(move _14) -> [return: bb15, unwind unreachable];"),
 (["_12 = AnalyzeError::Internal(move _13);", "_0 = Result::<(), AnalyzeError>::Err(move _12);"], "goto -> bb25;"),
 (["_27 = &mut ((*_1).5: std::option::Option<report::Witness>);"],
  "_26 = std::option::Option::<Witness>::as_mut(move _27) -> [return: bb17, unwind unreachable];"),
 (["_28 = discriminant(_26);"], "switchInt(move _28) -> [1: bb18, 0: bb21, otherwise: bb26];"),
 (["_29 = move ((_26 as Some).0: &mut report::Witness);", "_31 = const report::relation::IN_LANGUAGE;"],
  "_30 = <str as ToOwned>::to_owned(move _31) -> [return: bb19, unwind unreachable];"),
 ([], "drop(((*_29).1: std::string::String)) -> [return: bb20, unwind unreachable];"),
 (["((*_29).1: std::string::String) = move _30;"], "goto -> bb21;"),
 (["_35 = &_6;"], "_34 = Instant::elapsed(move _35) -> [return: bb22, unwind unreachable];"),
 (["_33 = &_34;"], "_32 = Duration::as_millis(move _33) -> [return: bb23, unwind unreachable];"),
 (["((((*_1).7: report::Statistics).7: report::Timings).4: u128) = move _32;",
   "_37 = &mut (((*_1).7: report::Statistics).7: report::Timings);"],
  "_36 = Timings::refresh_total(move _37) -> [return: bb24, unwind unreachable];"),
 (["_0 = Result::<(), AnalyzeError>::Ok(const ());"], "goto -> bb25;"),
 ([], "return;"),
 ([], "unreachable;")]

def pinnedCapture : LinkedBodies.Capture := ⟨14671,14734,
  "fn validate_match_witness(_1: &mut report::Report, _2: &Nfa, _3: &str) -> Result<(), AnalyzeError> {", pinnedText⟩

/-- Validate both the complete text against the image and its executable lowering.
The check is part of execution, not a postulate about the lowered body. -/
def check (image : Array String) : Bool :=
  pinnedCapture.check image && decide (compile pinnedText = some Validate.validateCode)

theorem checked {image} (ok : check image = true) :
    pinnedCapture.check image = true ∧ compile pinnedText = some Validate.validateCode := by
  simpa [check] using ok

end RegexRel.OneReader.MatchValidatorService
