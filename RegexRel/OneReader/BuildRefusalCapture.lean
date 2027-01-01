import RegexRel.OneReader.ParserGroupCode

namespace RegexRel.OneReader.BuildRefusalCapture
open LinkedBodies (Capture)
open ParserGroupCode (Body)
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

def refusalCapture : Capture := ⟨76501, 76542, "fn build_refusal_report(_1: Query, _2: &str, _3: NfaBuildError, _4: (usize, std::option::Option<usize>), _5: &Config, _6: (Duration, Duration), _7: &dyn RelationBackend) -> report::Report {", [
  (["_11 = discriminant(_3);"], "switchInt(move _11) -> [0: bb4, 1: bb3, 2: bb2, otherwise: bb1];"),
  ([], "unreachable;"),
  (["_14 = BackendStatus::StateLimit;", "_10 = (const \"RR_BUILD_DEPTH_LIMIT\", move _14);"], "goto -> bb5;"),
  (["_13 = BackendStatus::Timeout;", "_10 = (const \"RR_BUILD_TIMEOUT\", move _13);"], "goto -> bb5;"),
  (["_12 = BackendStatus::StateLimit;", "_10 = (const \"RR_BUILD_STATE_LIMIT\", move _12);"], "goto -> bb5;"),
  (["_8 = copy (_10.0: &str);", "_9 = copy (_10.1: analysis::BackendStatus);", "_16 = std::option::Option::<std::string::String>::None;", "_17 = std::option::Option::<std::string::String>::None;", "_15 = BackendResult { status: copy _9, witness: move _16, relation: move _17, visited_states: const 0_usize, generated_transitions: const 0_usize, analysis_ms: const 0_u128, witness_extraction_ms: const 0_u128 };", "_19 = Verdict::Unknown;", "_20 = std::option::Option::<Witness>::None;"], "_21 = NfaBuildError::message(copy _3) -> [return: bb6, unwind unreachable];"),
  (["_22 = copy (_4.0: usize);", "_23 = copy (_4.1: std::option::Option<usize>);", "_24 = copy (_6.0: std::time::Duration);", "_25 = copy (_6.1: std::time::Duration);"], "_18 = base_report(copy _1, move _19, move _20, copy _8, copy _21, move _22, move _23, copy _15, copy _5, move _24, move _25, copy _7) -> [return: bb7, unwind unreachable];"),
  ([], "_27 = <str as ToOwned>::to_owned(copy _2) -> [return: bb8, unwind unreachable];"),
  (["_26 = std::option::Option::<std::string::String>::Some(move _27);"], "drop(((_18.6: report::Diagnostic).2: std::option::Option<std::string::String>)) -> [return: bb9, unwind unreachable];"),
  (["((_18.6: report::Diagnostic).2: std::option::Option<std::string::String>) = move _26;", "_28 = std::option::Option::<OrientationSelection>::None;"], "drop(((_18.2: report::BackendInfo).3: std::option::Option<report::OrientationSelection>)) -> [return: bb10, unwind unreachable];"),
  (["((_18.2: report::BackendInfo).3: std::option::Option<report::OrientationSelection>) = move _28;", "_0 = move _18;"], "return;")]⟩
def refusalHeader : Array String := #[
  "    debug query => _1;",
  "    debug input => _2;",
  "    debug error => _3;",
  "    debug states => _4;",
  "    debug config => _5;",
  "    debug elapsed => _6;",
  "    debug backend => _7;",
  "    let mut _0: report::Report;",
  "    let _8: &str;",
  "    let _9: analysis::BackendStatus;",
  "    let mut _10: (&str, analysis::BackendStatus);",
  "    let mut _11: isize;",
  "    let mut _12: analysis::BackendStatus;",
  "    let mut _13: analysis::BackendStatus;",
  "    let mut _14: analysis::BackendStatus;",
  "    let mut _16: std::option::Option<std::string::String>;",
  "    let mut _17: std::option::Option<std::string::String>;",
  "    let mut _19: report::Verdict;",
  "    let mut _20: std::option::Option<report::Witness>;",
  "    let _21: &str;",
  "    let mut _22: usize;",
  "    let mut _23: std::option::Option<usize>;",
  "    let mut _24: std::time::Duration;",
  "    let mut _25: std::time::Duration;",
  "    let mut _26: std::option::Option<std::string::String>;",
  "    let mut _27: std::string::String;",
  "    let mut _28: std::option::Option<report::OrientationSelection>;",
  "    scope 1 {",
  "        debug id => _8;",
  "        debug status => _9;",
  "        let _15: analysis::BackendResult;",
  "        scope 2 {",
  "            debug outcome => _15;",
  "            let mut _18: report::Report;",
  "            scope 3 {",
  "                debug report => _18;",
  "            }",
  "        }",
  "    }",
  ""]
def refusalTypes : List (Nat × String) := [(0, "report::Report"), (1, "Query"), (2, "&str"), (3, "NfaBuildError"), (4, "(usize, std::option::Option<usize>)"), (5, "&Config"), (6, "(Duration, Duration)"), (7, "&dyn RelationBackend"), (8, "&str"), (9, "analysis::BackendStatus"), (10, "(&str, analysis::BackendStatus)"), (11, "isize"), (12, "analysis::BackendStatus"), (13, "analysis::BackendStatus"), (14, "analysis::BackendStatus"), (15, "analysis::BackendResult"), (16, "std::option::Option<std::string::String>"), (17, "std::option::Option<std::string::String>"), (18, "report::Report"), (19, "report::Verdict"), (20, "std::option::Option<report::Witness>"), (21, "&str"), (22, "usize"), (23, "std::option::Option<usize>"), (24, "std::time::Duration"), (25, "std::time::Duration"), (26, "std::option::Option<std::string::String>"), (27, "std::string::String"), (28, "std::option::Option<report::OrientationSelection>")]
def refusalBody : Body := ⟨refusalCapture, refusalHeader, refusalTypes⟩
def refusalRead := refusalBody.lower

end RegexRel.OneReader.BuildRefusalCapture
