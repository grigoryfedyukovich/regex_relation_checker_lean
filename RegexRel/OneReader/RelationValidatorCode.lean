import RegexRel.OneReader.ReportHelpers
import RegexRel.OneReader.RelationClassifier
namespace RegexRel.OneReader.RelationValidator
def binaryCapture : LinkedBodies.Capture := ⟨16474,16543, "fn validate_binary_witness(_1: &mut report::Report, _2: Query, _3: &Nfa, _4: &Nfa) -> Result<(), AnalyzeError> {", [
  (["_7 = &mut ((*_1).5: std::option::Option<report::Witness>);"], "_6 = std::option::Option::<Witness>::as_mut(move _7) -> [return: bb1, unwind unreachable];"),
  (["_8 = discriminant(_6);"], "switchInt(move _8) -> [1: bb2, 0: bb3, otherwise: bb24];"),
  (["_5 = move ((_6 as Some).0: &mut report::Witness);"], "_9 = Instant::now() -> [return: bb4, unwind unreachable];"),
  (["_0 = Result::<(), AnalyzeError>::Ok(const ());"], "goto -> bb23;"),
  (["_12 = &((*_5).0: std::string::String);"], "_11 = <std::string::String as Deref>::deref(copy _12) -> [return: bb5, unwind unreachable];"),
  ([], "_10 = Nfa::matches(copy _3, copy _11) -> [return: bb6, unwind unreachable];"),
  (["_15 = &((*_5).0: std::string::String);"], "_14 = <std::string::String as Deref>::deref(copy _15) -> [return: bb7, unwind unreachable];"),
  ([], "_13 = Nfa::matches(copy _4, copy _14) -> [return: bb8, unwind unreachable];"),
  ([], "_16 = analysis::classify_relation(copy _2, copy _10, copy _13) -> [return: bb9, unwind unreachable];"),
  (["_32 = discriminant(_16);"], "switchInt(move _32) -> [1: bb17, 0: bb10, otherwise: bb24];"),
  (["_22 = &((*_5).0: std::string::String);", "_23 = &_10;", "_24 = &_13;", "_21 = (move _22, move _23, move _24);", "_40 = no_retag copy (_21.0: &std::string::String);"], "_26 = core::fmt::rt::Argument::<'_>::new_debug::<std::string::String>(copy _40) -> [return: bb11, unwind unreachable];"),
  (["_41 = no_retag copy (_21.1: &bool);"], "_27 = core::fmt::rt::Argument::<'_>::new_display::<bool>(copy _41) -> [return: bb12, unwind unreachable];"),
  (["_42 = no_retag copy (_21.2: &bool);"], "_28 = core::fmt::rt::Argument::<'_>::new_display::<bool>(copy _42) -> [return: bb13, unwind unreachable];"),
  (["_25 = [move _26, move _27, move _28];", "_29 = const b\"\\x08witness \\xc0\\x12 replayed as left=\\xc0\\x08, right=\\xc0\\x00\";", "_30 = &_25;"], "_20 = Arguments::<'_>::new::<41, 3>(move _29, copy _30) -> [return: bb14, unwind unreachable];"),
  ([], "_19 = format(move _20) -> [return: bb15, unwind unreachable];"),
  ([], "_18 = must_use::<std::string::String>(move _19) -> [return: bb16, unwind unreachable];"),
  (["_17 = AnalyzeError::Internal(move _18);", "_0 = Result::<(), AnalyzeError>::Err(move _17);"], "goto -> bb23;"),
  (["_31 = copy ((_16 as Some).0: &str);"], "_33 = <str as ToOwned>::to_owned(copy _31) -> [return: bb18, unwind unreachable];"),
  ([], "drop(((*_5).1: std::string::String)) -> [return: bb19, unwind unreachable];"),
  (["((*_5).1: std::string::String) = move _33;", "_37 = &_9;"], "_36 = Instant::elapsed(move _37) -> [return: bb20, unwind unreachable];"),
  (["_35 = &_36;"], "_34 = Duration::as_millis(move _35) -> [return: bb21, unwind unreachable];"),
  (["((((*_1).7: report::Statistics).7: report::Timings).4: u128) = move _34;", "_39 = &mut (((*_1).7: report::Statistics).7: report::Timings);"], "_38 = Timings::refresh_total(move _39) -> [return: bb22, unwind unreachable];"),
  (["_0 = Result::<(), AnalyzeError>::Ok(const ());"], "goto -> bb23;"),
  ([], "return;"),
  ([], "unreachable;")]⟩
def emptyCapture : LinkedBodies.Capture := ⟨16676,16720, "fn validate_empty_witness(_1: &mut report::Report, _2: &Nfa) -> Result<(), AnalyzeError> {", [
  (["_5 = &mut ((*_1).5: std::option::Option<report::Witness>);"], "_4 = std::option::Option::<Witness>::as_mut(move _5) -> [return: bb1, unwind unreachable];"),
  (["_6 = discriminant(_4);"], "switchInt(move _6) -> [1: bb2, 0: bb3, otherwise: bb19];"),
  (["_3 = move ((_4 as Some).0: &mut report::Witness);"], "_7 = Instant::now() -> [return: bb4, unwind unreachable];"),
  (["_0 = Result::<(), AnalyzeError>::Ok(const ());"], "goto -> bb18;"),
  (["_10 = &((*_3).0: std::string::String);"], "_9 = <std::string::String as Deref>::deref(copy _10) -> [return: bb5, unwind unreachable];"),
  ([], "_8 = Nfa::matches(copy _2, copy _9) -> [return: bb6, unwind unreachable];"),
  ([], "switchInt(move _8) -> [0: bb8, otherwise: bb7];"),
  (["_22 = const report::relation::IN_LANGUAGE;"], "_21 = <str as ToOwned>::to_owned(move _22) -> [return: bb13, unwind unreachable];"),
  (["_16 = &((*_3).0: std::string::String);", "_15 = (move _16,);", "_29 = no_retag copy (_15.0: &std::string::String);"], "_18 = core::fmt::rt::Argument::<'_>::new_debug::<std::string::String>(copy _29) -> [return: bb9, unwind unreachable];"),
  (["_17 = [move _18];", "_19 = const b\"\\x08witness \\xc0\\x1f did not replay in the language\\x00\";", "_20 = &_17;"], "_14 = Arguments::<'_>::new::<43, 1>(move _19, copy _20) -> [return: bb10, unwind unreachable];"),
  ([], "_13 = format(move _14) -> [return: bb11, unwind unreachable];"),
  ([], "_12 = must_use::<std::string::String>(move _13) -> [return: bb12, unwind unreachable];"),
  (["_11 = AnalyzeError::Internal(move _12);", "_0 = Result::<(), AnalyzeError>::Err(move _11);"], "goto -> bb18;"),
  ([], "drop(((*_3).1: std::string::String)) -> [return: bb14, unwind unreachable];"),
  (["((*_3).1: std::string::String) = move _21;", "_26 = &_7;"], "_25 = Instant::elapsed(move _26) -> [return: bb15, unwind unreachable];"),
  (["_24 = &_25;"], "_23 = Duration::as_millis(move _24) -> [return: bb16, unwind unreachable];"),
  (["((((*_1).7: report::Statistics).7: report::Timings).4: u128) = move _23;", "_28 = &mut (((*_1).7: report::Statistics).7: report::Timings);"], "_27 = Timings::refresh_total(move _28) -> [return: bb17, unwind unreachable];"),
  (["_0 = Result::<(), AnalyzeError>::Ok(const ());"], "goto -> bb18;"),
  ([], "return;"),
  ([], "unreachable;")]⟩
def binaryCode : List Code := [{ body := [({ base := 7, path := [] }, Rhs.ref { base := 1, path := [Step.deref, Step.field 5] })], last := End.call { base := 6, path := [] } "std::option::Option::<Witness>::as_mut" [Arg.at { base := 7, path := [] }] 1 },
  { body := [({ base := 8, path := [] }, Rhs.disc { base := 6, path := [] })], last := End.switch (Arg.at { base := 8, path := [] }) [(1, 2), (0, 3)] (some 24) },
  { body := [({ base := 5, path := [] }, Rhs.use (Arg.at { base := 6, path := [Step.variant "Some", Step.field 0] }))], last := End.call { base := 9, path := [] } "Instant::now" [] 4 },
  { body := [({ base := 0, path := [] }, Rhs.make "Ok" [Arg.unit])], last := End.goto 23 },
  { body := [({ base := 12, path := [] }, Rhs.ref { base := 5, path := [Step.deref, Step.field 0] })], last := End.call { base := 11, path := [] } "<std::string::String as Deref>::deref" [Arg.at { base := 12, path := [] }] 5 },
  { body := [], last := End.call { base := 10, path := [] } "Nfa::matches" [Arg.at { base := 3, path := [] }, Arg.at { base := 11, path := [] }] 6 },
  { body := [({ base := 15, path := [] }, Rhs.ref { base := 5, path := [Step.deref, Step.field 0] })], last := End.call { base := 14, path := [] } "<std::string::String as Deref>::deref" [Arg.at { base := 15, path := [] }] 7 },
  { body := [], last := End.call { base := 13, path := [] } "Nfa::matches" [Arg.at { base := 4, path := [] }, Arg.at { base := 14, path := [] }] 8 },
  { body := [], last := End.call { base := 16, path := [] } "analysis::classify_relation" [Arg.at { base := 2, path := [] }, Arg.at { base := 10, path := [] }, Arg.at { base := 13, path := [] }] 9 },
  { body := [({ base := 32, path := [] }, Rhs.disc { base := 16, path := [] })], last := End.switch (Arg.at { base := 32, path := [] }) [(1, 17), (0, 10)] (some 24) },
  { body := [({ base := 22, path := [] }, Rhs.ref { base := 5, path := [Step.deref, Step.field 0] }), ({ base := 23, path := [] }, Rhs.ref { base := 10, path := [] }), ({ base := 24, path := [] }, Rhs.ref { base := 13, path := [] }), ({ base := 21, path := [] }, Rhs.make "" [Arg.at { base := 22, path := [] }, Arg.at { base := 23, path := [] }, Arg.at { base := 24, path := [] }]), ({ base := 40, path := [] }, Rhs.use (Arg.at { base := 21, path := [Step.field 0] }))], last := End.call { base := 26, path := [] } "core::fmt::rt::Argument::<'_>::new_debug::<std::string::String>" [Arg.at { base := 40, path := [] }] 11 },
  { body := [({ base := 41, path := [] }, Rhs.use (Arg.at { base := 21, path := [Step.field 1] }))], last := End.call { base := 27, path := [] } "core::fmt::rt::Argument::<'_>::new_display::<bool>" [Arg.at { base := 41, path := [] }] 12 },
  { body := [({ base := 42, path := [] }, Rhs.use (Arg.at { base := 21, path := [Step.field 2] }))], last := End.call { base := 28, path := [] } "core::fmt::rt::Argument::<'_>::new_display::<bool>" [Arg.at { base := 42, path := [] }] 13 },
  { body := [({ base := 25, path := [] }, Rhs.make "[]" [Arg.at { base := 26, path := [] }, Arg.at { base := 27, path := [] }, Arg.at { base := 28, path := [] }]), ({ base := 29, path := [] }, Rhs.use (Arg.str "b\"\\x08witness \\xc0\\x12 replayed as left=\\xc0\\x08, right=\\xc0\\x00")), ({ base := 30, path := [] }, Rhs.ref { base := 25, path := [] })], last := End.call { base := 20, path := [] } "Arguments::<'_>::new::<41, 3>" [Arg.at { base := 29, path := [] }, Arg.at { base := 30, path := [] }] 14 },
  { body := [], last := End.call { base := 19, path := [] } "format" [Arg.at { base := 20, path := [] }] 15 },
  { body := [], last := End.call { base := 18, path := [] } "must_use::<std::string::String>" [Arg.at { base := 19, path := [] }] 16 },
  { body := [({ base := 17, path := [] }, Rhs.make "Internal" [Arg.at { base := 18, path := [] }]), ({ base := 0, path := [] }, Rhs.make "Err" [Arg.at { base := 17, path := [] }])], last := End.goto 23 },
  { body := [({ base := 31, path := [] }, Rhs.use (Arg.at { base := 16, path := [Step.variant "Some", Step.field 0] }))], last := End.call { base := 33, path := [] } "<str as ToOwned>::to_owned" [Arg.at { base := 31, path := [] }] 18 },
  { body := [], last := End.drop { base := 5, path := [Step.deref, Step.field 1] } 19 },
  { body := [({ base := 5, path := [Step.deref, Step.field 1] }, Rhs.use (Arg.at { base := 33, path := [] })), ({ base := 37, path := [] }, Rhs.ref { base := 9, path := [] })], last := End.call { base := 36, path := [] } "Instant::elapsed" [Arg.at { base := 37, path := [] }] 20 },
  { body := [({ base := 35, path := [] }, Rhs.ref { base := 36, path := [] })], last := End.call { base := 34, path := [] } "Duration::as_millis" [Arg.at { base := 35, path := [] }] 21 },
  { body := [({ base := 1, path := [Step.deref, Step.field 7, Step.field 7, Step.field 4] }, Rhs.use (Arg.at { base := 34, path := [] })), ({ base := 39, path := [] }, Rhs.ref { base := 1, path := [Step.deref, Step.field 7, Step.field 7] })], last := End.call { base := 38, path := [] } "Timings::refresh_total" [Arg.at { base := 39, path := [] }] 22 },
  { body := [({ base := 0, path := [] }, Rhs.make "Ok" [Arg.unit])], last := End.goto 23 },
  { body := [], last := End.ret },
  { body := [], last := End.stop }]
def binaryBody : ReportHelpers.CheckedBody := ⟨binaryCapture,binaryCode⟩
#guard decide (compile binaryCapture.text = some binaryCode)
def emptyCode : List Code := [{ body := [({ base := 5, path := [] }, Rhs.ref { base := 1, path := [Step.deref, Step.field 5] })], last := End.call { base := 4, path := [] } "std::option::Option::<Witness>::as_mut" [Arg.at { base := 5, path := [] }] 1 },
  { body := [({ base := 6, path := [] }, Rhs.disc { base := 4, path := [] })], last := End.switch (Arg.at { base := 6, path := [] }) [(1, 2), (0, 3)] (some 19) },
  { body := [({ base := 3, path := [] }, Rhs.use (Arg.at { base := 4, path := [Step.variant "Some", Step.field 0] }))], last := End.call { base := 7, path := [] } "Instant::now" [] 4 },
  { body := [({ base := 0, path := [] }, Rhs.make "Ok" [Arg.unit])], last := End.goto 18 },
  { body := [({ base := 10, path := [] }, Rhs.ref { base := 3, path := [Step.deref, Step.field 0] })], last := End.call { base := 9, path := [] } "<std::string::String as Deref>::deref" [Arg.at { base := 10, path := [] }] 5 },
  { body := [], last := End.call { base := 8, path := [] } "Nfa::matches" [Arg.at { base := 2, path := [] }, Arg.at { base := 9, path := [] }] 6 },
  { body := [], last := End.switch (Arg.at { base := 8, path := [] }) [(0, 8)] (some 7) },
  { body := [({ base := 22, path := [] }, Rhs.use (Arg.named "report::relation::IN_LANGUAGE"))], last := End.call { base := 21, path := [] } "<str as ToOwned>::to_owned" [Arg.at { base := 22, path := [] }] 13 },
  { body := [({ base := 16, path := [] }, Rhs.ref { base := 3, path := [Step.deref, Step.field 0] }), ({ base := 15, path := [] }, Rhs.make "," [Arg.at { base := 16, path := [] }]), ({ base := 29, path := [] }, Rhs.use (Arg.at { base := 15, path := [Step.field 0] }))], last := End.call { base := 18, path := [] } "core::fmt::rt::Argument::<'_>::new_debug::<std::string::String>" [Arg.at { base := 29, path := [] }] 9 },
  { body := [({ base := 17, path := [] }, Rhs.make "[]" [Arg.at { base := 18, path := [] }]), ({ base := 19, path := [] }, Rhs.use (Arg.str "b\"\\x08witness \\xc0\\x1f did not replay in the language\\x00")), ({ base := 20, path := [] }, Rhs.ref { base := 17, path := [] })], last := End.call { base := 14, path := [] } "Arguments::<'_>::new::<43, 1>" [Arg.at { base := 19, path := [] }, Arg.at { base := 20, path := [] }] 10 },
  { body := [], last := End.call { base := 13, path := [] } "format" [Arg.at { base := 14, path := [] }] 11 },
  { body := [], last := End.call { base := 12, path := [] } "must_use::<std::string::String>" [Arg.at { base := 13, path := [] }] 12 },
  { body := [({ base := 11, path := [] }, Rhs.make "Internal" [Arg.at { base := 12, path := [] }]), ({ base := 0, path := [] }, Rhs.make "Err" [Arg.at { base := 11, path := [] }])], last := End.goto 18 },
  { body := [], last := End.drop { base := 3, path := [Step.deref, Step.field 1] } 14 },
  { body := [({ base := 3, path := [Step.deref, Step.field 1] }, Rhs.use (Arg.at { base := 21, path := [] })), ({ base := 26, path := [] }, Rhs.ref { base := 7, path := [] })], last := End.call { base := 25, path := [] } "Instant::elapsed" [Arg.at { base := 26, path := [] }] 15 },
  { body := [({ base := 24, path := [] }, Rhs.ref { base := 25, path := [] })], last := End.call { base := 23, path := [] } "Duration::as_millis" [Arg.at { base := 24, path := [] }] 16 },
  { body := [({ base := 1, path := [Step.deref, Step.field 7, Step.field 7, Step.field 4] }, Rhs.use (Arg.at { base := 23, path := [] })), ({ base := 28, path := [] }, Rhs.ref { base := 1, path := [Step.deref, Step.field 7, Step.field 7] })], last := End.call { base := 27, path := [] } "Timings::refresh_total" [Arg.at { base := 28, path := [] }] 17 },
  { body := [({ base := 0, path := [] }, Rhs.make "Ok" [Arg.unit])], last := End.goto 18 },
  { body := [], last := End.ret },
  { body := [], last := End.stop }]
def emptyBody : ReportHelpers.CheckedBody := ⟨emptyCapture,emptyCode⟩
#guard decide (compile emptyCapture.text = some emptyCode)

def inLanguageGate (image : Array String) : Bool :=
  image[64024]? == some "const IN_LANGUAGE: &str = const \"in_language\";"

def binaryCheck (image : Array String) : Bool :=
  binaryBody.check image && RelationClassifier.check image

def emptyCheck (image : Array String) : Bool :=
  emptyBody.check image && inLanguageGate image

theorem binaryCheck_parts {image} (ok : binaryCheck image = true) :
    binaryBody.check image = true ∧ RelationClassifier.check image = true :=
  Bool.and_eq_true_iff.mp ok

theorem emptyCheck_parts {image} (ok : emptyCheck image = true) :
    emptyBody.check image = true ∧ inLanguageGate image = true :=
  Bool.and_eq_true_iff.mp ok

end RegexRel.OneReader.RelationValidator
