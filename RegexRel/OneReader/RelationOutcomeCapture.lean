import RegexRel.OneReader.MatchOutcomePacket
import RegexRel.OneReader.ReportBackendMetadataCallers

/-! Real binary and empty relation report MIR bodies: the common interpreter reads and executes all 41 blocks. -/
namespace RegexRel.OneReader.RelationOutcomeCapture
open LinkedBodies (Capture)
open ReportHelpers (CheckedBody)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

def binaryCapture : Capture := ⟨15378, 15446,
  "fn report_from_binary_outcome(_1: Query, _2: &Nfa, _3: &Nfa, _4: BackendResult, _5: &Config, _6: Duration, _7: Duration, _8: &dyn RelationBackend) -> report::Report {",
  [(["_14 = discriminant((_4.0: analysis::BackendStatus));"], "switchInt(move _14) -> [0: bb6, 1: bb5, 2: bb4, 3: bb3, 4: bb2, otherwise: bb1];"),
   ([], "unreachable;"),
   (["_47 = Verdict::Unknown;", "_48 = std::option::Option::<Witness>::None;", "_13 = (move _47, const \"RR_UNSUPPORTED\", const \"this backend does not implement this entry point directly (internal error)\", move _48);"], "goto -> bb24;"),
   (["_45 = Verdict::Unknown;", "_46 = std::option::Option::<Witness>::None;", "_13 = (move _45, const \"RR_TIMEOUT\", const \"analysis reached the configured timeout\", move _46);"], "goto -> bb24;"),
   (["_43 = Verdict::Unknown;", "_44 = std::option::Option::<Witness>::None;", "_13 = (move _43, const \"RR_STATE_LIMIT\", const \"analysis reached the configured product-state limit\", move _44);"], "goto -> bb24;"),
   (["_34 = discriminant(_1);"], "switchInt(move _34) -> [0: bb19, 1: bb22, 2: bb21, 3: bb20, 4: bb19, otherwise: bb1];"),
   (["_17 = &(_4.2: std::option::Option<std::string::String>);"], "_16 = std::option::Option::<std::string::String>::as_deref(move _17) -> [return: bb7, unwind unreachable];"),
   (["_18 = const \"counterexample\";"], "_15 = std::option::Option::<&str>::unwrap_or(move _16, move _18) -> [return: bb8, unwind unreachable];"),
   (["_21 = &(_4.1: std::option::Option<std::string::String>);"], "_20 = <std::option::Option<std::string::String> as Clone>::clone(move _21) -> [return: bb9, unwind unreachable];"),
   ([], "_19 = std::option::Option::<std::string::String>::unwrap_or_default(move _20) -> [return: bb10, unwind unreachable];"),
   (["_22 = discriminant(_1);"], "switchInt(move _22) -> [0: bb11, 1: bb14, 2: bb13, 3: bb12, 4: bb11, otherwise: bb1];"),
   ([], "_33 = Arguments::<'_>::from_str_nonconst(const \"internal error: entered unreachable code: binary outcome with non-binary query\") -> [return: bb18, unwind unreachable];"),
   (["_29 = Verdict::No;"], "_31 = Witness::new::<&str>(copy _19, copy _15) -> [return: bb17, unwind unreachable];"),
   (["_26 = Verdict::No;"], "_28 = Witness::new::<&str>(copy _19, copy _15) -> [return: bb16, unwind unreachable];"),
   (["_23 = Verdict::Yes;"], "_25 = Witness::new::<&str>(copy _19, copy _15) -> [return: bb15, unwind unreachable];"),
   (["_24 = std::option::Option::<Witness>::Some(move _25);", "_13 = (move _23, const \"RR_OVERLAP_NONEMPTY\", const \"the two languages overlap\", move _24);"], "goto -> bb24;"),
   (["_27 = std::option::Option::<Witness>::Some(move _28);", "_13 = (move _26, const \"RR_INCLUDE_COUNTEREXAMPLE\", const \"the left language is not included in the right language\", move _27);"], "goto -> bb24;"),
   (["_30 = std::option::Option::<Witness>::Some(move _31);", "_13 = (move _29, const \"RR_EQUIV_COUNTEREXAMPLE\", const \"the two languages are not equivalent\", move _30);"], "goto -> bb24;"),
   ([], "_32 = panic_fmt(move _33) -> unwind unreachable;"),
   ([], "_42 = Arguments::<'_>::from_str_nonconst(const \"internal error: entered unreachable code: binary outcome with non-binary query\") -> [return: bb23, unwind unreachable];"),
   (["_39 = Verdict::Yes;", "_40 = std::option::Option::<Witness>::None;", "_13 = (move _39, const \"RR_EQUIVALENT\", const \"the two languages are equivalent\", move _40);"], "goto -> bb24;"),
   (["_37 = Verdict::Yes;", "_38 = std::option::Option::<Witness>::None;", "_13 = (move _37, const \"RR_INCLUDED\", const \"the left language is included in the right language\", move _38);"], "goto -> bb24;"),
   (["_35 = Verdict::No;", "_36 = std::option::Option::<Witness>::None;", "_13 = (move _35, const \"RR_OVERLAP_EMPTY\", const \"the two languages are disjoint\", move _36);"], "goto -> bb24;"),
   ([], "_41 = panic_fmt(move _42) -> unwind unreachable;"),
   (["_9 = copy (_13.0: report::Verdict);", "_10 = copy (_13.1: &str);", "_11 = copy (_13.2: &str);", "_12 = move (_13.3: std::option::Option<report::Witness>);", "_50 = &((*_2).0: std::vec::Vec<nfa::State>);"], "_49 = Vec::<State>::len(move _50) -> [return: bb25, unwind unreachable];"),
   (["_53 = &((*_3).0: std::vec::Vec<nfa::State>);"], "_52 = Vec::<State>::len(move _53) -> [return: bb26, unwind unreachable];"),
   (["_51 = std::option::Option::<usize>::Some(move _52);"], "_0 = base_report(copy _1, copy _9, copy _12, copy _10, copy _11, move _49, move _51, copy _4, copy _5, copy _6, copy _7, copy _8) -> [return: bb27, unwind unreachable];"),
   ([], "return;")]⟩
def binaryCode : List Code :=
  [{ body := [({ base := 14, path := [] },
               Rhs.disc { base := 4, path := [Step.field 0] })],
     last := End.switch
               (Arg.at { base := 14, path := [] })
               [(0, 6), (1, 5), (2, 4), (3, 3), (4, 2)]
               (some 1) },
   { body := [], last := End.stop },
   { body := [({ base := 47, path := [] }, Rhs.make "Unknown" []),
              ({ base := 48, path := [] }, Rhs.make "None" []),
              ({ base := 13, path := [] },
               Rhs.make
                 ""
                 [Arg.at { base := 47, path := [] },
                  Arg.str "RR_UNSUPPORTED",
                  Arg.str "this backend does not implement this entry point directly (internal error)",
                  Arg.at { base := 48, path := [] }])],
     last := End.goto 24 },
   { body := [({ base := 45, path := [] }, Rhs.make "Unknown" []),
              ({ base := 46, path := [] }, Rhs.make "None" []),
              ({ base := 13, path := [] },
               Rhs.make
                 ""
                 [Arg.at { base := 45, path := [] },
                  Arg.str "RR_TIMEOUT",
                  Arg.str "analysis reached the configured timeout",
                  Arg.at { base := 46, path := [] }])],
     last := End.goto 24 },
   { body := [({ base := 43, path := [] }, Rhs.make "Unknown" []),
              ({ base := 44, path := [] }, Rhs.make "None" []),
              ({ base := 13, path := [] },
               Rhs.make
                 ""
                 [Arg.at { base := 43, path := [] },
                  Arg.str "RR_STATE_LIMIT",
                  Arg.str "analysis reached the configured product-state limit",
                  Arg.at { base := 44, path := [] }])],
     last := End.goto 24 },
   { body := [({ base := 34, path := [] }, Rhs.disc { base := 1, path := [] })],
     last := End.switch
               (Arg.at { base := 34, path := [] })
               [(0, 19), (1, 22), (2, 21), (3, 20), (4, 19)]
               (some 1) },
   { body := [({ base := 17, path := [] },
               Rhs.ref { base := 4, path := [Step.field 2] })],
     last := End.call
               { base := 16, path := [] }
               "std::option::Option::<std::string::String>::as_deref"
               [Arg.at { base := 17, path := [] }]
               7 },
   { body := [({ base := 18, path := [] }, Rhs.use (Arg.str "counterexample"))],
     last := End.call
               { base := 15, path := [] }
               "std::option::Option::<&str>::unwrap_or"
               [Arg.at { base := 16, path := [] },
                Arg.at { base := 18, path := [] }]
               8 },
   { body := [({ base := 21, path := [] },
               Rhs.ref { base := 4, path := [Step.field 1] })],
     last := End.call
               { base := 20, path := [] }
               "<std::option::Option<std::string::String> as Clone>::clone"
               [Arg.at { base := 21, path := [] }]
               9 },
   { body := [],
     last := End.call
               { base := 19, path := [] }
               "std::option::Option::<std::string::String>::unwrap_or_default"
               [Arg.at { base := 20, path := [] }]
               10 },
   { body := [({ base := 22, path := [] }, Rhs.disc { base := 1, path := [] })],
     last := End.switch
               (Arg.at { base := 22, path := [] })
               [(0, 11), (1, 14), (2, 13), (3, 12), (4, 11)]
               (some 1) },
   { body := [],
     last := End.call
               { base := 33, path := [] }
               "Arguments::<'_>::from_str_nonconst"
               [Arg.str
                  "internal error: entered unreachable code: binary outcome with non-binary query"]
               18 },
   { body := [({ base := 29, path := [] }, Rhs.make "No" [])],
     last := End.call
               { base := 31, path := [] }
               "Witness::new::<&str>"
               [Arg.at { base := 19, path := [] },
                Arg.at { base := 15, path := [] }]
               17 },
   { body := [({ base := 26, path := [] }, Rhs.make "No" [])],
     last := End.call
               { base := 28, path := [] }
               "Witness::new::<&str>"
               [Arg.at { base := 19, path := [] },
                Arg.at { base := 15, path := [] }]
               16 },
   { body := [({ base := 23, path := [] }, Rhs.make "Yes" [])],
     last := End.call
               { base := 25, path := [] }
               "Witness::new::<&str>"
               [Arg.at { base := 19, path := [] },
                Arg.at { base := 15, path := [] }]
               15 },
   { body := [({ base := 24, path := [] },
               Rhs.make "Some" [Arg.at { base := 25, path := [] }]),
              ({ base := 13, path := [] },
               Rhs.make
                 ""
                 [Arg.at { base := 23, path := [] },
                  Arg.str "RR_OVERLAP_NONEMPTY",
                  Arg.str "the two languages overlap",
                  Arg.at { base := 24, path := [] }])],
     last := End.goto 24 },
   { body := [({ base := 27, path := [] },
               Rhs.make "Some" [Arg.at { base := 28, path := [] }]),
              ({ base := 13, path := [] },
               Rhs.make
                 ""
                 [Arg.at { base := 26, path := [] },
                  Arg.str "RR_INCLUDE_COUNTEREXAMPLE",
                  Arg.str "the left language is not included in the right language",
                  Arg.at { base := 27, path := [] }])],
     last := End.goto 24 },
   { body := [({ base := 30, path := [] },
               Rhs.make "Some" [Arg.at { base := 31, path := [] }]),
              ({ base := 13, path := [] },
               Rhs.make
                 ""
                 [Arg.at { base := 29, path := [] },
                  Arg.str "RR_EQUIV_COUNTEREXAMPLE",
                  Arg.str "the two languages are not equivalent",
                  Arg.at { base := 30, path := [] }])],
     last := End.goto 24 },
   { body := [], last := End.stop },
   { body := [],
     last := End.call
               { base := 42, path := [] }
               "Arguments::<'_>::from_str_nonconst"
               [Arg.str
                  "internal error: entered unreachable code: binary outcome with non-binary query"]
               23 },
   { body := [({ base := 39, path := [] }, Rhs.make "Yes" []),
              ({ base := 40, path := [] }, Rhs.make "None" []),
              ({ base := 13, path := [] },
               Rhs.make
                 ""
                 [Arg.at { base := 39, path := [] },
                  Arg.str "RR_EQUIVALENT",
                  Arg.str "the two languages are equivalent",
                  Arg.at { base := 40, path := [] }])],
     last := End.goto 24 },
   { body := [({ base := 37, path := [] }, Rhs.make "Yes" []),
              ({ base := 38, path := [] }, Rhs.make "None" []),
              ({ base := 13, path := [] },
               Rhs.make
                 ""
                 [Arg.at { base := 37, path := [] },
                  Arg.str "RR_INCLUDED",
                  Arg.str "the left language is included in the right language",
                  Arg.at { base := 38, path := [] }])],
     last := End.goto 24 },
   { body := [({ base := 35, path := [] }, Rhs.make "No" []),
              ({ base := 36, path := [] }, Rhs.make "None" []),
              ({ base := 13, path := [] },
               Rhs.make
                 ""
                 [Arg.at { base := 35, path := [] },
                  Arg.str "RR_OVERLAP_EMPTY",
                  Arg.str "the two languages are disjoint",
                  Arg.at { base := 36, path := [] }])],
     last := End.goto 24 },
   { body := [], last := End.stop },
   { body := [({ base := 9, path := [] },
               Rhs.use
                 (Arg.at { base := 13, path := [Step.field 0] })),
              ({ base := 10, path := [] },
               Rhs.use
                 (Arg.at { base := 13, path := [Step.field 1] })),
              ({ base := 11, path := [] },
               Rhs.use
                 (Arg.at { base := 13, path := [Step.field 2] })),
              ({ base := 12, path := [] },
               Rhs.use
                 (Arg.at { base := 13, path := [Step.field 3] })),
              ({ base := 50, path := [] },
               Rhs.ref
                 { base := 2, path := [Step.deref, Step.field 0] })],
     last := End.call
               { base := 49, path := [] }
               "Vec::<State>::len"
               [Arg.at { base := 50, path := [] }]
               25 },
   { body := [({ base := 53, path := [] },
               Rhs.ref
                 { base := 3, path := [Step.deref, Step.field 0] })],
     last := End.call
               { base := 52, path := [] }
               "Vec::<State>::len"
               [Arg.at { base := 53, path := [] }]
               26 },
   { body := [({ base := 51, path := [] },
               Rhs.make "Some" [Arg.at { base := 52, path := [] }])],
     last := End.call
               { base := 0, path := [] }
               "base_report"
               [Arg.at { base := 1, path := [] },
                Arg.at { base := 9, path := [] },
                Arg.at { base := 12, path := [] },
                Arg.at { base := 10, path := [] },
                Arg.at { base := 11, path := [] },
                Arg.at { base := 49, path := [] },
                Arg.at { base := 51, path := [] },
                Arg.at { base := 4, path := [] },
                Arg.at { base := 5, path := [] },
                Arg.at { base := 6, path := [] },
                Arg.at { base := 7, path := [] },
                Arg.at { base := 8, path := [] }]
               27 },
   { body := [], last := End.ret }]
#guard binaryCode.length == 28
#guard decide (compile binaryCapture.text = some binaryCode)
def binaryBody : CheckedBody := ⟨binaryCapture,binaryCode⟩

def emptyCapture : Capture := ⟨15706, 15745,
  "fn report_from_empty_outcome(_1: &Nfa, _2: BackendResult, _3: &Config, _4: Duration, _5: Duration, _6: &dyn RelationBackend) -> report::Report {",
  [(["_12 = discriminant((_2.0: analysis::BackendStatus));"], "switchInt(move _12) -> [0: bb6, 1: bb5, 2: bb4, 3: bb3, 4: bb2, otherwise: bb1];"),
   ([], "unreachable;"),
   (["_25 = Verdict::Unknown;", "_26 = std::option::Option::<Witness>::None;", "_11 = (move _25, const \"RR_UNSUPPORTED\", const \"this backend does not implement this entry point directly (internal error)\", move _26);"], "goto -> bb10;"),
   (["_23 = Verdict::Unknown;", "_24 = std::option::Option::<Witness>::None;", "_11 = (move _23, const \"RR_TIMEOUT\", const \"analysis reached the configured timeout\", move _24);"], "goto -> bb10;"),
   (["_21 = Verdict::Unknown;", "_22 = std::option::Option::<Witness>::None;", "_11 = (move _21, const \"RR_STATE_LIMIT\", const \"analysis reached the configured state limit\", move _22);"], "goto -> bb10;"),
   (["_19 = Verdict::Yes;", "_20 = std::option::Option::<Witness>::None;", "_11 = (move _19, const \"RR_EMPTY\", const \"the language is empty\", move _20);"], "goto -> bb10;"),
   (["_13 = Verdict::No;", "_18 = &(_2.1: std::option::Option<std::string::String>);"], "_17 = <std::option::Option<std::string::String> as Clone>::clone(move _18) -> [return: bb7, unwind unreachable];"),
   ([], "_16 = std::option::Option::<std::string::String>::unwrap_or_default(move _17) -> [return: bb8, unwind unreachable];"),
   ([], "_15 = Witness::new::<&str>(move _16, const report::relation::IN_LANGUAGE) -> [return: bb9, unwind unreachable];"),
   (["_14 = std::option::Option::<Witness>::Some(move _15);", "_11 = (move _13, const \"RR_EMPTY_WITNESS\", const \"the language is not empty\", move _14);"], "goto -> bb10;"),
   (["_7 = copy (_11.0: report::Verdict);", "_8 = copy (_11.1: &str);", "_9 = copy (_11.2: &str);", "_10 = move (_11.3: std::option::Option<report::Witness>);", "_27 = Query::Empty;", "_29 = &((*_1).0: std::vec::Vec<nfa::State>);"], "_28 = Vec::<State>::len(move _29) -> [return: bb11, unwind unreachable];"),
   (["_30 = std::option::Option::<usize>::None;"], "_0 = base_report(move _27, copy _7, copy _10, copy _8, copy _9, move _28, move _30, copy _2, copy _3, copy _4, copy _5, copy _6) -> [return: bb12, unwind unreachable];"),
   ([], "return;")]⟩
def emptyCode : List Code :=
  [{ body := [({ base := 12, path := [] },
               Rhs.disc { base := 2, path := [Step.field 0] })],
     last := End.switch
               (Arg.at { base := 12, path := [] })
               [(0, 6), (1, 5), (2, 4), (3, 3), (4, 2)]
               (some 1) },
   { body := [], last := End.stop },
   { body := [({ base := 25, path := [] }, Rhs.make "Unknown" []),
              ({ base := 26, path := [] }, Rhs.make "None" []),
              ({ base := 11, path := [] },
               Rhs.make
                 ""
                 [Arg.at { base := 25, path := [] },
                  Arg.str "RR_UNSUPPORTED",
                  Arg.str "this backend does not implement this entry point directly (internal error)",
                  Arg.at { base := 26, path := [] }])],
     last := End.goto 10 },
   { body := [({ base := 23, path := [] }, Rhs.make "Unknown" []),
              ({ base := 24, path := [] }, Rhs.make "None" []),
              ({ base := 11, path := [] },
               Rhs.make
                 ""
                 [Arg.at { base := 23, path := [] },
                  Arg.str "RR_TIMEOUT",
                  Arg.str "analysis reached the configured timeout",
                  Arg.at { base := 24, path := [] }])],
     last := End.goto 10 },
   { body := [({ base := 21, path := [] }, Rhs.make "Unknown" []),
              ({ base := 22, path := [] }, Rhs.make "None" []),
              ({ base := 11, path := [] },
               Rhs.make
                 ""
                 [Arg.at { base := 21, path := [] },
                  Arg.str "RR_STATE_LIMIT",
                  Arg.str "analysis reached the configured state limit",
                  Arg.at { base := 22, path := [] }])],
     last := End.goto 10 },
   { body := [({ base := 19, path := [] }, Rhs.make "Yes" []),
              ({ base := 20, path := [] }, Rhs.make "None" []),
              ({ base := 11, path := [] },
               Rhs.make
                 ""
                 [Arg.at { base := 19, path := [] },
                  Arg.str "RR_EMPTY",
                  Arg.str "the language is empty",
                  Arg.at { base := 20, path := [] }])],
     last := End.goto 10 },
   { body := [({ base := 13, path := [] }, Rhs.make "No" []),
              ({ base := 18, path := [] },
               Rhs.ref { base := 2, path := [Step.field 1] })],
     last := End.call
               { base := 17, path := [] }
               "<std::option::Option<std::string::String> as Clone>::clone"
               [Arg.at { base := 18, path := [] }]
               7 },
   { body := [],
     last := End.call
               { base := 16, path := [] }
               "std::option::Option::<std::string::String>::unwrap_or_default"
               [Arg.at { base := 17, path := [] }]
               8 },
   { body := [],
     last := End.call
               { base := 15, path := [] }
               "Witness::new::<&str>"
               [Arg.at { base := 16, path := [] },
                Arg.named "report::relation::IN_LANGUAGE"]
               9 },
   { body := [({ base := 14, path := [] },
               Rhs.make "Some" [Arg.at { base := 15, path := [] }]),
              ({ base := 11, path := [] },
               Rhs.make
                 ""
                 [Arg.at { base := 13, path := [] },
                  Arg.str "RR_EMPTY_WITNESS",
                  Arg.str "the language is not empty",
                  Arg.at { base := 14, path := [] }])],
     last := End.goto 10 },
   { body := [({ base := 7, path := [] },
               Rhs.use
                 (Arg.at { base := 11, path := [Step.field 0] })),
              ({ base := 8, path := [] },
               Rhs.use
                 (Arg.at { base := 11, path := [Step.field 1] })),
              ({ base := 9, path := [] },
               Rhs.use
                 (Arg.at { base := 11, path := [Step.field 2] })),
              ({ base := 10, path := [] },
               Rhs.use
                 (Arg.at { base := 11, path := [Step.field 3] })),
              ({ base := 27, path := [] }, Rhs.make "Empty" []),
              ({ base := 29, path := [] },
               Rhs.ref
                 { base := 1, path := [Step.deref, Step.field 0] })],
     last := End.call
               { base := 28, path := [] }
               "Vec::<State>::len"
               [Arg.at { base := 29, path := [] }]
               11 },
   { body := [({ base := 30, path := [] }, Rhs.make "None" [])],
     last := End.call
               { base := 0, path := [] }
               "base_report"
               [Arg.at { base := 27, path := [] },
                Arg.at { base := 7, path := [] },
                Arg.at { base := 10, path := [] },
                Arg.at { base := 8, path := [] },
                Arg.at { base := 9, path := [] },
                Arg.at { base := 28, path := [] },
                Arg.at { base := 30, path := [] },
                Arg.at { base := 2, path := [] },
                Arg.at { base := 3, path := [] },
                Arg.at { base := 4, path := [] },
                Arg.at { base := 5, path := [] },
                Arg.at { base := 6, path := [] }]
               12 },
   { body := [], last := End.ret }]
#guard emptyCode.length == 13
#guard decide (compile emptyCapture.text = some emptyCode)
def emptyBody : CheckedBody := ⟨emptyCapture,emptyCode⟩

end RegexRel.OneReader.RelationOutcomeCapture
