import RegexRel.OneReader.ParserAtomNextWhole

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open ParserGroup (code56131)
open RustParserStream
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def leafBB17 : Code := { body := [((⟨16, []⟩),              Rhs.ref (⟨1, [Step.deref]⟩))],    last := End.call              (⟨15, []⟩)              "Parser::<'_>::peek"              [Arg.at (⟨16, []⟩)]              18 }
theorem leafAt17 : code56131[17]? = some leafBB17 := rfl

def leafBB18 : Code := { body := [((⟨17, []⟩), Rhs.disc (⟨15, []⟩))],    last := End.switch              (Arg.at (⟨17, []⟩))              [(1, 20), (0, 19)]              (some 4) }
theorem leafAt18 : code56131[18]? = some leafBB18 := rfl

def leafBB19 : Code := { body := [((⟨14, []⟩), Rhs.use (Arg.bool false))],    last := End.goto 22 }
theorem leafAt19 : code56131[19]? = some leafBB19 := rfl

def leafBB20 : Code := { body := [((⟨200, []⟩),              Rhs.cast                (Cast.integer 32 false)                (Arg.at                  (⟨15, [Step.variant "Some",                             Step.field 0,                             Step.field 1]⟩)))],    last := End.switch (Arg.at (⟨200, []⟩)) [(63, 21)] (some 19) }
theorem leafAt20 : code56131[20]? = some leafBB20 := rfl

def leafBB21 : Code := { body := [((⟨14, []⟩), Rhs.use (Arg.bool true))],    last := End.goto 22 }
theorem leafAt21 : code56131[21]? = some leafBB21 := rfl

def leafBB22 : Code := { body := [],    last := End.switch (Arg.at (⟨14, []⟩)) [(0, 30)] (some 23) }
theorem leafAt22 : code56131[22]? = some leafBB22 := rfl

def leafBB23 : Code := { body := [((⟨21, []⟩),              Rhs.ref (⟨1, [Step.deref]⟩))],    last := End.call              (⟨20, []⟩)              "Parser::<'_>::peek"              [Arg.at (⟨21, []⟩)]              24 }
theorem leafAt23 : code56131[23]? = some leafBB23 := rfl

def leafBB24 : Code := { body := [((⟨22, []⟩), Rhs.use (Arg.str "checked above"))],    last := End.call              (⟨19, []⟩)              "std::option::Option::<(usize, char)>::expect"              [Arg.at (⟨20, []⟩),               Arg.at (⟨22, []⟩)]              25 }
theorem leafAt24 : code56131[24]? = some leafBB24 := rfl

def leafBB25 : Code := { body := [((⟨18, []⟩),              Rhs.use                (Arg.at (⟨19, [Step.field 0]⟩))),             ((⟨27, []⟩),              Rhs.wordOp                "AddWithOverflow"                64                (Arg.at (⟨18, []⟩))                (Arg.nat 1))],    last := End.check              false              (Arg.at (⟨27, [Step.field 1]⟩))              26 }
theorem leafAt25 : code56131[25]? = some leafBB25 := rfl

def leafBB26 : Code := { body := [((⟨26, []⟩),              Rhs.use                (Arg.at (⟨27, [Step.field 0]⟩)))],    last := End.call              (⟨25, []⟩)              "Span::new"              [Arg.at (⟨2, []⟩), Arg.at (⟨26, []⟩)]              27 }
theorem leafAt26 : code56131[26]? = some leafBB26 := rfl

def leafBB27 : Code := { body := [],    last := End.call              (⟨24, []⟩)              "FrontendError::unsupported::<&str>"              [Arg.str "lookaround, inline flags, and non-capturing group prefixes are not supported",               Arg.at (⟨25, []⟩)]              28 }
theorem leafAt27 : code56131[27]? = some leafBB27 := rfl

def leafBB28 : Code := { body := [],    last := End.call              (⟨23, []⟩)              "FrontendError::with_hint::<&str>"              [Arg.at (⟨24, []⟩),               Arg.str "use a plain capturing group; capture identity has no semantic effect"]              29 }
theorem leafAt28 : code56131[28]? = some leafBB28 := rfl

def leafBB29 : Code := { body := [((⟨0, []⟩),              Rhs.make "Err" [Arg.at (⟨23, []⟩)])],    last := End.goto 71 }
theorem leafAt29 : code56131[29]? = some leafBB29 := rfl

def leafBB30 : Code := { body := [],    last := End.call              (⟨30, []⟩)              "Parser::<'_>::parse_alt"              [Arg.at (⟨1, []⟩)]              31 }
theorem leafAt30 : code56131[30]? = some leafBB30 := rfl

def leafBB31 : Code := { body := [],    last := End.call              (⟨29, []⟩)              "<Result<Expr, FrontendError> as Try>::branch"              [Arg.at (⟨30, []⟩)]              32 }
theorem leafAt31 : code56131[31]? = some leafBB31 := rfl

def leafBB32 : Code := { body := [((⟨31, []⟩), Rhs.disc (⟨29, []⟩))],    last := End.switch              (Arg.at (⟨31, []⟩))              [(0, 33), (1, 34)]              (some 4) }
theorem leafAt32 : code56131[32]? = some leafBB32 := rfl

def leafBB33 : Code := { body := [((⟨33, []⟩),              Rhs.use                (Arg.at                  (⟨29, [Step.variant "Continue", Step.field 0]⟩))),             ((⟨28, []⟩),              Rhs.use (Arg.at (⟨33, []⟩)))],    last := End.call              (⟨39, []⟩)              "Parser::<'_>::bump"              [Arg.at (⟨1, []⟩)]              38 }
theorem leafAt33 : code56131[33]? = some leafBB33 := rfl

def leafBB34 : Code := { body := [((⟨32, []⟩),              Rhs.use                (Arg.at                  (⟨29, [Step.variant "Break", Step.field 0]⟩)))],    last := End.call              (⟨0, []⟩)              "<Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual"              [Arg.at (⟨32, []⟩)]              71 }
theorem leafAt34 : code56131[34]? = some leafBB34 := rfl

def leafBB35 : Code := { body := [],    last := End.call              (⟨35, []⟩)              "Span::new"              [Arg.at (⟨2, []⟩), Arg.at (⟨36, []⟩)]              36 }
theorem leafAt35 : code56131[35]? = some leafBB35 := rfl

def leafBB36 : Code := { body := [],    last := End.call              (⟨34, []⟩)              "FrontendError::syntax::<&str>"              [Arg.str "unterminated group", Arg.at (⟨35, []⟩)]              37 }
theorem leafAt36 : code56131[36]? = some leafBB36 := rfl

def leafBB37 : Code := { body := [((⟨0, []⟩),              Rhs.make "Err" [Arg.at (⟨34, []⟩)])],    last := End.goto 70 }
theorem leafAt37 : code56131[37]? = some leafBB37 := rfl

def leafBB38 : Code := { body := [((⟨40, []⟩), Rhs.disc (⟨39, []⟩))],    last := End.switch              (Arg.at (⟨40, []⟩))              [(1, 39), (0, 40)]              (some 4) }
theorem leafAt38 : code56131[38]? = some leafBB38 := rfl

def leafBB39 : Code := { body := [((⟨37, []⟩),              Rhs.use                (Arg.at                  (⟨39, [Step.variant "Some",                             Step.field 0,                             Step.field 0]⟩))),             ((⟨38, []⟩),              Rhs.use                (Arg.at                  (⟨39, [Step.variant "Some",                             Step.field 0,                             Step.field 1]⟩))),             ((⟨41, []⟩),              Rhs.op                "Ne"                [Arg.at (⟨38, []⟩), Arg.char ')'])],    last := End.switch (Arg.at (⟨41, []⟩)) [(0, 50)] (some 41) }
theorem leafAt39 : code56131[39]? = some leafBB39 := rfl

def leafBB40 : Code := { body := [((⟨92, []⟩),              Rhs.use                (Arg.at                  (⟨1, [Step.deref, Step.field 0]⟩)))],    last := End.call              (⟨36, []⟩)              "core::str::<impl str>::len"              [Arg.at (⟨92, []⟩)]              35 }
theorem leafAt40 : code56131[40]? = some leafBB40 := rfl

def leafBB41 : Code := { body := [((⟨47, []⟩), Rhs.ref (⟨38, []⟩)),             ((⟨46, []⟩),              Rhs.make "," [Arg.at (⟨47, []⟩)]),             ((⟨93, []⟩),              Rhs.use                (Arg.at (⟨46, [Step.field 0]⟩)))],    last := End.call              (⟨49, []⟩)              "core::fmt::rt::Argument::<'_>::new_debug::<char>"              [Arg.at (⟨93, []⟩)]              42 }
theorem leafAt41 : code56131[41]? = some leafBB41 := rfl

def leafBB42 : Code := { body := [((⟨48, []⟩),              Rhs.make "[]" [Arg.at (⟨49, []⟩)]),             ((⟨50, []⟩),              Rhs.use (Arg.str "b\"\\x14expected \\')\\', found \\xc0\\x00")),             ((⟨51, []⟩), Rhs.ref (⟨48, []⟩))],    last := End.call              (⟨45, []⟩)              "Arguments::<'_>::new::<23, 1>"              [Arg.at (⟨50, []⟩),               Arg.at (⟨51, []⟩)]              43 }
theorem leafAt42 : code56131[42]? = some leafBB42 := rfl

def leafBB43 : Code := { body := [],    last := End.call              (⟨44, []⟩)              "format"              [Arg.at (⟨45, []⟩)]              44 }
theorem leafAt43 : code56131[43]? = some leafBB43 := rfl

def leafBB44 : Code := { body := [],    last := End.call              (⟨43, []⟩)              "must_use::<std::string::String>"              [Arg.at (⟨44, []⟩)]              45 }
theorem leafAt44 : code56131[44]? = some leafBB44 := rfl

def leafBB45 : Code := { body := [],    last := End.call              (⟨54, []⟩)              "char::methods::<impl char>::len_utf8"              [Arg.at (⟨38, []⟩)]              46 }
theorem leafAt45 : code56131[45]? = some leafBB45 := rfl

def leafBB46 : Code := { body := [((⟨55, []⟩),              Rhs.wordOp                "AddWithOverflow"                64                (Arg.at (⟨37, []⟩))                (Arg.at (⟨54, []⟩)))],    last := End.check              false              (Arg.at (⟨55, [Step.field 1]⟩))              47 }
theorem leafAt46 : code56131[46]? = some leafBB46 := rfl

def leafBB47 : Code := { body := [((⟨53, []⟩),              Rhs.use                (Arg.at (⟨55, [Step.field 0]⟩)))],    last := End.call              (⟨52, []⟩)              "Span::new"              [Arg.at (⟨37, []⟩),               Arg.at (⟨53, []⟩)]              48 }
theorem leafAt47 : code56131[47]? = some leafBB47 := rfl

def leafBB48 : Code := { body := [],    last := End.call              (⟨42, []⟩)              "FrontendError::syntax::<std::string::String>"              [Arg.at (⟨43, []⟩),               Arg.at (⟨52, []⟩)]              49 }
theorem leafAt48 : code56131[48]? = some leafBB48 := rfl

def leafBB49 : Code := { body := [((⟨0, []⟩),              Rhs.make "Err" [Arg.at (⟨42, []⟩)])],    last := End.goto 70 }
theorem leafAt49 : code56131[49]? = some leafBB49 := rfl

def leafBB50 : Code := { body := [((⟨57, []⟩),              Rhs.use                (Arg.at (⟨28, [Step.field 0]⟩))),             ((⟨60, []⟩),              Rhs.wordOp                "AddWithOverflow"                64                (Arg.at (⟨37, []⟩))                (Arg.nat 1))],    last := End.check              false              (Arg.at (⟨60, [Step.field 1]⟩))              51 }
theorem leafAt50 : code56131[50]? = some leafBB50 := rfl

def leafBB51 : Code := { body := [((⟨59, []⟩),              Rhs.use                (Arg.at (⟨60, [Step.field 0]⟩)))],    last := End.call              (⟨58, []⟩)              "Span::new"              [Arg.at (⟨2, []⟩), Arg.at (⟨59, []⟩)]              52 }
theorem leafAt51 : code56131[51]? = some leafBB51 := rfl

def leafBB52 : Code := { body := [],    last := End.call              (⟨56, []⟩)              "Expr::new"              [Arg.at (⟨57, []⟩),               Arg.at (⟨58, []⟩)]              53 }
theorem leafAt52 : code56131[52]? = some leafBB52 := rfl

def leafBB53 : Code := { body := [((⟨0, []⟩),              Rhs.make "Ok" [Arg.at (⟨56, []⟩)])],    last := End.goto 71 }
theorem leafAt53 : code56131[53]? = some leafBB53 := rfl

def leafBB70 : Code := { body := [], last := End.drop (⟨28, []⟩) 71 }
theorem leafAt70 : code56131[70]? = some leafBB70 := rfl

end RegexRel.OneReader.ParserAtomLeaves
