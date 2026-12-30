import RegexRel.OneReader.GroupSccRepeatWorld
namespace RegexRel.OneReader.ParserGroup
set_option maxRecDepth 14000
set_option maxHeartbeats 3000000
def rqBb0 : Code := { body := [((⟨88, []⟩), Rhs.use (Arg.bool false))],    last := End.call              (⟨4, []⟩)              "Parser::<'_>::parse_atom"              [Arg.at (⟨1, []⟩)]              1 }
theorem rqAt0 : code54657[0]? = some rqBb0 := rfl
def rqBb1 : Code := { body := [],    last := End.call              (⟨3, []⟩)              "<Result<Expr, FrontendError> as Try>::branch"              [Arg.at (⟨4, []⟩)]              2 }
theorem rqAt1 : code54657[1]? = some rqBb1 := rfl
def rqBb2 : Code := { body := [((⟨5, []⟩), Rhs.disc (⟨3, []⟩))],    last := End.switch              (Arg.at (⟨5, []⟩))              [(0, 4), (1, 5)]              (some 3) }
theorem rqAt2 : code54657[2]? = some rqBb2 := rfl
def rqBb3 : Code := { body := [], last := End.stop }
theorem rqAt3 : code54657[3]? = some rqBb3 := rfl
def rqBb4 : Code := { body := [((⟨7, []⟩),              Rhs.use                (Arg.at                  (⟨3, [Step.variant "Continue", Step.field 0]⟩))),             ((⟨88, []⟩), Rhs.use (Arg.bool true)),             ((⟨2, []⟩),              Rhs.use (Arg.at (⟨7, []⟩))),             ((⟨12, []⟩),              Rhs.ref (⟨1, [Step.deref]⟩))],    last := End.call              (⟨11, []⟩)              "Parser::<'_>::peek"              [Arg.at (⟨12, []⟩)]              6 }
theorem rqAt4 : code54657[4]? = some rqBb4 := rfl
def rqBb5 : Code := { body := [((⟨6, []⟩),              Rhs.use                (Arg.at                  (⟨3, [Step.variant "Break", Step.field 0]⟩)))],    last := End.call              (⟨0, []⟩)              "<Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual"              [Arg.at (⟨6, []⟩)]              58 }
theorem rqAt5 : code54657[5]? = some rqBb5 := rfl
def rqBb6 : Code := { body := [((⟨13, []⟩), Rhs.disc (⟨11, []⟩))],    last := End.switch              (Arg.at (⟨13, []⟩))              [(1, 7), (0, 8)]              (some 3) }
theorem rqAt6 : code54657[6]? = some rqBb6 := rfl
def rqBb7 : Code := { body := [((⟨9, []⟩),              Rhs.use                (Arg.at                  (⟨11, [Step.variant "Some",                             Step.field 0,                             Step.field 0]⟩))),             ((⟨10, []⟩),              Rhs.use                (Arg.at                  (⟨11, [Step.variant "Some",                             Step.field 0,                             Step.field 1]⟩))),             ((⟨200, []⟩),              Rhs.cast                (Cast.integer 32 false)                (Arg.at (⟨10, []⟩)))],    last := End.switch              (Arg.at (⟨200, []⟩))              [(42, 13), (43, 12), (63, 11), (123, 10)]              (some 9) }
theorem rqAt7 : code54657[7]? = some rqBb7 := rfl
def rqBb8 : Code := { body := [((⟨88, []⟩), Rhs.use (Arg.bool false)),             ((⟨8, []⟩),              Rhs.use (Arg.at (⟨2, []⟩))),             ((⟨0, []⟩),              Rhs.make "Ok" [Arg.at (⟨8, []⟩)])],    last := End.goto 61 }
theorem rqAt8 : code54657[8]? = some rqBb8 := rfl
def rqBb9 : Code := { body := [((⟨88, []⟩), Rhs.use (Arg.bool false)),             ((⟨35, []⟩),              Rhs.use (Arg.at (⟨2, []⟩))),             ((⟨0, []⟩),              Rhs.make "Ok" [Arg.at (⟨35, []⟩)])],    last := End.goto 61 }
theorem rqAt9 : code54657[9]? = some rqBb9 := rfl
def rqBb10 : Code := { body := [],    last := End.call              (⟨31, []⟩)              "Parser::<'_>::parse_braced_quantifier"              [Arg.at (⟨1, []⟩)]              20 }
theorem rqAt10 : code54657[10]? = some rqBb10 := rfl
def rqBb11 : Code := { body := [],    last := End.call              (⟨26, []⟩)              "Parser::<'_>::bump"              [Arg.at (⟨1, []⟩)]              18 }
theorem rqAt11 : code54657[11]? = some rqBb11 := rfl
def rqBb12 : Code := { body := [],    last := End.call              (⟨22, []⟩)              "Parser::<'_>::bump"              [Arg.at (⟨1, []⟩)]              16 }
theorem rqAt12 : code54657[12]? = some rqBb12 := rfl
def rqBb13 : Code := { body := [],    last := End.call              (⟨18, []⟩)              "Parser::<'_>::bump"              [Arg.at (⟨1, []⟩)]              14 }
theorem rqAt13 : code54657[13]? = some rqBb13 := rfl
def rqBb14 : Code := { body := [((⟨19, []⟩), Rhs.make "None" []),             ((⟨21, []⟩),              Rhs.wordOp                "AddWithOverflow"                64                (Arg.at (⟨9, []⟩))                (Arg.nat 1))],    last := End.check              false              (Arg.at (⟨21, [Step.field 1]⟩))              15 }
theorem rqAt14 : code54657[14]? = some rqBb14 := rfl
def rqBb15 : Code := { body := [((⟨20, []⟩),              Rhs.use                (Arg.at (⟨21, [Step.field 0]⟩))),             ((⟨17, []⟩),              Rhs.make                ""                [Arg.nat 0,                 Arg.at (⟨19, []⟩),                 Arg.at (⟨20, []⟩)])],    last := End.goto 24 }
theorem rqAt15 : code54657[15]? = some rqBb15 := rfl
def rqBb16 : Code := { body := [((⟨23, []⟩), Rhs.make "None" []),             ((⟨25, []⟩),              Rhs.wordOp                "AddWithOverflow"                64                (Arg.at (⟨9, []⟩))                (Arg.nat 1))],    last := End.check              false              (Arg.at (⟨25, [Step.field 1]⟩))              17 }
theorem rqAt16 : code54657[16]? = some rqBb16 := rfl
def rqBb17 : Code := { body := [((⟨24, []⟩),              Rhs.use                (Arg.at (⟨25, [Step.field 0]⟩))),             ((⟨17, []⟩),              Rhs.make                ""                [Arg.nat 1,                 Arg.at (⟨23, []⟩),                 Arg.at (⟨24, []⟩)])],    last := End.goto 24 }
theorem rqAt17 : code54657[17]? = some rqBb17 := rfl
def rqBb18 : Code := { body := [((⟨27, []⟩), Rhs.make "Some" [Arg.nat 1]),             ((⟨29, []⟩),              Rhs.wordOp                "AddWithOverflow"                64                (Arg.at (⟨9, []⟩))                (Arg.nat 1))],    last := End.check              false              (Arg.at (⟨29, [Step.field 1]⟩))              19 }
theorem rqAt18 : code54657[18]? = some rqBb18 := rfl
def rqBb19 : Code := { body := [((⟨28, []⟩),              Rhs.use                (Arg.at (⟨29, [Step.field 0]⟩))),             ((⟨17, []⟩),              Rhs.make                ""                [Arg.nat 0,                 Arg.at (⟨27, []⟩),                 Arg.at (⟨28, []⟩)])],    last := End.goto 24 }
theorem rqAt19 : code54657[19]? = some rqBb19 := rfl
def rqBb20 : Code := { body := [],    last := End.call              (⟨30, []⟩)              "<Result<(usize, std::option::Option<usize>, usize), FrontendError> as Try>::branch"              [Arg.at (⟨31, []⟩)]              21 }
theorem rqAt20 : code54657[20]? = some rqBb20 := rfl
def rqBb21 : Code := { body := [((⟨32, []⟩), Rhs.disc (⟨30, []⟩))],    last := End.switch              (Arg.at (⟨32, []⟩))              [(0, 22), (1, 23)]              (some 3) }
theorem rqAt21 : code54657[21]? = some rqBb21 := rfl
def rqBb22 : Code := { body := [((⟨34, []⟩),              Rhs.use                (Arg.at                  (⟨30, [Step.variant "Continue", Step.field 0]⟩))),             ((⟨17, []⟩),              Rhs.use (Arg.at (⟨34, []⟩)))],    last := End.goto 24 }
theorem rqAt22 : code54657[22]? = some rqBb22 := rfl
def rqBb23 : Code := { body := [((⟨33, []⟩),              Rhs.use                (Arg.at                  (⟨30, [Step.variant "Break", Step.field 0]⟩)))],    last := End.call              (⟨0, []⟩)              "<Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual"              [Arg.at (⟨33, []⟩)]              61 }
theorem rqAt23 : code54657[23]? = some rqBb23 := rfl
def rqBb24 : Code := { body := [((⟨14, []⟩),              Rhs.use                (Arg.at (⟨17, [Step.field 0]⟩))),             ((⟨15, []⟩),              Rhs.use                (Arg.at (⟨17, [Step.field 1]⟩))),             ((⟨16, []⟩),              Rhs.use                (Arg.at (⟨17, [Step.field 2]⟩))),             ((⟨37, []⟩),              Rhs.ref (⟨1, [Step.deref]⟩))],    last := End.call              (⟨36, []⟩)              "Parser::<'_>::peek"              [Arg.at (⟨37, []⟩)]              25 }
theorem rqAt24 : code54657[24]? = some rqBb24 := rfl
def rqBb25 : Code := { body := [((⟨38, []⟩), Rhs.disc (⟨36, []⟩))],    last := End.switch              (Arg.at (⟨38, []⟩))              [(1, 26), (0, 36)]              (some 3) }
theorem rqAt25 : code54657[25]? = some rqBb25 := rfl
def rqBb26 : Code := { body := [((⟨200, []⟩),              Rhs.cast                (Cast.integer 32 false)                (Arg.at                  (⟨36, [Step.variant "Some",                             Step.field 0,                             Step.field 1]⟩)))],    last := End.switch              (Arg.at (⟨200, []⟩))              [(63, 27), (43, 27)]              (some 36) }
theorem rqAt26 : code54657[26]? = some rqBb26 := rfl
def rqBb27 : Code := { body := [((⟨39, []⟩),              Rhs.use                (Arg.at                  (⟨36, [Step.variant "Some",                             Step.field 0,                             Step.field 0]⟩))),             ((⟨40, []⟩),              Rhs.use                (Arg.at                  (⟨36, [Step.variant "Some",                             Step.field 0,                             Step.field 1]⟩))),             ((⟨47, []⟩), Rhs.ref (⟨40, []⟩)),             ((⟨46, []⟩),              Rhs.make "," [Arg.at (⟨47, []⟩)]),             ((⟨86, []⟩),              Rhs.use                (Arg.at (⟨46, [Step.field 0]⟩)))],    last := End.call              (⟨49, []⟩)              "core::fmt::rt::Argument::<'_>::new_debug::<char>"              [Arg.at (⟨86, []⟩)]              28 }
theorem rqAt27 : code54657[27]? = some rqBb27 := rfl
def rqBb28 : Code := { body := [((⟨48, []⟩),              Rhs.make "[]" [Arg.at (⟨49, []⟩)]),             ((⟨50, []⟩),              Rhs.use                (Arg.str                  "b\"%lazy or possessive quantifier suffix \\xc0\\x11 is not supported\\x00")),             ((⟨51, []⟩), Rhs.ref (⟨48, []⟩))],    last := End.call              (⟨45, []⟩)              "Arguments::<'_>::new::<58, 1>"              [Arg.at (⟨50, []⟩),               Arg.at (⟨51, []⟩)]              29 }
theorem rqAt28 : code54657[28]? = some rqBb28 := rfl
def rqBb29 : Code := { body := [],    last := End.call              (⟨44, []⟩)              "format"              [Arg.at (⟨45, []⟩)]              30 }
theorem rqAt29 : code54657[29]? = some rqBb29 := rfl
def rqBb30 : Code := { body := [],    last := End.call              (⟨43, []⟩)              "must_use::<std::string::String>"              [Arg.at (⟨44, []⟩)]              31 }
theorem rqAt30 : code54657[30]? = some rqBb30 := rfl
def rqBb31 : Code := { body := [((⟨54, []⟩),              Rhs.wordOp                "AddWithOverflow"                64                (Arg.at (⟨39, []⟩))                (Arg.nat 1))],    last := End.check              false              (Arg.at (⟨54, [Step.field 1]⟩))              32 }
theorem rqAt31 : code54657[31]? = some rqBb31 := rfl
def rqBb32 : Code := { body := [((⟨53, []⟩),              Rhs.use                (Arg.at (⟨54, [Step.field 0]⟩)))],    last := End.call              (⟨52, []⟩)              "Span::new"              [Arg.at (⟨39, []⟩),               Arg.at (⟨53, []⟩)]              33 }
theorem rqAt32 : code54657[32]? = some rqBb32 := rfl
def rqBb33 : Code := { body := [],    last := End.call              (⟨42, []⟩)              "FrontendError::unsupported::<std::string::String>"              [Arg.at (⟨43, []⟩),               Arg.at (⟨52, []⟩)]              34 }
theorem rqAt33 : code54657[33]? = some rqBb33 := rfl
def rqBb34 : Code := { body := [],    last := End.call              (⟨41, []⟩)              "FrontendError::with_hint::<&str>"              [Arg.at (⟨42, []⟩),               Arg.str "remove the suffix; language relations ignore backtracking preference"]              35 }
theorem rqAt34 : code54657[34]? = some rqBb34 := rfl
def rqBb35 : Code := { body := [((⟨0, []⟩),              Rhs.make "Err" [Arg.at (⟨41, []⟩)])],    last := End.goto 61 }
theorem rqAt35 : code54657[35]? = some rqBb35 := rfl
def rqBb36 : Code := { body := [((⟨57, []⟩),              Rhs.ref (⟨1, [Step.deref]⟩))],    last := End.call              (⟨56, []⟩)              "Parser::<'_>::peek"              [Arg.at (⟨57, []⟩)]              37 }
theorem rqAt36 : code54657[36]? = some rqBb36 := rfl
def rqBb37 : Code := { body := [((⟨58, []⟩), Rhs.disc (⟨56, []⟩))],    last := End.switch              (Arg.at (⟨58, []⟩))              [(1, 39), (0, 38)]              (some 3) }
theorem rqAt37 : code54657[37]? = some rqBb37 := rfl
def rqBb38 : Code := { body := [((⟨55, []⟩), Rhs.use (Arg.bool false))],    last := End.goto 41 }
theorem rqAt38 : code54657[38]? = some rqBb38 := rfl
def rqBb39 : Code := { body := [((⟨200, []⟩),              Rhs.cast                (Cast.integer 32 false)                (Arg.at                  (⟨56, [Step.variant "Some",                             Step.field 0,                             Step.field 1]⟩)))],    last := End.switch              (Arg.at (⟨200, []⟩))              [(42, 40), (43, 40), (63, 40), (123, 40)]              (some 38) }
theorem rqAt39 : code54657[39]? = some rqBb39 := rfl
def rqBb40 : Code := { body := [((⟨55, []⟩), Rhs.use (Arg.bool true))],    last := End.goto 41 }
theorem rqAt40 : code54657[40]? = some rqBb40 := rfl
def rqBb41 : Code := { body := [],    last := End.switch (Arg.at (⟨55, []⟩)) [(0, 53)] (some 42) }
theorem rqAt41 : code54657[41]? = some rqBb41 := rfl
def rqBb42 : Code := { body := [((⟨63, []⟩),              Rhs.ref (⟨1, [Step.deref]⟩))],    last := End.call              (⟨62, []⟩)              "Parser::<'_>::peek"              [Arg.at (⟨63, []⟩)]              43 }
theorem rqAt42 : code54657[42]? = some rqBb42 := rfl
def rqBb43 : Code := { body := [((⟨64, []⟩), Rhs.use (Arg.str "checked above"))],    last := End.call              (⟨61, []⟩)              "std::option::Option::<(usize, char)>::expect"              [Arg.at (⟨62, []⟩),               Arg.at (⟨64, []⟩)]              44 }
theorem rqAt43 : code54657[43]? = some rqBb43 := rfl
def rqBb44 : Code := { body := [((⟨59, []⟩),              Rhs.use                (Arg.at (⟨61, [Step.field 0]⟩))),             ((⟨60, []⟩),              Rhs.use                (Arg.at (⟨61, [Step.field 1]⟩))),             ((⟨70, []⟩), Rhs.ref (⟨60, []⟩)),             ((⟨69, []⟩),              Rhs.make "," [Arg.at (⟨70, []⟩)]),             ((⟨87, []⟩),              Rhs.use                (Arg.at (⟨69, [Step.field 0]⟩)))],    last := End.call              (⟨72, []⟩)              "core::fmt::rt::Argument::<'_>::new_debug::<char>"              [Arg.at (⟨87, []⟩)]              45 }
theorem rqAt44 : code54657[44]? = some rqBb44 := rfl
def rqBb45 : Code := { body := [((⟨71, []⟩),              Rhs.make "[]" [Arg.at (⟨72, []⟩)]),             ((⟨73, []⟩),              Rhs.use                (Arg.str "b\",multiple quantifiers are not allowed; found \\xc0\\x00")),             ((⟨74, []⟩), Rhs.ref (⟨71, []⟩))],    last := End.call              (⟨68, []⟩)              "Arguments::<'_>::new::<47, 1>"              [Arg.at (⟨73, []⟩),               Arg.at (⟨74, []⟩)]              46 }
theorem rqAt45 : code54657[45]? = some rqBb45 := rfl
def rqBb46 : Code := { body := [],    last := End.call              (⟨67, []⟩)              "format"              [Arg.at (⟨68, []⟩)]              47 }
theorem rqAt46 : code54657[46]? = some rqBb46 := rfl
def rqBb47 : Code := { body := [],    last := End.call              (⟨66, []⟩)              "must_use::<std::string::String>"              [Arg.at (⟨67, []⟩)]              48 }
theorem rqAt47 : code54657[47]? = some rqBb47 := rfl
def rqBb48 : Code := { body := [],    last := End.call              (⟨77, []⟩)              "char::methods::<impl char>::len_utf8"              [Arg.at (⟨60, []⟩)]              49 }
theorem rqAt48 : code54657[48]? = some rqBb48 := rfl
def rqBb49 : Code := { body := [((⟨78, []⟩),              Rhs.wordOp                "AddWithOverflow"                64                (Arg.at (⟨59, []⟩))                (Arg.at (⟨77, []⟩)))],    last := End.check              false              (Arg.at (⟨78, [Step.field 1]⟩))              50 }
theorem rqAt49 : code54657[49]? = some rqBb49 := rfl
def rqBb50 : Code := { body := [((⟨76, []⟩),              Rhs.use                (Arg.at (⟨78, [Step.field 0]⟩)))],    last := End.call              (⟨75, []⟩)              "Span::new"              [Arg.at (⟨59, []⟩),               Arg.at (⟨76, []⟩)]              51 }
theorem rqAt50 : code54657[50]? = some rqBb50 := rfl
def rqBb51 : Code := { body := [],    last := End.call              (⟨65, []⟩)              "FrontendError::syntax::<std::string::String>"              [Arg.at (⟨66, []⟩),               Arg.at (⟨75, []⟩)]              52 }
theorem rqAt51 : code54657[51]? = some rqBb51 := rfl
def rqBb52 : Code := { body := [((⟨0, []⟩),              Rhs.make "Err" [Arg.at (⟨65, []⟩)])],    last := End.goto 61 }
theorem rqAt52 : code54657[52]? = some rqBb52 := rfl
def rqBb53 : Code := { body := [((⟨80, []⟩),              Rhs.use                (Arg.at (⟨2, [Step.field 1]⟩)))],    last := End.call              (⟨81, []⟩)              "Span::new"              [Arg.at (⟨9, []⟩), Arg.at (⟨16, []⟩)]              54 }
theorem rqAt53 : code54657[53]? = some rqBb53 := rfl
def rqBb54 : Code := { body := [],    last := End.call              (⟨79, []⟩)              "Span::join"              [Arg.at (⟨80, []⟩),               Arg.at (⟨81, []⟩)]              55 }
theorem rqAt54 : code54657[54]? = some rqBb54 := rfl
def rqBb55 : Code := { body := [((⟨88, []⟩), Rhs.use (Arg.bool false)),             ((⟨85, []⟩),              Rhs.use (Arg.at (⟨2, []⟩)))],    last := End.call              (⟨84, []⟩)              "Box::<Expr>::new"              [Arg.at (⟨85, []⟩)]              56 }
theorem rqAt55 : code54657[55]? = some rqBb55 := rfl
def rqBb56 : Code := { body := [((⟨83, []⟩),              Rhs.make                "Repeat"                [Arg.at (⟨84, []⟩),                 Arg.at (⟨14, []⟩),                 Arg.at (⟨15, []⟩)])],    last := End.call              (⟨82, []⟩)              "Expr::new"              [Arg.at (⟨83, []⟩),               Arg.at (⟨79, []⟩)]              57 }
theorem rqAt56 : code54657[56]? = some rqBb56 := rfl
def rqBb57 : Code := { body := [((⟨0, []⟩),              Rhs.make "Ok" [Arg.at (⟨82, []⟩)]),             ((⟨88, []⟩), Rhs.use (Arg.bool false))],    last := End.goto 59 }
theorem rqAt57 : code54657[57]? = some rqBb57 := rfl
def rqBb58 : Code := { body := [((⟨88, []⟩), Rhs.use (Arg.bool false))],    last := End.goto 59 }
theorem rqAt58 : code54657[58]? = some rqBb58 := rfl
def rqBb59 : Code := { body := [], last := End.ret }
theorem rqAt59 : code54657[59]? = some rqBb59 := rfl
def rqBb60 : Code := { body := [], last := End.drop (⟨2, []⟩) 58 }
theorem rqAt60 : code54657[60]? = some rqBb60 := rfl
def rqBb61 : Code := { body := [],    last := End.switch (Arg.at (⟨88, []⟩)) [(0, 58)] (some 60) }
theorem rqAt61 : code54657[61]? = some rqBb61 := rfl
macro "rqStep" at_:ident "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  refine Returns.back $at_ (by decide) (by
    first | rfl | (simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,
      dropArgs,finishDrop,truth,binaryValue,compareUnsigned,compareInt,binary,unaryValue,wordBinary,
      repeatWorld,braceTransfer,repeatTry,world,identify,transfer,readRef,putRef,frame,parserOwner,option,unit,tags,constants,
      Cursor.result,Cursor.entry,ParserGroupCode.charCast,expr,span,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl)) ?_)
end RegexRel.OneReader.ParserGroup
