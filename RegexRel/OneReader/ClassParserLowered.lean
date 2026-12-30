import RegexRel.OneReader.ClassParserCode

/-! Stable per-block code definitions, obtained by the shared reader.
Admission compares every lowered block against this list. -/
namespace RegexRel.OneReader.ClassParser
open ClassParserCode
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
def classBB0 : Code := { body := [((⟨6, []⟩),              Rhs.ref (⟨1, [Step.deref]⟩))],    last := End.call              (⟨5, []⟩)              "Parser::<'_>::peek"              [Arg.at (⟨6, []⟩)]              1 }

def classBB1 : Code := { body := [((⟨7, []⟩), Rhs.disc (⟨5, []⟩))],    last := End.switch              (Arg.at (⟨7, []⟩))              [(1, 3), (0, 2)]              (some 30) }

def classBB2 : Code := { body := [((⟨4, []⟩), Rhs.use (Arg.bool false))],    last := End.goto 5 }

def classBB3 : Code := { body := [((⟨200, []⟩),              Rhs.cast                (Cast.integer 32 false)                (Arg.at                  (⟨5, [Step.variant "Some",                             Step.field 0,                             Step.field 1]⟩)))],    last := End.switch (Arg.at (⟨200, []⟩)) [(94, 4)] (some 2) }

def classBB4 : Code := { body := [((⟨4, []⟩), Rhs.use (Arg.bool true))],    last := End.goto 5 }

def classBB5 : Code := { body := [],    last := End.switch (Arg.at (⟨4, []⟩)) [(0, 8)] (some 6) }

def classBB6 : Code := { body := [],    last := End.call              (⟨8, []⟩)              "Parser::<'_>::bump"              [Arg.at (⟨1, []⟩)]              7 }

def classBB7 : Code := { body := [((⟨3, []⟩), Rhs.use (Arg.bool true))],    last := End.goto 9 }

def classBB8 : Code := { body := [((⟨3, []⟩), Rhs.use (Arg.bool false))],    last := End.goto 9 }

def classBB9 : Code := { body := [], last := End.call (⟨9, []⟩) "CharSet::empty" [] 10 }

def classBB10 : Code := { body := [((⟨10, []⟩), Rhs.use (Arg.bool false))],    last := End.goto 11 }

def classBB11 : Code := { body := [((⟨17, []⟩),              Rhs.ref (⟨1, [Step.deref]⟩))],    last := End.call              (⟨16, []⟩)              "Parser::<'_>::peek"              [Arg.at (⟨17, []⟩)]              15 }

def classBB12 : Code := { body := [],    last := End.call              (⟨12, []⟩)              "Span::new"              [Arg.at (⟨2, []⟩), Arg.at (⟨13, []⟩)]              13 }

def classBB13 : Code := { body := [],    last := End.call              (⟨11, []⟩)              "FrontendError::syntax::<&str>"              [Arg.str "unterminated character class",               Arg.at (⟨12, []⟩)]              14 }

def classBB14 : Code := { body := [((⟨0, []⟩),              Rhs.make "Err" [Arg.at (⟨11, []⟩)])],    last := End.goto 75 }

def classBB15 : Code := { body := [((⟨18, []⟩), Rhs.disc (⟨16, []⟩))],    last := End.switch              (Arg.at (⟨18, []⟩))              [(1, 16), (0, 17)]              (some 30) }

def classBB16 : Code := { body := [((⟨14, []⟩),              Rhs.use                (Arg.at                  (⟨16, [Step.variant "Some",                             Step.field 0,                             Step.field 0]⟩))),             ((⟨15, []⟩),              Rhs.use                (Arg.at                  (⟨16, [Step.variant "Some",                             Step.field 0,                             Step.field 1]⟩))),             ((⟨19, []⟩),              Rhs.op                "Eq"                [Arg.at (⟨15, []⟩), Arg.char ']'])],    last := End.switch (Arg.at (⟨19, []⟩)) [(0, 27)] (some 18) }

def classBB17 : Code := { body := [((⟨95, []⟩),              Rhs.use                (Arg.at                  (⟨1, [Step.deref, Step.field 0]⟩)))],    last := End.call              (⟨13, []⟩)              "core::str::<impl str>::len"              [Arg.at (⟨95, []⟩)]              12 }

def classBB18 : Code := { body := [((⟨20, []⟩),              Rhs.use (Arg.at (⟨10, []⟩)))],    last := End.switch (Arg.at (⟨20, []⟩)) [(0, 27)] (some 19) }

def classBB19 : Code := { body := [],    last := End.call              (⟨21, []⟩)              "Parser::<'_>::bump"              [Arg.at (⟨1, []⟩)]              20 }

def classBB20 : Code := { body := [((⟨23, []⟩),              Rhs.use (Arg.at (⟨3, []⟩)))],    last := End.switch (Arg.at (⟨23, []⟩)) [(0, 22)] (some 21) }

def classBB21 : Code := { body := [((⟨24, []⟩), Rhs.ref (⟨9, []⟩)),             ((⟨96, []⟩),              Rhs.use                (Arg.at                  (⟨1, [Step.deref, Step.field 3]⟩))),             ((⟨25, []⟩),              Rhs.use                (Arg.at                  (⟨96, [Step.deref, Step.field 0]⟩)))],    last := End.call              (⟨22, []⟩)              "CharSet::complement"              [Arg.at (⟨24, []⟩),               Arg.at (⟨25, []⟩)]              23 }

def classBB22 : Code := { body := [((⟨26, []⟩), Rhs.ref (⟨9, []⟩)),             ((⟨97, []⟩),              Rhs.use                (Arg.at                  (⟨1, [Step.deref, Step.field 3]⟩))),             ((⟨27, []⟩),              Rhs.use                (Arg.at                  (⟨97, [Step.deref, Step.field 0]⟩)))],    last := End.call              (⟨22, []⟩)              "CharSet::clipped"              [Arg.at (⟨26, []⟩),               Arg.at (⟨27, []⟩)]              23 }

def classBB23 : Code := { body := [((⟨30, []⟩),              Rhs.use (Arg.at (⟨22, []⟩))),             ((⟨29, []⟩),              Rhs.make "CharSet" [Arg.at (⟨30, []⟩)]),             ((⟨33, []⟩),              Rhs.wordOp                "AddWithOverflow"                64                (Arg.at (⟨14, []⟩))                (Arg.nat 1))],    last := End.check              false              (Arg.at (⟨33, [Step.field 1]⟩))              24 }

def classBB24 : Code := { body := [((⟨32, []⟩),              Rhs.use                (Arg.at (⟨33, [Step.field 0]⟩)))],    last := End.call              (⟨31, []⟩)              "Span::new"              [Arg.at (⟨2, []⟩), Arg.at (⟨32, []⟩)]              25 }

def classBB25 : Code := { body := [],    last := End.call              (⟨28, []⟩)              "Expr::new"              [Arg.at (⟨29, []⟩),               Arg.at (⟨31, []⟩)]              26 }

def classBB26 : Code := { body := [((⟨0, []⟩),              Rhs.make "Ok" [Arg.at (⟨28, []⟩)])],    last := End.goto 75 }

def classBB27 : Code := { body := [((⟨37, []⟩),              Rhs.use (Arg.at (⟨10, []⟩)))],    last := End.call              (⟨36, []⟩)              "Parser::<'_>::parse_class_atom"              [Arg.at (⟨1, []⟩),               Arg.at (⟨2, []⟩),               Arg.at (⟨37, []⟩)]              28 }

def classBB28 : Code := { body := [],    last := End.call              (⟨35, []⟩)              "<Result<ClassAtom, FrontendError> as Try>::branch"              [Arg.at (⟨36, []⟩)]              29 }

def classBB29 : Code := { body := [((⟨38, []⟩), Rhs.disc (⟨35, []⟩))],    last := End.switch              (Arg.at (⟨38, []⟩))              [(0, 31), (1, 32)]              (some 30) }

def classBB30 : Code := { body := [], last := End.stop }

def classBB31 : Code := { body := [((⟨40, []⟩),              Rhs.use                (Arg.at                  (⟨35, [Step.variant "Continue", Step.field 0]⟩))),             ((⟨34, []⟩),              Rhs.use (Arg.at (⟨40, []⟩))),             ((⟨10, []⟩), Rhs.use (Arg.bool true)),             ((⟨43, []⟩),              Rhs.ref (⟨1, [Step.deref]⟩))],    last := End.call              (⟨42, []⟩)              "Parser::<'_>::peek"              [Arg.at (⟨43, []⟩)]              33 }

def classBB32 : Code := { body := [((⟨39, []⟩),              Rhs.use                (Arg.at                  (⟨35, [Step.variant "Break", Step.field 0]⟩)))],    last := End.call              (⟨0, []⟩)              "<Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual"              [Arg.at (⟨39, []⟩)]              75 }

def classBB33 : Code := { body := [((⟨44, []⟩), Rhs.disc (⟨42, []⟩))],    last := End.switch              (Arg.at (⟨44, []⟩))              [(1, 35), (0, 34)]              (some 30) }

def classBB34 : Code := { body := [((⟨41, []⟩), Rhs.use (Arg.bool false))],    last := End.goto 37 }

def classBB35 : Code := { body := [((⟨200, []⟩),              Rhs.cast                (Cast.integer 32 false)                (Arg.at                  (⟨42, [Step.variant "Some",                             Step.field 0,                             Step.field 1]⟩)))],    last := End.switch (Arg.at (⟨200, []⟩)) [(45, 36)] (some 34) }

def classBB36 : Code := { body := [((⟨41, []⟩), Rhs.use (Arg.bool true))],    last := End.goto 37 }

def classBB37 : Code := { body := [],    last := End.switch (Arg.at (⟨41, []⟩)) [(0, 69)] (some 38) }

def classBB38 : Code := { body := [((⟨47, []⟩),              Rhs.ref (⟨1, [Step.deref]⟩))],    last := End.call              (⟨46, []⟩)              "Parser::<'_>::peek_n"              [Arg.at (⟨47, []⟩), Arg.nat 1]              39 }

def classBB39 : Code := { body := [((⟨48, []⟩), Rhs.disc (⟨46, []⟩))],    last := End.switch              (Arg.at (⟨48, []⟩))              [(0, 42), (1, 41)]              (some 30) }

def classBB40 : Code := { body := [((⟨45, []⟩), Rhs.use (Arg.bool false))],    last := End.goto 43 }

def classBB41 : Code := { body := [((⟨200, []⟩),              Rhs.cast                (Cast.integer 32 false)                (Arg.at                  (⟨46, [Step.variant "Some",                             Step.field 0,                             Step.field 1]⟩)))],    last := End.switch (Arg.at (⟨200, []⟩)) [(93, 42)] (some 40) }

def classBB42 : Code := { body := [((⟨45, []⟩), Rhs.use (Arg.bool true))],    last := End.goto 43 }

def classBB43 : Code := { body := [],    last := End.switch (Arg.at (⟨45, []⟩)) [(0, 44)] (some 69) }

def classBB44 : Code := { body := [],    last := End.call              (⟨51, []⟩)              "Parser::<'_>::bump"              [Arg.at (⟨1, []⟩)]              45 }

def classBB45 : Code := { body := [((⟨52, []⟩), Rhs.use (Arg.str "hyphen"))],    last := End.call              (⟨50, []⟩)              "std::option::Option::<(usize, char)>::expect"              [Arg.at (⟨51, []⟩),               Arg.at (⟨52, []⟩)]              46 }

def classBB46 : Code := { body := [((⟨49, []⟩),              Rhs.use                (Arg.at (⟨50, [Step.field 0]⟩)))],    last := End.call              (⟨55, []⟩)              "Parser::<'_>::parse_class_atom"              [Arg.at (⟨1, []⟩),               Arg.at (⟨2, []⟩),               Arg.bool true]              47 }

def classBB47 : Code := { body := [],    last := End.call              (⟨54, []⟩)              "<Result<ClassAtom, FrontendError> as Try>::branch"              [Arg.at (⟨55, []⟩)]              48 }

def classBB48 : Code := { body := [((⟨56, []⟩), Rhs.disc (⟨54, []⟩))],    last := End.switch              (Arg.at (⟨56, []⟩))              [(0, 49), (1, 50)]              (some 30) }

def classBB49 : Code := { body := [((⟨58, []⟩),              Rhs.use                (Arg.at                  (⟨54, [Step.variant "Continue", Step.field 0]⟩))),             ((⟨53, []⟩),              Rhs.use (Arg.at (⟨58, []⟩))),             ((⟨63, []⟩),              Rhs.use                (Arg.at (⟨34, [Step.field 1]⟩))),             ((⟨64, []⟩),              Rhs.use                (Arg.at (⟨53, [Step.field 1]⟩))),             ((⟨62, []⟩),              Rhs.make                ""                [Arg.at (⟨63, []⟩),                 Arg.at (⟨64, []⟩)]),             ((⟨66, []⟩),              Rhs.disc (⟨62, [Step.field 0]⟩))],    last := End.switch              (Arg.at (⟨66, []⟩))              [(1, 52), (0, 51)]              (some 30) }

def classBB50 : Code := { body := [((⟨57, []⟩),              Rhs.use                (Arg.at                  (⟨54, [Step.variant "Break", Step.field 0]⟩)))],    last := End.call              (⟨0, []⟩)              "<Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual"              [Arg.at (⟨57, []⟩)]              74 }

def classBB51 : Code := { body := [((⟨71, []⟩),              Rhs.use                (Arg.at                  (⟨53, [Step.field 2, Step.field 1]⟩)))],    last := End.call              (⟨70, []⟩)              "Span::new"              [Arg.at (⟨49, []⟩),               Arg.at (⟨71, []⟩)]              54 }

def classBB52 : Code := { body := [((⟨65, []⟩),              Rhs.disc (⟨62, [Step.field 1]⟩))],    last := End.switch              (Arg.at (⟨65, []⟩))              [(1, 53), (0, 51)]              (some 30) }

def classBB53 : Code := { body := [((⟨67, []⟩),              Rhs.use                (Arg.at                  (⟨62, [Step.field 0,                             Step.variant "Some",                             Step.field 0]⟩))),             ((⟨68, []⟩),              Rhs.use                (Arg.at                  (⟨62, [Step.field 1,                             Step.variant "Some",                             Step.field 0]⟩))),             ((⟨61, []⟩),              Rhs.make                ""                [Arg.at (⟨67, []⟩),                 Arg.at (⟨68, []⟩)]),             ((⟨59, []⟩),              Rhs.use                (Arg.at (⟨61, [Step.field 0]⟩))),             ((⟨60, []⟩),              Rhs.use                (Arg.at (⟨61, [Step.field 1]⟩))),             ((⟨72, []⟩),              Rhs.op                "Gt"                [Arg.at (⟨59, []⟩),                 Arg.at (⟨60, []⟩)])],    last := End.switch (Arg.at (⟨72, []⟩)) [(0, 57)] (some 56) }

def classBB54 : Code := { body := [],    last := End.call              (⟨69, []⟩)              "FrontendError::unsupported::<&str>"              [Arg.str "character-class ranges require literal endpoints",               Arg.at (⟨70, []⟩)]              55 }

def classBB55 : Code := { body := [((⟨0, []⟩),              Rhs.make "Err" [Arg.at (⟨69, []⟩)])],    last := End.goto 73 }

def classBB56 : Code := { body := [((⟨78, []⟩), Rhs.ref (⟨59, []⟩)),             ((⟨79, []⟩), Rhs.ref (⟨60, []⟩)),             ((⟨77, []⟩),              Rhs.make                ""                [Arg.at (⟨78, []⟩),                 Arg.at (⟨79, []⟩)]),             ((⟨98, []⟩),              Rhs.use                (Arg.at (⟨77, [Step.field 0]⟩)))],    last := End.call              (⟨81, []⟩)              "core::fmt::rt::Argument::<'_>::new_debug::<char>"              [Arg.at (⟨98, []⟩)]              58 }

def classBB57 : Code := { body := [((⟨89, []⟩), Rhs.ref (⟨9, []⟩))],    last := End.call              (⟨91, []⟩)              "CharSet::from_interval"              [Arg.at (⟨59, []⟩),               Arg.at (⟨60, []⟩)]              65 }

def classBB58 : Code := { body := [((⟨99, []⟩),              Rhs.use                (Arg.at (⟨77, [Step.field 1]⟩)))],    last := End.call              (⟨82, []⟩)              "core::fmt::rt::Argument::<'_>::new_debug::<char>"              [Arg.at (⟨99, []⟩)]              59 }

def classBB59 : Code := { body := [((⟨80, []⟩),              Rhs.make                "[]"                [Arg.at (⟨81, []⟩),                 Arg.at (⟨82, []⟩)]),             ((⟨83, []⟩),              Rhs.use                (Arg.str "b\"\\x19reversed character range \\xc0\\x01-\\xc0\\x00")),             ((⟨84, []⟩), Rhs.ref (⟨80, []⟩))],    last := End.call              (⟨76, []⟩)              "Arguments::<'_>::new::<31, 2>"              [Arg.at (⟨83, []⟩),               Arg.at (⟨84, []⟩)]              60 }

def classBB60 : Code := { body := [],    last := End.call              (⟨75, []⟩)              "format"              [Arg.at (⟨76, []⟩)]              61 }

def classBB61 : Code := { body := [],    last := End.call              (⟨74, []⟩)              "must_use::<std::string::String>"              [Arg.at (⟨75, []⟩)]              62 }

def classBB62 : Code := { body := [((⟨86, []⟩),              Rhs.use                (Arg.at (⟨34, [Step.field 2]⟩))),             ((⟨87, []⟩),              Rhs.use                (Arg.at (⟨53, [Step.field 2]⟩)))],    last := End.call              (⟨85, []⟩)              "Span::join"              [Arg.at (⟨86, []⟩),               Arg.at (⟨87, []⟩)]              63 }

def classBB63 : Code := { body := [],    last := End.call              (⟨73, []⟩)              "FrontendError::syntax::<std::string::String>"              [Arg.at (⟨74, []⟩),               Arg.at (⟨85, []⟩)]              64 }

def classBB64 : Code := { body := [((⟨0, []⟩),              Rhs.make "Err" [Arg.at (⟨73, []⟩)])],    last := End.goto 73 }

def classBB65 : Code := { body := [((⟨90, []⟩), Rhs.ref (⟨91, []⟩))],    last := End.call              (⟨88, []⟩)              "CharSet::union"              [Arg.at (⟨89, []⟩),               Arg.at (⟨90, []⟩)]              66 }

def classBB66 : Code := { body := [], last := End.drop (⟨9, []⟩) 67 }

def classBB67 : Code := { body := [((⟨9, []⟩),              Rhs.use (Arg.at (⟨88, []⟩)))],    last := End.drop (⟨91, []⟩) 68 }

def classBB68 : Code := { body := [], last := End.drop (⟨53, []⟩) 72 }

def classBB69 : Code := { body := [((⟨93, []⟩), Rhs.ref (⟨9, []⟩)),             ((⟨94, []⟩),              Rhs.ref (⟨34, [Step.field 0]⟩))],    last := End.call              (⟨92, []⟩)              "CharSet::union"              [Arg.at (⟨93, []⟩),               Arg.at (⟨94, []⟩)]              70 }

def classBB70 : Code := { body := [], last := End.drop (⟨9, []⟩) 71 }

def classBB71 : Code := { body := [((⟨9, []⟩),              Rhs.use (Arg.at (⟨92, []⟩)))],    last := End.goto 72 }

def classBB72 : Code := { body := [], last := End.drop (⟨34, []⟩) 11 }

def classBB73 : Code := { body := [], last := End.drop (⟨53, []⟩) 74 }

def classBB74 : Code := { body := [], last := End.drop (⟨34, []⟩) 75 }

def classBB75 : Code := { body := [], last := End.drop (⟨9, []⟩) 76 }

def classBB76 : Code := { body := [], last := End.ret }

def classCode : List Code := [ classBB0, classBB1, classBB2, classBB3, classBB4, classBB5, classBB6, classBB7, classBB8, classBB9, classBB10, classBB11, classBB12, classBB13, classBB14, classBB15, classBB16, classBB17, classBB18, classBB19, classBB20, classBB21, classBB22, classBB23, classBB24, classBB25, classBB26, classBB27, classBB28, classBB29, classBB30, classBB31, classBB32, classBB33, classBB34, classBB35, classBB36, classBB37, classBB38, classBB39, classBB40, classBB41, classBB42, classBB43, classBB44, classBB45, classBB46, classBB47, classBB48, classBB49, classBB50, classBB51, classBB52, classBB53, classBB54, classBB55, classBB56, classBB57, classBB58, classBB59, classBB60, classBB61, classBB62, classBB63, classBB64, classBB65, classBB66, classBB67, classBB68, classBB69, classBB70, classBB71, classBB72, classBB73, classBB74, classBB75, classBB76]
theorem classAt0 : classCode[0]? = some classBB0 := rfl
theorem classAt1 : classCode[1]? = some classBB1 := rfl
theorem classAt2 : classCode[2]? = some classBB2 := rfl
theorem classAt3 : classCode[3]? = some classBB3 := rfl
theorem classAt4 : classCode[4]? = some classBB4 := rfl
theorem classAt5 : classCode[5]? = some classBB5 := rfl
theorem classAt6 : classCode[6]? = some classBB6 := rfl
theorem classAt7 : classCode[7]? = some classBB7 := rfl
theorem classAt8 : classCode[8]? = some classBB8 := rfl
theorem classAt9 : classCode[9]? = some classBB9 := rfl
theorem classAt10 : classCode[10]? = some classBB10 := rfl
theorem classAt11 : classCode[11]? = some classBB11 := rfl
theorem classAt12 : classCode[12]? = some classBB12 := rfl
theorem classAt13 : classCode[13]? = some classBB13 := rfl
theorem classAt14 : classCode[14]? = some classBB14 := rfl
theorem classAt15 : classCode[15]? = some classBB15 := rfl
theorem classAt16 : classCode[16]? = some classBB16 := rfl
theorem classAt17 : classCode[17]? = some classBB17 := rfl
theorem classAt18 : classCode[18]? = some classBB18 := rfl
theorem classAt19 : classCode[19]? = some classBB19 := rfl
theorem classAt20 : classCode[20]? = some classBB20 := rfl
theorem classAt21 : classCode[21]? = some classBB21 := rfl
theorem classAt22 : classCode[22]? = some classBB22 := rfl
theorem classAt23 : classCode[23]? = some classBB23 := rfl
theorem classAt24 : classCode[24]? = some classBB24 := rfl
theorem classAt25 : classCode[25]? = some classBB25 := rfl
theorem classAt26 : classCode[26]? = some classBB26 := rfl
theorem classAt27 : classCode[27]? = some classBB27 := rfl
theorem classAt28 : classCode[28]? = some classBB28 := rfl
theorem classAt29 : classCode[29]? = some classBB29 := rfl
theorem classAt30 : classCode[30]? = some classBB30 := rfl
theorem classAt31 : classCode[31]? = some classBB31 := rfl
theorem classAt32 : classCode[32]? = some classBB32 := rfl
theorem classAt33 : classCode[33]? = some classBB33 := rfl
theorem classAt34 : classCode[34]? = some classBB34 := rfl
theorem classAt35 : classCode[35]? = some classBB35 := rfl
theorem classAt36 : classCode[36]? = some classBB36 := rfl
theorem classAt37 : classCode[37]? = some classBB37 := rfl
theorem classAt38 : classCode[38]? = some classBB38 := rfl
theorem classAt39 : classCode[39]? = some classBB39 := rfl
theorem classAt40 : classCode[40]? = some classBB40 := rfl
theorem classAt41 : classCode[41]? = some classBB41 := rfl
theorem classAt42 : classCode[42]? = some classBB42 := rfl
theorem classAt43 : classCode[43]? = some classBB43 := rfl
theorem classAt44 : classCode[44]? = some classBB44 := rfl
theorem classAt45 : classCode[45]? = some classBB45 := rfl
theorem classAt46 : classCode[46]? = some classBB46 := rfl
theorem classAt47 : classCode[47]? = some classBB47 := rfl
theorem classAt48 : classCode[48]? = some classBB48 := rfl
theorem classAt49 : classCode[49]? = some classBB49 := rfl
theorem classAt50 : classCode[50]? = some classBB50 := rfl
theorem classAt51 : classCode[51]? = some classBB51 := rfl
theorem classAt52 : classCode[52]? = some classBB52 := rfl
theorem classAt53 : classCode[53]? = some classBB53 := rfl
theorem classAt54 : classCode[54]? = some classBB54 := rfl
theorem classAt55 : classCode[55]? = some classBB55 := rfl
theorem classAt56 : classCode[56]? = some classBB56 := rfl
theorem classAt57 : classCode[57]? = some classBB57 := rfl
theorem classAt58 : classCode[58]? = some classBB58 := rfl
theorem classAt59 : classCode[59]? = some classBB59 := rfl
theorem classAt60 : classCode[60]? = some classBB60 := rfl
theorem classAt61 : classCode[61]? = some classBB61 := rfl
theorem classAt62 : classCode[62]? = some classBB62 := rfl
theorem classAt63 : classCode[63]? = some classBB63 := rfl
theorem classAt64 : classCode[64]? = some classBB64 := rfl
theorem classAt65 : classCode[65]? = some classBB65 := rfl
theorem classAt66 : classCode[66]? = some classBB66 := rfl
theorem classAt67 : classCode[67]? = some classBB67 := rfl
theorem classAt68 : classCode[68]? = some classBB68 := rfl
theorem classAt69 : classCode[69]? = some classBB69 := rfl
theorem classAt70 : classCode[70]? = some classBB70 := rfl
theorem classAt71 : classCode[71]? = some classBB71 := rfl
theorem classAt72 : classCode[72]? = some classBB72 := rfl
theorem classAt73 : classCode[73]? = some classBB73 := rfl
theorem classAt74 : classCode[74]? = some classBB74 := rfl
theorem classAt75 : classCode[75]? = some classBB75 := rfl
theorem classAt76 : classCode[76]? = some classBB76 := rfl
#guard decide (classBody.lower = some classCode)
def classCheck (img : Array String) : Bool := classBody.check img && decide (classBody.lower = some classCode)

def atomBB0 : Code := { body := [],    last := End.call              (⟨8, []⟩)              "Parser::<'_>::bump"              [Arg.at (⟨1, []⟩)]              1 }

def atomBB1 : Code := { body := [((⟨10, []⟩), Rhs.ref (⟨2, []⟩)),             ((⟨45, []⟩),              Rhs.use                (Arg.at                  (⟨1, [Step.deref, Step.field 0]⟩))),             ((⟨9, []⟩),              Rhs.make                "{closure@src/parser.rs:504:50: 504:52}"                [Arg.at (⟨10, []⟩),                 Arg.at (⟨45, []⟩)])],    last := End.call              (⟨7, []⟩)              "std::option::Option::<(usize, char)>::ok_or_else::<FrontendError, {closure@src/parser.rs:504:50: 504:52}>"              [Arg.at (⟨8, []⟩), Arg.at (⟨9, []⟩)]              2 }

def atomBB2 : Code := { body := [],    last := End.call              (⟨6, []⟩)              "<Result<(usize, char), FrontendError> as Try>::branch"              [Arg.at (⟨7, []⟩)]              3 }

def atomBB3 : Code := { body := [((⟨11, []⟩), Rhs.disc (⟨6, []⟩))],    last := End.switch              (Arg.at (⟨11, []⟩))              [(0, 5), (1, 6)]              (some 4) }

def atomBB4 : Code := { body := [], last := End.stop }

def atomBB5 : Code := { body := [((⟨13, []⟩),              Rhs.use                (Arg.at                  (⟨6, [Step.variant "Continue", Step.field 0]⟩))),             ((⟨4, []⟩),              Rhs.use                (Arg.at (⟨13, [Step.field 0]⟩))),             ((⟨5, []⟩),              Rhs.use                (Arg.at (⟨13, [Step.field 1]⟩)))],    last := End.call              (⟨16, []⟩)              "char::methods::<impl char>::len_utf8"              [Arg.at (⟨5, []⟩)]              7 }

def atomBB6 : Code := { body := [((⟨12, []⟩),              Rhs.use                (Arg.at                  (⟨6, [Step.variant "Break", Step.field 0]⟩)))],    last := End.call              (⟨0, []⟩)              "<Result<ClassAtom, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual"              [Arg.at (⟨12, []⟩)]              32 }

def atomBB7 : Code := { body := [((⟨17, []⟩),              Rhs.wordOp                "AddWithOverflow"                64                (Arg.at (⟨4, []⟩))                (Arg.at (⟨16, []⟩)))],    last := End.check              false              (Arg.at (⟨17, [Step.field 1]⟩))              8 }

def atomBB8 : Code := { body := [((⟨15, []⟩),              Rhs.use                (Arg.at (⟨17, [Step.field 0]⟩)))],    last := End.call              (⟨14, []⟩)              "Span::new"              [Arg.at (⟨4, []⟩), Arg.at (⟨15, []⟩)]              9 }

def atomBB9 : Code := { body := [((⟨18, []⟩),              Rhs.op                "Eq"                [Arg.at (⟨5, []⟩), Arg.char ']'])],    last := End.switch (Arg.at (⟨18, []⟩)) [(0, 13)] (some 10) }

def atomBB10 : Code := { body := [],    last := End.switch (Arg.at (⟨3, []⟩)) [(0, 11)] (some 13) }

def atomBB11 : Code := { body := [],    last := End.call              (⟨19, []⟩)              "ClassAtom::literal"              [Arg.char ']', Arg.at (⟨14, []⟩)]              12 }

def atomBB12 : Code := { body := [((⟨0, []⟩),              Rhs.make "Ok" [Arg.at (⟨19, []⟩)])],    last := End.goto 32 }

def atomBB13 : Code := { body := [((⟨20, []⟩),              Rhs.op                "Eq"                [Arg.at (⟨5, []⟩), Arg.char '\\'])],    last := End.switch (Arg.at (⟨20, []⟩)) [(0, 15)] (some 14) }

def atomBB14 : Code := { body := [],    last := End.call              (⟨23, []⟩)              "Parser::<'_>::parse_escape"              [Arg.at (⟨1, []⟩), Arg.bool true]              16 }

def atomBB15 : Code := { body := [((⟨40, []⟩),              Rhs.ref (⟨1, [Step.deref]⟩))],    last := End.call              (⟨39, []⟩)              "Parser::<'_>::literal_expr"              [Arg.at (⟨40, []⟩),               Arg.at (⟨5, []⟩),               Arg.at (⟨14, []⟩)]              25 }

def atomBB16 : Code := { body := [],    last := End.call              (⟨22, []⟩)              "<Result<Expr, FrontendError> as Try>::branch"              [Arg.at (⟨23, []⟩)]              17 }

def atomBB17 : Code := { body := [((⟨24, []⟩), Rhs.disc (⟨22, []⟩))],    last := End.switch              (Arg.at (⟨24, []⟩))              [(0, 18), (1, 19)]              (some 4) }

def atomBB18 : Code := { body := [((⟨26, []⟩),              Rhs.use                (Arg.at                  (⟨22, [Step.variant "Continue", Step.field 0]⟩))),             ((⟨21, []⟩),              Rhs.use (Arg.at (⟨26, []⟩))),             ((⟨27, []⟩),              Rhs.disc (⟨21, [Step.field 0]⟩))],    last := End.switch              (Arg.at (⟨27, []⟩))              [(1, 22), (2, 21)]              (some 20) }

def atomBB19 : Code := { body := [((⟨25, []⟩),              Rhs.use                (Arg.at                  (⟨22, [Step.variant "Break", Step.field 0]⟩)))],    last := End.call              (⟨0, []⟩)              "<Result<ClassAtom, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual"              [Arg.at (⟨25, []⟩)]              32 }

def atomBB20 : Code := { body := [],    last := End.call              (⟨36, []⟩)              "Arguments::<'_>::from_str_nonconst"              [Arg.str                 "internal error: entered unreachable code: escape only returns literal or charset"]              24 }

def atomBB21 : Code := { body := [((⟨31, []⟩),              Rhs.use                (Arg.at                  (⟨21, [Step.field 0,                             Step.variant "CharSet",                             Step.field 0]⟩))),             ((⟨33, []⟩), Rhs.make "None" []),             ((⟨34, []⟩),              Rhs.use                (Arg.at (⟨21, [Step.field 1]⟩))),             ((⟨32, []⟩),              Rhs.make                "ClassAtom"                [Arg.at (⟨31, []⟩),                 Arg.at (⟨33, []⟩),                 Arg.at (⟨34, []⟩)]),             ((⟨0, []⟩),              Rhs.make "Ok" [Arg.at (⟨32, []⟩)])],    last := End.goto 31 }

def atomBB22 : Code := { body := [((⟨28, []⟩),              Rhs.use                (Arg.at                  (⟨21, [Step.field 0,                             Step.variant "Literal",                             Step.field 0]⟩))),             ((⟨30, []⟩),              Rhs.use                (Arg.at (⟨21, [Step.field 1]⟩)))],    last := End.call              (⟨29, []⟩)              "ClassAtom::literal"              [Arg.at (⟨28, []⟩),               Arg.at (⟨30, []⟩)]              23 }

def atomBB23 : Code := { body := [((⟨0, []⟩),              Rhs.make "Ok" [Arg.at (⟨29, []⟩)])],    last := End.goto 31 }

def atomBB24 : Code := { body := [], last := End.stop }

def atomBB25 : Code := { body := [],    last := End.call              (⟨38, []⟩)              "<Result<Expr, FrontendError> as Try>::branch"              [Arg.at (⟨39, []⟩)]              26 }

def atomBB26 : Code := { body := [((⟨41, []⟩), Rhs.disc (⟨38, []⟩))],    last := End.switch              (Arg.at (⟨41, []⟩))              [(0, 27), (1, 28)]              (some 4) }

def atomBB27 : Code := { body := [((⟨43, []⟩),              Rhs.use                (Arg.at                  (⟨38, [Step.variant "Continue", Step.field 0]⟩))),             ((⟨37, []⟩),              Rhs.use (Arg.at (⟨43, []⟩)))],    last := End.drop (⟨37, []⟩) 29 }

def atomBB28 : Code := { body := [((⟨42, []⟩),              Rhs.use                (Arg.at                  (⟨38, [Step.variant "Break", Step.field 0]⟩)))],    last := End.call              (⟨0, []⟩)              "<Result<ClassAtom, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual"              [Arg.at (⟨42, []⟩)]              32 }

def atomBB29 : Code := { body := [],    last := End.call              (⟨44, []⟩)              "ClassAtom::literal"              [Arg.at (⟨5, []⟩), Arg.at (⟨14, []⟩)]              30 }

def atomBB30 : Code := { body := [((⟨0, []⟩),              Rhs.make "Ok" [Arg.at (⟨44, []⟩)])],    last := End.goto 32 }

def atomBB31 : Code := { body := [((⟨46, []⟩),              Rhs.disc (⟨21, [Step.field 0]⟩))],    last := End.switch (Arg.at (⟨46, []⟩)) [(2, 32)] (some 33) }

def atomBB32 : Code := { body := [], last := End.ret }

def atomBB33 : Code := { body := [], last := End.drop (⟨21, [Step.field 0]⟩) 32 }

def atomCode : List Code := [ atomBB0, atomBB1, atomBB2, atomBB3, atomBB4, atomBB5, atomBB6, atomBB7, atomBB8, atomBB9, atomBB10, atomBB11, atomBB12, atomBB13, atomBB14, atomBB15, atomBB16, atomBB17, atomBB18, atomBB19, atomBB20, atomBB21, atomBB22, atomBB23, atomBB24, atomBB25, atomBB26, atomBB27, atomBB28, atomBB29, atomBB30, atomBB31, atomBB32, atomBB33]
theorem atomAt0 : atomCode[0]? = some atomBB0 := rfl
theorem atomAt1 : atomCode[1]? = some atomBB1 := rfl
theorem atomAt2 : atomCode[2]? = some atomBB2 := rfl
theorem atomAt3 : atomCode[3]? = some atomBB3 := rfl
theorem atomAt4 : atomCode[4]? = some atomBB4 := rfl
theorem atomAt5 : atomCode[5]? = some atomBB5 := rfl
theorem atomAt6 : atomCode[6]? = some atomBB6 := rfl
theorem atomAt7 : atomCode[7]? = some atomBB7 := rfl
theorem atomAt8 : atomCode[8]? = some atomBB8 := rfl
theorem atomAt9 : atomCode[9]? = some atomBB9 := rfl
theorem atomAt10 : atomCode[10]? = some atomBB10 := rfl
theorem atomAt11 : atomCode[11]? = some atomBB11 := rfl
theorem atomAt12 : atomCode[12]? = some atomBB12 := rfl
theorem atomAt13 : atomCode[13]? = some atomBB13 := rfl
theorem atomAt14 : atomCode[14]? = some atomBB14 := rfl
theorem atomAt15 : atomCode[15]? = some atomBB15 := rfl
theorem atomAt16 : atomCode[16]? = some atomBB16 := rfl
theorem atomAt17 : atomCode[17]? = some atomBB17 := rfl
theorem atomAt18 : atomCode[18]? = some atomBB18 := rfl
theorem atomAt19 : atomCode[19]? = some atomBB19 := rfl
theorem atomAt20 : atomCode[20]? = some atomBB20 := rfl
theorem atomAt21 : atomCode[21]? = some atomBB21 := rfl
theorem atomAt22 : atomCode[22]? = some atomBB22 := rfl
theorem atomAt23 : atomCode[23]? = some atomBB23 := rfl
theorem atomAt24 : atomCode[24]? = some atomBB24 := rfl
theorem atomAt25 : atomCode[25]? = some atomBB25 := rfl
theorem atomAt26 : atomCode[26]? = some atomBB26 := rfl
theorem atomAt27 : atomCode[27]? = some atomBB27 := rfl
theorem atomAt28 : atomCode[28]? = some atomBB28 := rfl
theorem atomAt29 : atomCode[29]? = some atomBB29 := rfl
theorem atomAt30 : atomCode[30]? = some atomBB30 := rfl
theorem atomAt31 : atomCode[31]? = some atomBB31 := rfl
theorem atomAt32 : atomCode[32]? = some atomBB32 := rfl
theorem atomAt33 : atomCode[33]? = some atomBB33 := rfl
#guard decide (atomBody.lower = some atomCode)
def atomCheck (img : Array String) : Bool := atomBody.check img && decide (atomBody.lower = some atomCode)

end RegexRel.OneReader.ClassParser
