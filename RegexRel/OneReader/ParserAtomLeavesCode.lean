import RegexRel.OneReader.ParserGroupLowered

namespace RegexRel.OneReader.ParserAtomLeaves
open ParserGroup (code56131)
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

def leafBB0 : Code := { body := [],    last := End.call              (⟨6, []⟩)              "Parser::<'_>::bump"              [Arg.at (⟨1, []⟩)]              1 }
theorem leafAt0 : code56131[0]? = some leafBB0 := rfl

def leafBB1 : Code := { body := [((⟨88, []⟩),              Rhs.use                (Arg.at                  (⟨1, [Step.deref, Step.field 0]⟩))),             ((⟨7, []⟩),              Rhs.make                "{closure@src/parser.rs:295:50: 295:52}"                [Arg.at (⟨88, []⟩)])],    last := End.call              (⟨5, []⟩)              "std::option::Option::<(usize, char)>::ok_or_else::<FrontendError, {closure@src/parser.rs:295:50: 295:52}>"              [Arg.at (⟨6, []⟩), Arg.at (⟨7, []⟩)]              2 }
theorem leafAt1 : code56131[1]? = some leafBB1 := rfl

def leafBB2 : Code := { body := [],    last := End.call              (⟨4, []⟩)              "<Result<(usize, char), FrontendError> as Try>::branch"              [Arg.at (⟨5, []⟩)]              3 }
theorem leafAt2 : code56131[2]? = some leafBB2 := rfl

def leafBB3 : Code := { body := [((⟨8, []⟩), Rhs.disc (⟨4, []⟩))],    last := End.switch              (Arg.at (⟨8, []⟩))              [(0, 5), (1, 6)]              (some 4) }
theorem leafAt3 : code56131[3]? = some leafBB3 := rfl

def leafBB4 : Code := { body := [], last := End.stop }
theorem leafAt4 : code56131[4]? = some leafBB4 := rfl

def leafBB5 : Code := { body := [((⟨10, []⟩),              Rhs.use                (Arg.at                  (⟨4, [Step.variant "Continue", Step.field 0]⟩))),             ((⟨2, []⟩),              Rhs.use                (Arg.at (⟨10, [Step.field 0]⟩))),             ((⟨3, []⟩),              Rhs.use                (Arg.at (⟨10, [Step.field 1]⟩)))],    last := End.call              (⟨12, []⟩)              "char::methods::<impl char>::len_utf8"              [Arg.at (⟨3, []⟩)]              7 }
theorem leafAt5 : code56131[5]? = some leafBB5 := rfl

def leafBB6 : Code := { body := [((⟨9, []⟩),              Rhs.use                (Arg.at                  (⟨4, [Step.variant "Break", Step.field 0]⟩)))],    last := End.call              (⟨0, []⟩)              "<Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual"              [Arg.at (⟨9, []⟩)]              71 }
theorem leafAt6 : code56131[6]? = some leafBB6 := rfl

def leafBB7 : Code := { body := [((⟨13, []⟩),              Rhs.wordOp                "AddWithOverflow"                64                (Arg.at (⟨2, []⟩))                (Arg.at (⟨12, []⟩)))],    last := End.check              false              (Arg.at (⟨13, [Step.field 1]⟩))              8 }
theorem leafAt7 : code56131[7]? = some leafBB7 := rfl

def leafBB8 : Code := { body := [((⟨11, []⟩),              Rhs.use                (Arg.at (⟨13, [Step.field 0]⟩))),             ((⟨200, []⟩),              Rhs.cast                (Cast.integer 32 false)                (Arg.at (⟨3, []⟩)))],    last := End.switch              (Arg.at (⟨200, []⟩))              [(40, 17),               (91, 16),               (46, 15),               (92, 14),               (94, 13),               (36, 12),               (42, 11),               (43, 11),               (63, 11),               (123, 11),               (41, 10)]              (some 9) }
theorem leafAt8 : code56131[8]? = some leafBB8 := rfl

def leafBB9 : Code := { body := [((⟨86, []⟩),              Rhs.ref (⟨1, [Step.deref]⟩))],    last := End.call              (⟨87, []⟩)              "Span::new"              [Arg.at (⟨2, []⟩), Arg.at (⟨11, []⟩)]              69 }
theorem leafAt9 : code56131[9]? = some leafBB9 := rfl

def leafBB10 : Code := { body := [],    last := End.call              (⟨85, []⟩)              "Span::new"              [Arg.at (⟨2, []⟩), Arg.at (⟨11, []⟩)]              67 }
theorem leafAt10 : code56131[10]? = some leafBB10 := rfl

def leafBB11 : Code := { body := [((⟨78, []⟩), Rhs.ref (⟨3, []⟩)),             ((⟨77, []⟩),              Rhs.make "," [Arg.at (⟨78, []⟩)]),             ((⟨89, []⟩),              Rhs.use                (Arg.at (⟨77, [Step.field 0]⟩)))],    last := End.call              (⟨80, []⟩)              "core::fmt::rt::Argument::<'_>::new_debug::<char>"              [Arg.at (⟨89, []⟩)]              61 }
theorem leafAt11 : code56131[11]? = some leafBB11 := rfl

def leafBB12 : Code := { body := [((⟨71, []⟩), Rhs.make "AnchorEnd" [])],    last := End.call              (⟨72, []⟩)              "Span::new"              [Arg.at (⟨2, []⟩), Arg.at (⟨11, []⟩)]              59 }
theorem leafAt12 : code56131[12]? = some leafBB12 := rfl

def leafBB13 : Code := { body := [((⟨68, []⟩), Rhs.make "AnchorStart" [])],    last := End.call              (⟨69, []⟩)              "Span::new"              [Arg.at (⟨2, []⟩), Arg.at (⟨11, []⟩)]              57 }
theorem leafAt13 : code56131[13]? = some leafBB13 := rfl

def leafBB14 : Code := { body := [],    last := End.call              (⟨0, []⟩)              "Parser::<'_>::parse_escape"              [Arg.at (⟨1, []⟩), Arg.bool false]              71 }
theorem leafAt14 : code56131[14]? = some leafBB14 := rfl

def leafBB15 : Code := { body := [((⟨90, []⟩),              Rhs.use                (Arg.at                  (⟨1, [Step.deref, Step.field 3]⟩))),             ((⟨64, []⟩),              Rhs.use                (Arg.at                  (⟨90, [Step.deref, Step.field 0]⟩))),             ((⟨91, []⟩),              Rhs.use                (Arg.at                  (⟨1, [Step.deref, Step.field 3]⟩))),             ((⟨65, []⟩),              Rhs.use                (Arg.at                  (⟨91, [Step.deref, Step.field 4]⟩)))],    last := End.call              (⟨63, []⟩)              "CharSet::any"              [Arg.at (⟨64, []⟩),               Arg.at (⟨65, []⟩)]              54 }
theorem leafAt15 : code56131[15]? = some leafBB15 := rfl

def leafBB16 : Code := { body := [],    last := End.call              (⟨0, []⟩)              "Parser::<'_>::parse_class"              [Arg.at (⟨1, []⟩), Arg.at (⟨2, []⟩)]              71 }
theorem leafAt16 : code56131[16]? = some leafBB16 := rfl

def leafBB54 : Code := { body := [((⟨62, []⟩),              Rhs.make "CharSet" [Arg.at (⟨63, []⟩)])],    last := End.call              (⟨66, []⟩)              "Span::new"              [Arg.at (⟨2, []⟩), Arg.at (⟨11, []⟩)]              55 }
theorem leafAt54 : code56131[54]? = some leafBB54 := rfl

def leafBB55 : Code := { body := [],    last := End.call              (⟨61, []⟩)              "Expr::new"              [Arg.at (⟨62, []⟩),               Arg.at (⟨66, []⟩)]              56 }
theorem leafAt55 : code56131[55]? = some leafBB55 := rfl

def leafBB56 : Code := { body := [((⟨0, []⟩),              Rhs.make "Ok" [Arg.at (⟨61, []⟩)])],    last := End.goto 71 }
theorem leafAt56 : code56131[56]? = some leafBB56 := rfl

def leafBB57 : Code := { body := [],    last := End.call              (⟨67, []⟩)              "Expr::new"              [Arg.at (⟨68, []⟩),               Arg.at (⟨69, []⟩)]              58 }
theorem leafAt57 : code56131[57]? = some leafBB57 := rfl

def leafBB58 : Code := { body := [((⟨0, []⟩),              Rhs.make "Ok" [Arg.at (⟨67, []⟩)])],    last := End.goto 71 }
theorem leafAt58 : code56131[58]? = some leafBB58 := rfl

def leafBB59 : Code := { body := [],    last := End.call              (⟨70, []⟩)              "Expr::new"              [Arg.at (⟨71, []⟩),               Arg.at (⟨72, []⟩)]              60 }
theorem leafAt59 : code56131[59]? = some leafBB59 := rfl

def leafBB60 : Code := { body := [((⟨0, []⟩),              Rhs.make "Ok" [Arg.at (⟨70, []⟩)])],    last := End.goto 71 }
theorem leafAt60 : code56131[60]? = some leafBB60 := rfl

def leafBB61 : Code := { body := [((⟨79, []⟩),              Rhs.make "[]" [Arg.at (⟨80, []⟩)]),             ((⟨81, []⟩),              Rhs.use                (Arg.str "b\"\\x0bquantifier \\xc0\\x16 has no preceding atom\\x00")),             ((⟨82, []⟩), Rhs.ref (⟨79, []⟩))],    last := End.call              (⟨76, []⟩)              "Arguments::<'_>::new::<37, 1>"              [Arg.at (⟨81, []⟩),               Arg.at (⟨82, []⟩)]              62 }
theorem leafAt61 : code56131[61]? = some leafBB61 := rfl

def leafBB62 : Code := { body := [],    last := End.call              (⟨75, []⟩)              "format"              [Arg.at (⟨76, []⟩)]              63 }
theorem leafAt62 : code56131[62]? = some leafBB62 := rfl

def leafBB63 : Code := { body := [],    last := End.call              (⟨74, []⟩)              "must_use::<std::string::String>"              [Arg.at (⟨75, []⟩)]              64 }
theorem leafAt63 : code56131[63]? = some leafBB63 := rfl

def leafBB64 : Code := { body := [],    last := End.call              (⟨83, []⟩)              "Span::new"              [Arg.at (⟨2, []⟩), Arg.at (⟨11, []⟩)]              65 }
theorem leafAt64 : code56131[64]? = some leafBB64 := rfl

def leafBB65 : Code := { body := [],    last := End.call              (⟨73, []⟩)              "FrontendError::syntax::<std::string::String>"              [Arg.at (⟨74, []⟩),               Arg.at (⟨83, []⟩)]              66 }
theorem leafAt65 : code56131[65]? = some leafBB65 := rfl

def leafBB66 : Code := { body := [((⟨0, []⟩),              Rhs.make "Err" [Arg.at (⟨73, []⟩)])],    last := End.goto 71 }
theorem leafAt66 : code56131[66]? = some leafBB66 := rfl

def leafBB67 : Code := { body := [],    last := End.call              (⟨84, []⟩)              "FrontendError::syntax::<&str>"              [Arg.str "unmatched ')'", Arg.at (⟨85, []⟩)]              68 }
theorem leafAt67 : code56131[67]? = some leafBB67 := rfl

def leafBB68 : Code := { body := [((⟨0, []⟩),              Rhs.make "Err" [Arg.at (⟨84, []⟩)])],    last := End.goto 71 }
theorem leafAt68 : code56131[68]? = some leafBB68 := rfl

def leafBB69 : Code := { body := [],    last := End.call              (⟨0, []⟩)              "Parser::<'_>::literal_expr"              [Arg.at (⟨86, []⟩),               Arg.at (⟨3, []⟩),               Arg.at (⟨87, []⟩)]              71 }
theorem leafAt69 : code56131[69]? = some leafBB69 := rfl

def leafBB71 : Code := { body := [], last := End.ret }
theorem leafAt71 : code56131[71]? = some leafBB71 := rfl

end RegexRel.OneReader.ParserAtomLeaves
