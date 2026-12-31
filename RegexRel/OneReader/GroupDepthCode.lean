import RegexRel.OneReader.ParserGroupCode
import RegexRel.OneReader.Promotions
import RegexRel.OneReader.FrontendErrors

namespace RegexRel.OneReader.GroupDepth
open LinkedBodies (Capture)
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def capture : Capture := ⟨79298, 79363, "fn check_group_depth(_1: &str) -> Result<(), FrontendError> {", [
  (["_2 = ClassScan::Outside;", "_3 = const false;", "_4 = const 0_usize;"], "_6 = core::str::<impl str>::char_indices(copy _1) -> [return: bb1, unwind unreachable];"),
  ([], "_5 = <CharIndices<'_> as IntoIterator>::into_iter(move _6) -> [return: bb2, unwind unreachable];"),
  (["_7 = move _5;"], "goto -> bb3;"),
  (["_9 = &mut _7;"], "_8 = <CharIndices<'_> as Iterator>::next(copy _9) -> [return: bb4, unwind unreachable];"),
  (["_10 = discriminant(_8);"], "switchInt(move _10) -> [0: bb7, 1: bb6, otherwise: bb5];"),
  ([], "unreachable;"),
  (["_11 = copy (((_8 as Some).0: (usize, char)).0: usize);", "_12 = copy (((_8 as Some).0: (usize, char)).1: char);", "_13 = copy _3;"], "switchInt(move _13) -> [0: bb9, otherwise: bb8];"),
  (["_0 = Result::<(), FrontendError>::Ok(const ());"], "goto -> bb35;"),
  (["_3 = const false;"], "goto -> bb3;"),
  (["_3 = Eq(copy _12, const '\\\\');", "_15 = discriminant(_2);"], "switchInt(move _15) -> [0: bb13, 1: bb12, 3: bb11, 2: bb10, otherwise: bb5];"),
  (["_14 = ClassScan::Rest;"], "goto -> bb34;"),
  (["_39 = Eq(copy _12, const ']');"], "switchInt(move _39) -> [0: bb10, otherwise: bb33];"),
  (["_38 = Eq(copy _12, const '^');"], "switchInt(move _38) -> [0: bb10, otherwise: bb32];"),
  (["_16 = Eq(copy _12, const '[');"], "switchInt(move _16) -> [0: bb15, otherwise: bb14];"),
  (["_14 = ClassScan::Open;"], "goto -> bb34;"),
  (["_17 = Eq(copy _12, const '(');"], "switchInt(move _17) -> [0: bb28, otherwise: bb16];"),
  (["_19 = copy _4;", "_18 = Eq(move _19, const parser::MAX_GROUP_DEPTH);"], "switchInt(move _18) -> [0: bb26, otherwise: bb17];"),
  (["_26 = const parser::check_group_depth::promoted[0];", "_25 = (move _26,);", "_40 = no_retag copy (_25.0: &usize);"], "_28 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _40) -> [return: bb18, unwind unreachable];"),
  (["_27 = [move _28];", "_29 = const b\"-group nesting exceeds the supported limit of \\xc0\\x00\";", "_30 = &_27;"], "_24 = Arguments::<'_>::new::<48, 1>(move _29, copy _30) -> [return: bb19, unwind unreachable];"),
  ([], "_23 = format(move _24) -> [return: bb20, unwind unreachable];"),
  ([], "_22 = must_use::<std::string::String>(move _23) -> [return: bb21, unwind unreachable];"),
  (["_33 = AddWithOverflow(copy _11, const 1_usize);"], "assert(!move (_33.1: bool), \"attempt to compute `{} + {}`, which would overflow\", copy _11, const 1_usize) -> [success: bb22, unwind unreachable];"),
  (["_32 = move (_33.0: usize);"], "_31 = Span::new(copy _11, move _32) -> [return: bb23, unwind unreachable];"),
  ([], "_21 = FrontendError::unsupported::<std::string::String>(move _22, move _31) -> [return: bb24, unwind unreachable];"),
  ([], "_20 = FrontendError::with_hint::<&str>(move _21, const \"reduce nested grouping\") -> [return: bb25, unwind unreachable];"),
  (["_0 = Result::<(), FrontendError>::Err(move _20);"], "goto -> bb35;"),
  (["_34 = AddWithOverflow(copy _4, const 1_usize);"], "assert(!move (_34.1: bool), \"attempt to compute `{} + {}`, which would overflow\", copy _4, const 1_usize) -> [success: bb27, unwind unreachable];"),
  (["_4 = move (_34.0: usize);"], "goto -> bb31;"),
  (["_35 = Eq(copy _12, const ')');"], "switchInt(move _35) -> [0: bb31, otherwise: bb29];"),
  (["_37 = copy _4;"], "_36 = core::num::<impl usize>::saturating_sub(move _37, const 1_usize) -> [return: bb30, unwind unreachable];"),
  (["_4 = move _36;"], "goto -> bb31;"),
  (["_14 = ClassScan::Outside;"], "goto -> bb34;"),
  (["_14 = ClassScan::First;"], "goto -> bb34;"),
  (["_14 = ClassScan::Outside;"], "goto -> bb34;"),
  (["_2 = move _14;"], "goto -> bb3;"),
  ([], "return;")]⟩

def header : Array String := #["    debug pattern => _1;", "    let mut _0: std::result::Result<(), parser::FrontendError>;", "    let mut _2: parser::ClassScan;", "    let mut _5: std::str::CharIndices<'_>;", "    let mut _6: std::str::CharIndices<'_>;", "    let mut _8: std::option::Option<(usize, char)>;", "    let mut _9: &mut std::str::CharIndices<'_>;", "    let mut _10: isize;", "    let mut _13: bool;", "    let mut _14: parser::ClassScan;", "    let mut _15: isize;", "    let mut _16: bool;", "    let mut _17: bool;", "    let mut _18: bool;", "    let mut _19: usize;", "    let mut _20: parser::FrontendError;", "    let mut _21: parser::FrontendError;", "    let mut _22: std::string::String;", "    let mut _23: std::string::String;", "    let mut _24: std::fmt::Arguments<'_>;", "    let mut _26: &usize;", "    let mut _28: core::fmt::rt::Argument<'_>;", "    let mut _29: &[u8; 48];", "    let _30: &[core::fmt::rt::Argument<'_>; 1];", "    let mut _31: ast::Span;", "    let mut _32: usize;", "    let mut _33: (usize, bool);", "    let mut _34: (usize, bool);", "    let mut _35: bool;", "    let mut _36: usize;", "    let mut _37: usize;", "    let mut _38: bool;", "    let mut _39: bool;", "    let mut _40: &usize;", "    scope 1 {", "        debug class => _2;", "        let mut _3: bool;", "        scope 2 {", "            debug escaped => _3;", "            let mut _4: usize;", "            scope 3 {", "                debug depth => _4;", "                let mut _7: std::str::CharIndices<'_>;", "                scope 4 {", "                    debug iter => _7;", "                    let _11: usize;", "                    let _12: char;", "                    scope 5 {", "                        debug offset => _11;", "                        debug ch => _12;", "                        let _25: (&usize,);", "                        scope 6 {", "                            debug args => _25;", "                            let _27: [core::fmt::rt::Argument<'_>; 1];", "                            scope 7 {", "                                debug args => _27;", "                            }", "                        }", "                    }", "                }", "            }", "        }", "    }", ""]

def types : List (Nat × String) := [(0, "std::result::Result<(), parser::FrontendError>"), (2, "parser::ClassScan"), (5, "std::str::CharIndices<'_>"), (6, "std::str::CharIndices<'_>"), (8, "std::option::Option<(usize, char)>"), (9, "&mut std::str::CharIndices<'_>"), (10, "isize"), (13, "bool"), (14, "parser::ClassScan"), (15, "isize"), (16, "bool"), (17, "bool"), (18, "bool"), (19, "usize"), (20, "parser::FrontendError"), (21, "parser::FrontendError"), (22, "std::string::String"), (23, "std::string::String"), (24, "std::fmt::Arguments<'_>"), (26, "&usize"), (28, "core::fmt::rt::Argument<'_>"), (29, "&[u8; 48]"), (30, "&[core::fmt::rt::Argument<'_>; 1]"), (31, "ast::Span"), (32, "usize"), (33, "(usize, bool)"), (34, "(usize, bool)"), (35, "bool"), (36, "usize"), (37, "usize"), (38, "bool"), (39, "bool"), (40, "&usize"), (3, "bool"), (4, "usize"), (7, "std::str::CharIndices<'_>"), (11, "usize"), (12, "char"), (25, "(&usize,)"), (27, "[core::fmt::rt::Argument<'_>; 1]")]

def localType (n : Nat) : Option String := (types.find? fun p => p.1 = n).map Prod.snd

def readCode := compileTyped localType capture.text

def b0 : Code := ⟨[(⟨2, []⟩, Rhs.make "Outside" []),
            (⟨3, []⟩, Rhs.use (Arg.bool false)),
            (⟨4, []⟩, Rhs.use (Arg.nat 0))],
   End.call
             ⟨6, []⟩
             "core::str::<impl str>::char_indices"
             [Arg.at ⟨1, []⟩]
             1⟩

def b1 : Code := ⟨[],
   End.call
             ⟨5, []⟩
             "<CharIndices<'_> as IntoIterator>::into_iter"
             [Arg.at ⟨6, []⟩]
             2⟩

def b2 : Code := ⟨[(⟨7, []⟩,
             Rhs.use (Arg.at ⟨5, []⟩))],
   End.goto 3⟩

def b3 : Code := ⟨[(⟨9, []⟩, Rhs.ref ⟨7, []⟩)],
   End.call
             ⟨8, []⟩
             "<CharIndices<'_> as Iterator>::next"
             [Arg.at ⟨9, []⟩]
             4⟩

def b4 : Code := ⟨[(⟨10, []⟩, Rhs.disc ⟨8, []⟩)],
   End.switch
             (Arg.at ⟨10, []⟩)
             [(0, 7), (1, 6)]
             (some 5)⟩

def b5 : Code := ⟨[], End.stop⟩

def b6 : Code := ⟨[(⟨11, []⟩,
             Rhs.use
               (Arg.at
                 ⟨8, [Step.variant "Some",
                            Step.field 0,
                            Step.field 0]⟩)),
            (⟨12, []⟩,
             Rhs.use
               (Arg.at
                 ⟨8, [Step.variant "Some",
                            Step.field 0,
                            Step.field 1]⟩)),
            (⟨13, []⟩,
             Rhs.use (Arg.at ⟨3, []⟩))],
   End.switch (Arg.at ⟨13, []⟩) [(0, 9)] (some 8)⟩

def b7 : Code := ⟨[(⟨0, []⟩, Rhs.make "Ok" [Arg.unit])],
   End.goto 35⟩

def b8 : Code := ⟨[(⟨3, []⟩, Rhs.use (Arg.bool false))],
   End.goto 3⟩

def b9 : Code := ⟨[(⟨3, []⟩,
             Rhs.op
               "Eq"
               [Arg.at ⟨12, []⟩, Arg.char '\\']),
            (⟨15, []⟩, Rhs.disc ⟨2, []⟩)],
   End.switch
             (Arg.at ⟨15, []⟩)
             [(0, 13), (1, 12), (3, 11), (2, 10)]
             (some 5)⟩

def b10 : Code := ⟨[(⟨14, []⟩, Rhs.make "Rest" [])],
   End.goto 34⟩

def b11 : Code := ⟨[(⟨39, []⟩,
             Rhs.op
               "Eq"
               [Arg.at ⟨12, []⟩, Arg.char ']'])],
   End.switch (Arg.at ⟨39, []⟩) [(0, 10)] (some 33)⟩

def b12 : Code := ⟨[(⟨38, []⟩,
             Rhs.op
               "Eq"
               [Arg.at ⟨12, []⟩, Arg.char '^'])],
   End.switch (Arg.at ⟨38, []⟩) [(0, 10)] (some 32)⟩

def b13 : Code := ⟨[(⟨16, []⟩,
             Rhs.op
               "Eq"
               [Arg.at ⟨12, []⟩, Arg.char '['])],
   End.switch (Arg.at ⟨16, []⟩) [(0, 15)] (some 14)⟩

def b14 : Code := ⟨[(⟨14, []⟩, Rhs.make "Open" [])],
   End.goto 34⟩

def b15 : Code := ⟨[(⟨17, []⟩,
             Rhs.op
               "Eq"
               [Arg.at ⟨12, []⟩, Arg.char '('])],
   End.switch (Arg.at ⟨17, []⟩) [(0, 28)] (some 16)⟩

def b16 : Code := ⟨[(⟨19, []⟩,
             Rhs.use (Arg.at ⟨4, []⟩)),
            (⟨18, []⟩,
             Rhs.op
               "Eq"
               [Arg.at ⟨19, []⟩,
                Arg.named "parser::MAX_GROUP_DEPTH"])],
   End.switch (Arg.at ⟨18, []⟩) [(0, 26)] (some 17)⟩

def b17 : Code := ⟨[(⟨26, []⟩,
             Rhs.use (Arg.named "parser::check_group_depth::promoted[0]")),
            (⟨25, []⟩,
             Rhs.make "," [Arg.at ⟨26, []⟩]),
            (⟨40, []⟩,
             Rhs.use
               (Arg.at ⟨25, [Step.field 0]⟩))],
   End.call
             ⟨28, []⟩
             "core::fmt::rt::Argument::<'_>::new_display::<usize>"
             [Arg.at ⟨40, []⟩]
             18⟩

def b18 : Code := ⟨[(⟨27, []⟩,
             Rhs.make "[]" [Arg.at ⟨28, []⟩]),
            (⟨29, []⟩,
             Rhs.use
               (Arg.str "b\"-group nesting exceeds the supported limit of \\xc0\\x00")),
            (⟨30, []⟩, Rhs.ref ⟨27, []⟩)],
   End.call
             ⟨24, []⟩
             "Arguments::<'_>::new::<48, 1>"
             [Arg.at ⟨29, []⟩,
              Arg.at ⟨30, []⟩]
             19⟩

def b19 : Code := ⟨[],
   End.call
             ⟨23, []⟩
             "format"
             [Arg.at ⟨24, []⟩]
             20⟩

def b20 : Code := ⟨[],
   End.call
             ⟨22, []⟩
             "must_use::<std::string::String>"
             [Arg.at ⟨23, []⟩]
             21⟩

def b21 : Code := ⟨[(⟨33, []⟩,
             Rhs.wordOp
               "AddWithOverflow"
               64
               (Arg.at ⟨11, []⟩)
               (Arg.nat 1))],
   End.check
             false
             (Arg.at ⟨33, [Step.field 1]⟩)
             22⟩

def b22 : Code := ⟨[(⟨32, []⟩,
             Rhs.use
               (Arg.at ⟨33, [Step.field 0]⟩))],
   End.call
             ⟨31, []⟩
             "Span::new"
             [Arg.at ⟨11, []⟩,
              Arg.at ⟨32, []⟩]
             23⟩

def b23 : Code := ⟨[],
   End.call
             ⟨21, []⟩
             "FrontendError::unsupported::<std::string::String>"
             [Arg.at ⟨22, []⟩,
              Arg.at ⟨31, []⟩]
             24⟩

def b24 : Code := ⟨[],
   End.call
             ⟨20, []⟩
             "FrontendError::with_hint::<&str>"
             [Arg.at ⟨21, []⟩, Arg.str "reduce nested grouping"]
             25⟩

def b25 : Code := ⟨[(⟨0, []⟩,
             Rhs.make "Err" [Arg.at ⟨20, []⟩])],
   End.goto 35⟩

def b26 : Code := ⟨[(⟨34, []⟩,
             Rhs.wordOp
               "AddWithOverflow"
               64
               (Arg.at ⟨4, []⟩)
               (Arg.nat 1))],
   End.check
             false
             (Arg.at ⟨34, [Step.field 1]⟩)
             27⟩

def b27 : Code := ⟨[(⟨4, []⟩,
             Rhs.use
               (Arg.at ⟨34, [Step.field 0]⟩))],
   End.goto 31⟩

def b28 : Code := ⟨[(⟨35, []⟩,
             Rhs.op
               "Eq"
               [Arg.at ⟨12, []⟩, Arg.char ')'])],
   End.switch (Arg.at ⟨35, []⟩) [(0, 31)] (some 29)⟩

def b29 : Code := ⟨[(⟨37, []⟩,
             Rhs.use (Arg.at ⟨4, []⟩))],
   End.call
             ⟨36, []⟩
             "core::num::<impl usize>::saturating_sub"
             [Arg.at ⟨37, []⟩, Arg.nat 1]
             30⟩

def b30 : Code := ⟨[(⟨4, []⟩,
             Rhs.use (Arg.at ⟨36, []⟩))],
   End.goto 31⟩

def b31 : Code := ⟨[(⟨14, []⟩, Rhs.make "Outside" [])],
   End.goto 34⟩

def b32 : Code := ⟨[(⟨14, []⟩, Rhs.make "First" [])],
   End.goto 34⟩

def b33 : Code := ⟨[(⟨14, []⟩, Rhs.make "Outside" [])],
   End.goto 34⟩

def b34 : Code := ⟨[(⟨2, []⟩,
             Rhs.use (Arg.at ⟨14, []⟩))],
   End.goto 3⟩

def b35 : Code := ⟨[], End.ret⟩


def code : List Code := [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35]

#guard code.length == 36
#guard decide (readCode = some code)

def check (img : Array String) : Bool :=
  capture.check img && img.extract capture.first (capture.entry - 1) == header &&
    decide (readCode = some code) && Promotions.check img #[] .groupLimit &&
    Leaves.Id.spanNew.capture.check img && FrontendErrors.newCheck img &&
    FrontendErrors.unsupportedCheck img && FrontendErrors.hintCheck img

end RegexRel.OneReader.GroupDepth
