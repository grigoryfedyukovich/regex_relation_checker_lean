import RegexRel.OneReader.WorkerCode

/-! The complete pinned size-worker family. Local declarations are checked as
well as every instruction. The parser reader lowers the captured instructions
with the declared MIR machine-word widths. -/
namespace RegexRel.OneReader.SizeRec

open LinkedBodies (Capture)

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

def requiredCapture : Capture := ⟨78330, 78335,
  "fn required_states(_1: &Expr, _2: usize) -> Result<usize, NfaBuildError> {",
  [([],
    "_0 = count_states(copy _1, copy _2, const 1_usize) -> [return: bb1, unwind unreachable];"),
   ([],
    "return;")]⟩

def requiredLayout : Array String := #[
  "    debug expr => _1;",
  "    debug max_states => _2;",
  "    let mut _0: std::result::Result<usize, nfa::NfaBuildError>;",
  ""]

def requiredType : Nat → Option String
  | 2 => some "usize"
  | _ => none

def requiredCode : List Code :=
  [{ body := [], last := End.call ⟨0, []⟩ "count_states" [Arg.at ⟨1, []⟩, Arg.at ⟨2, []⟩, Arg.nat 1] 1 },
   { body := [], last := End.ret }]
#guard decide (compileTyped requiredType requiredCapture.text = some requiredCode)
#guard requiredCode.length == 2
def requiredCheck (img : Array String) : Bool :=
  requiredCapture.check img && img.extract requiredCapture.first (requiredCapture.entry - 1) == requiredLayout &&
    decide (compileTyped requiredType requiredCapture.text = some requiredCode)
theorem required_admitted {img : Array String} (ok : requiredCheck img = true) :
    compileTyped requiredType requiredCapture.text = some requiredCode := by
  simp only [requiredCheck, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok.2

def countCapture : Capture := ⟨78344, 78492,
  "fn count_states(_1: &Expr, _2: usize, _3: usize) -> Result<usize, NfaBuildError> {",
  [(["_4 = Gt(copy _3, const nfa::MAX_AST_DEPTH);"],
    "switchInt(move _4) -> [0: bb2, otherwise: bb1];"),
   (["_5 = NfaBuildError::DepthLimit;", "_0 = Result::<usize, NfaBuildError>::Err(move _5);"],
    "goto -> bb46;"),
   (["_7 = &((*_1).0: ast::ExprKind);", "_8 = discriminant((*_7));"],
    "switchInt(move _8) -> [3: bb6, 4: bb5, 5: bb4, otherwise: bb3];"),
   (["_6 = const 2_usize;"],
    "goto -> bb43;"),
   (["_26 = &(((*_7) as Repeat).0: std::boxed::Box<ast::Expr>);", "_27 = &(((*_7) as Repeat).1: usize);", "_28 = &(((*_7) as Repeat).2: std::option::Option<usize>);", "_32 = discriminant((*_28));"],
    "switchInt(move _32) -> [0: bb22, 1: bb23, otherwise: bb13];"),
   (["_18 = &(((*_7) as Alt).0: std::vec::Vec<ast::Expr>);"],
    "goto -> bb16;"),
   (["_9 = &(((*_7) as Concat).0: std::vec::Vec<ast::Expr>);", "_10 = &_9;", "_68 = no_retag copy (*_10);"],
    "_11 = Vec::<Expr>::is_empty(copy _68) -> [return: bb7, unwind unreachable];"),
   ([],
    "switchInt(move _11) -> [0: bb9, otherwise: bb8];"),
   (["_18 = &(((*_7) as Concat).0: std::vec::Vec<ast::Expr>);"],
    "goto -> bb16;"),
   ([],
    "_14 = <Vec<Expr> as Deref>::deref(copy _9) -> [return: bb10, unwind unreachable];"),
   ([],
    "_13 = sum_states(const 0_usize, copy _14, copy _2, copy _3) -> [return: bb11, unwind unreachable];"),
   ([],
    "_12 = <Result<usize, NfaBuildError> as Try>::branch(move _13) -> [return: bb12, unwind unreachable];"),
   (["_15 = discriminant(_12);"],
    "switchInt(move _15) -> [0: bb14, 1: bb15, otherwise: bb13];"),
   ([],
    "unreachable;"),
   (["_17 = copy ((_12 as Continue).0: usize);", "_6 = copy _17;"],
    "goto -> bb43;"),
   (["_16 = copy ((_12 as Break).0: std::result::Result<!, nfa::NfaBuildError>);"],
    "_0 = <Result<usize, NfaBuildError> as FromResidual<Result<!, NfaBuildError>>>::from_residual(copy _16) -> [return: bb46, unwind unreachable];"),
   (["_22 = copy _18;"],
    "_21 = <Vec<Expr> as Deref>::deref(move _22) -> [return: bb17, unwind unreachable];"),
   ([],
    "_20 = sum_states(const 2_usize, copy _21, copy _2, copy _3) -> [return: bb18, unwind unreachable];"),
   ([],
    "_19 = <Result<usize, NfaBuildError> as Try>::branch(move _20) -> [return: bb19, unwind unreachable];"),
   (["_23 = discriminant(_19);"],
    "switchInt(move _23) -> [0: bb20, 1: bb21, otherwise: bb13];"),
   (["_25 = copy ((_19 as Continue).0: usize);", "_6 = copy _25;"],
    "goto -> bb43;"),
   (["_24 = copy ((_19 as Break).0: std::result::Result<!, nfa::NfaBuildError>);"],
    "_0 = <Result<usize, NfaBuildError> as FromResidual<Result<!, NfaBuildError>>>::from_residual(copy _24) -> [return: bb46, unwind unreachable];"),
   (["_41 = copy (*_27);"],
    "_40 = <usize as Ord>::max(move _41, const 1_usize) -> [return: bb26, unwind unreachable];"),
   (["_33 = &(((*_28) as Some).0: usize);", "_35 = copy (*_27);", "_36 = copy (*_33);"],
    "_34 = <usize as Ord>::max(move _35, move _36) -> [return: bb24, unwind unreachable];"),
   (["_38 = copy (*_33);", "_39 = copy (*_27);"],
    "_37 = core::num::<impl usize>::saturating_sub(move _38, move _39) -> [return: bb25, unwind unreachable];"),
   (["_31 = (move _34, move _37);"],
    "goto -> bb27;"),
   (["_31 = (move _40, const 1_usize);"],
    "goto -> bb27;"),
   (["_29 = copy (_31.0: usize);", "_30 = copy (_31.1: usize);", "_43 = Eq(copy _29, const 0_usize);"],
    "switchInt(move _43) -> [0: bb29, otherwise: bb28];"),
   (["_42 = const 0_usize;"],
    "goto -> bb35;"),
   (["_69 = no_retag copy (*_26);", "_70 = copy (_69.0: std::ptr::Unique<ast::Expr>) as *const ast::Expr (BoxDerefTransmute);", "_71 = copy _70 as *const () (PtrToPtr);", "_72 = copy _71 as usize (Transmute);", "_73 = Sub(const <ast::Expr as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);", "_74 = BitAnd(copy _72, copy _73);", "_75 = Eq(copy _74, const 0_usize);"],
    "assert(copy _75, \"misaligned pointer dereference: address must be a multiple of {} but is {}\", const <ast::Expr as std::mem::SizedTypeProperties>::ALIGN, copy _72) -> [success: bb47, unwind unreachable];"),
   (["_47 = move (_48.0: usize);"],
    "_45 = count_states(move _46, copy _2, move _47) -> [return: bb31, unwind unreachable];"),
   ([],
    "_44 = <Result<usize, NfaBuildError> as Try>::branch(move _45) -> [return: bb32, unwind unreachable];"),
   (["_49 = discriminant(_44);"],
    "switchInt(move _49) -> [0: bb33, 1: bb34, otherwise: bb13];"),
   (["_51 = copy ((_44 as Continue).0: usize);", "_42 = copy _51;"],
    "goto -> bb35;"),
   (["_50 = copy ((_44 as Break).0: std::result::Result<!, nfa::NfaBuildError>);"],
    "_0 = <Result<usize, NfaBuildError> as FromResidual<Result<!, NfaBuildError>>>::from_residual(copy _50) -> [return: bb46, unwind unreachable];"),
   (["_57 = copy _42;"],
    "_56 = core::num::<impl usize>::checked_mul(move _57, copy _29) -> [return: bb36, unwind unreachable];"),
   (["_59 = &_30;", "_58 = {closure@src/nfa.rs:376:27: 376:35} { joints: move _59 };"],
    "_55 = std::option::Option::<usize>::and_then::<usize, {closure@src/nfa.rs:376:27: 376:35}>(move _56, move _58) -> [return: bb37, unwind unreachable];"),
   ([],
    "_54 = std::option::Option::<usize>::and_then::<usize, {closure@src/nfa.rs:377:27: 377:35}>(move _55, const ZeroSized: {closure@src/nfa.rs:377:27: 377:35}) -> [return: bb38, unwind unreachable];"),
   (["_60 = NfaBuildError::StateLimit;"],
    "_53 = std::option::Option::<usize>::ok_or::<NfaBuildError>(move _54, move _60) -> [return: bb39, unwind unreachable];"),
   ([],
    "_52 = <Result<usize, NfaBuildError> as Try>::branch(move _53) -> [return: bb40, unwind unreachable];"),
   (["_61 = discriminant(_52);"],
    "switchInt(move _61) -> [0: bb41, 1: bb42, otherwise: bb13];"),
   (["_63 = copy ((_52 as Continue).0: usize);", "_6 = copy _63;"],
    "goto -> bb43;"),
   (["_62 = copy ((_52 as Break).0: std::result::Result<!, nfa::NfaBuildError>);"],
    "_0 = <Result<usize, NfaBuildError> as FromResidual<Result<!, NfaBuildError>>>::from_residual(copy _62) -> [return: bb46, unwind unreachable];"),
   (["_65 = copy _6;", "_64 = Gt(move _65, copy _2);"],
    "switchInt(move _64) -> [0: bb45, otherwise: bb44];"),
   (["_66 = NfaBuildError::StateLimit;", "_0 = Result::<usize, NfaBuildError>::Err(move _66);"],
    "goto -> bb46;"),
   (["_67 = copy _6;", "_0 = Result::<usize, NfaBuildError>::Ok(move _67);"],
    "goto -> bb46;"),
   ([],
    "return;"),
   (["_76 = copy _70 as *const () (PtrToPtr);", "_77 = copy _76 as usize (Transmute);", "_78 = Eq(copy _77, const 0_usize);", "_79 = BitAnd(copy _78, const true);", "_80 = Not(copy _79);"],
    "assert(copy _80, \"null reference produced\") -> [success: bb48, unwind unreachable];"),
   (["_46 = &(*_70);", "_48 = AddWithOverflow(copy _3, const 1_usize);"],
    "assert(!move (_48.1: bool), \"attempt to compute `{} + {}`, which would overflow\", copy _3, const 1_usize) -> [success: bb30, unwind unreachable];")]⟩

def countLayout : Array String := #[
  "    debug expr => _1;",
  "    debug max_states => _2;",
  "    debug depth => _3;",
  "    let mut _0: std::result::Result<usize, nfa::NfaBuildError>;",
  "    let mut _4: bool;",
  "    let mut _5: nfa::NfaBuildError;",
  "    let _6: usize;",
  "    let mut _7: &ast::ExprKind;",
  "    let mut _8: isize;",
  "    let _9: &std::vec::Vec<ast::Expr>;",
  "    let _10: &&std::vec::Vec<ast::Expr>;",
  "    let mut _11: bool;",
  "    let mut _12: std::ops::ControlFlow<std::result::Result<!, nfa::NfaBuildError>, usize>;",
  "    let mut _13: std::result::Result<usize, nfa::NfaBuildError>;",
  "    let _14: &[ast::Expr];",
  "    let mut _15: isize;",
  "    let _18: &std::vec::Vec<ast::Expr>;",
  "    let mut _19: std::ops::ControlFlow<std::result::Result<!, nfa::NfaBuildError>, usize>;",
  "    let mut _20: std::result::Result<usize, nfa::NfaBuildError>;",
  "    let _21: &[ast::Expr];",
  "    let mut _22: &std::vec::Vec<ast::Expr>;",
  "    let mut _23: isize;",
  "    let _26: &std::boxed::Box<ast::Expr>;",
  "    let _27: &usize;",
  "    let _28: &std::option::Option<usize>;",
  "    let mut _31: (usize, usize);",
  "    let mut _32: isize;",
  "    let mut _34: usize;",
  "    let mut _35: usize;",
  "    let mut _36: usize;",
  "    let mut _37: usize;",
  "    let mut _38: usize;",
  "    let mut _39: usize;",
  "    let mut _40: usize;",
  "    let mut _41: usize;",
  "    let mut _43: bool;",
  "    let mut _44: std::ops::ControlFlow<std::result::Result<!, nfa::NfaBuildError>, usize>;",
  "    let mut _45: std::result::Result<usize, nfa::NfaBuildError>;",
  "    let mut _46: &ast::Expr;",
  "    let mut _47: usize;",
  "    let mut _48: (usize, bool);",
  "    let mut _49: isize;",
  "    let mut _52: std::ops::ControlFlow<std::result::Result<!, nfa::NfaBuildError>, usize>;",
  "    let mut _53: std::result::Result<usize, nfa::NfaBuildError>;",
  "    let mut _54: std::option::Option<usize>;",
  "    let mut _55: std::option::Option<usize>;",
  "    let mut _56: std::option::Option<usize>;",
  "    let mut _57: usize;",
  "    let mut _58: {closure@src/nfa.rs:376:27: 376:35};",
  "    let mut _59: &usize;",
  "    let mut _60: nfa::NfaBuildError;",
  "    let mut _61: isize;",
  "    let mut _64: bool;",
  "    let mut _65: usize;",
  "    let mut _66: nfa::NfaBuildError;",
  "    let mut _67: usize;",
  "    let mut _68: &std::vec::Vec<ast::Expr>;",
  "    let mut _69: std::boxed::Box<ast::Expr>;",
  "    let mut _70: *const ast::Expr;",
  "    scope 1 {",
  "        debug count => _6;",
  "    }",
  "    scope 2 {",
  "        debug parts => _9;",
  "        debug parts => _10;",
  "        let _16: std::result::Result<!, nfa::NfaBuildError>;",
  "        let _17: usize;",
  "        scope 3 {",
  "            debug residual => _16;",
  "            scope 4 {",
  "            }",
  "        }",
  "        scope 5 {",
  "            debug val => _17;",
  "            scope 6 {",
  "            }",
  "        }",
  "    }",
  "    scope 7 {",
  "        debug parts => _18;",
  "        let _24: std::result::Result<!, nfa::NfaBuildError>;",
  "        let _25: usize;",
  "        scope 8 {",
  "            debug residual => _24;",
  "            scope 9 {",
  "            }",
  "        }",
  "        scope 10 {",
  "            debug val => _25;",
  "            scope 11 {",
  "            }",
  "        }",
  "    }",
  "    scope 12 {",
  "        debug expr => _26;",
  "        debug min => _27;",
  "        debug max => _28;",
  "        let _29: usize;",
  "        let _30: usize;",
  "        let _33: &usize;",
  "        scope 13 {",
  "            debug copies => _29;",
  "            debug joints => _30;",
  "            let _42: usize;",
  "            let _50: std::result::Result<!, nfa::NfaBuildError>;",
  "            let _51: usize;",
  "            let mut _71: *const ();",
  "            let mut _72: usize;",
  "            let mut _73: usize;",
  "            let mut _74: usize;",
  "            let mut _75: bool;",
  "            let mut _76: *const ();",
  "            let mut _77: usize;",
  "            let mut _78: bool;",
  "            let mut _79: bool;",
  "            let mut _80: bool;",
  "            scope 15 {",
  "                debug body => _42;",
  "                let _62: std::result::Result<!, nfa::NfaBuildError>;",
  "                let _63: usize;",
  "                scope 20 {",
  "                    debug residual => _62;",
  "                    scope 21 {",
  "                    }",
  "                }",
  "                scope 22 {",
  "                    debug val => _63;",
  "                    scope 23 {",
  "                    }",
  "                }",
  "            }",
  "            scope 16 {",
  "                debug residual => _50;",
  "                scope 17 {",
  "                }",
  "            }",
  "            scope 18 {",
  "                debug val => _51;",
  "                scope 19 {",
  "                }",
  "            }",
  "        }",
  "        scope 14 {",
  "            debug max => _33;",
  "        }",
  "    }",
  ""]

def countType : Nat → Option String
  | 2 => some "usize"
  | 3 => some "usize"
  | 6 => some "usize"
  | 8 => some "isize"
  | 15 => some "isize"
  | 17 => some "usize"
  | 23 => some "isize"
  | 25 => some "usize"
  | 29 => some "usize"
  | 30 => some "usize"
  | 32 => some "isize"
  | 34 => some "usize"
  | 35 => some "usize"
  | 36 => some "usize"
  | 37 => some "usize"
  | 38 => some "usize"
  | 39 => some "usize"
  | 40 => some "usize"
  | 41 => some "usize"
  | 42 => some "usize"
  | 47 => some "usize"
  | 49 => some "isize"
  | 51 => some "usize"
  | 57 => some "usize"
  | 61 => some "isize"
  | 63 => some "usize"
  | 65 => some "usize"
  | 67 => some "usize"
  | 72 => some "usize"
  | 73 => some "usize"
  | 74 => some "usize"
  | 77 => some "usize"
  | _ => none

def countCode : List Code :=
  [{ body := [(⟨4, []⟩, Rhs.op "Gt" [Arg.at ⟨3, []⟩, Arg.named "nfa::MAX_AST_DEPTH"])], last := End.switch (Arg.at ⟨4, []⟩) [(0, 2)] (some 1) },
   { body := [(⟨5, []⟩, Rhs.make "DepthLimit" []), (⟨0, []⟩, Rhs.make "Err" [Arg.at ⟨5, []⟩])], last := End.goto 46 },
   { body := [(⟨7, []⟩, Rhs.ref ⟨1, [Step.deref, Step.field 0]⟩), (⟨8, []⟩, Rhs.disc ⟨7, [Step.deref]⟩)], last := End.switch (Arg.at ⟨8, []⟩) [(3, 6), (4, 5), (5, 4)] (some 3) },
   { body := [(⟨6, []⟩, Rhs.use (Arg.nat 2))], last := End.goto 43 },
   { body := [(⟨26, []⟩, Rhs.ref ⟨7, [Step.deref, Step.variant "Repeat", Step.field 0]⟩), (⟨27, []⟩, Rhs.ref ⟨7, [Step.deref, Step.variant "Repeat", Step.field 1]⟩), (⟨28, []⟩, Rhs.ref ⟨7, [Step.deref, Step.variant "Repeat", Step.field 2]⟩), (⟨32, []⟩, Rhs.disc ⟨28, [Step.deref]⟩)], last := End.switch (Arg.at ⟨32, []⟩) [(0, 22), (1, 23)] (some 13) },
   { body := [(⟨18, []⟩, Rhs.ref ⟨7, [Step.deref, Step.variant "Alt", Step.field 0]⟩)], last := End.goto 16 },
   { body := [(⟨9, []⟩, Rhs.ref ⟨7, [Step.deref, Step.variant "Concat", Step.field 0]⟩), (⟨10, []⟩, Rhs.ref ⟨9, []⟩), (⟨68, []⟩, Rhs.use (Arg.at ⟨10, [Step.deref]⟩))], last := End.call ⟨11, []⟩ "Vec::<Expr>::is_empty" [Arg.at ⟨68, []⟩] 7 },
   { body := [], last := End.switch (Arg.at ⟨11, []⟩) [(0, 9)] (some 8) },
   { body := [(⟨18, []⟩, Rhs.ref ⟨7, [Step.deref, Step.variant "Concat", Step.field 0]⟩)], last := End.goto 16 },
   { body := [], last := End.call ⟨14, []⟩ "<Vec<Expr> as Deref>::deref" [Arg.at ⟨9, []⟩] 10 },
   { body := [], last := End.call ⟨13, []⟩ "sum_states" [Arg.nat 0, Arg.at ⟨14, []⟩, Arg.at ⟨2, []⟩, Arg.at ⟨3, []⟩] 11 },
   { body := [], last := End.call ⟨12, []⟩ "<Result<usize, NfaBuildError> as Try>::branch" [Arg.at ⟨13, []⟩] 12 },
   { body := [(⟨15, []⟩, Rhs.disc ⟨12, []⟩)], last := End.switch (Arg.at ⟨15, []⟩) [(0, 14), (1, 15)] (some 13) },
   { body := [], last := End.stop },
   { body := [(⟨17, []⟩, Rhs.use (Arg.at ⟨12, [Step.variant "Continue", Step.field 0]⟩)), (⟨6, []⟩, Rhs.use (Arg.at ⟨17, []⟩))], last := End.goto 43 },
   { body := [(⟨16, []⟩, Rhs.use (Arg.at ⟨12, [Step.variant "Break", Step.field 0]⟩))], last := End.call ⟨0, []⟩ "<Result<usize, NfaBuildError> as FromResidual<Result<!, NfaBuildError>>>::from_residual" [Arg.at ⟨16, []⟩] 46 },
   { body := [(⟨22, []⟩, Rhs.use (Arg.at ⟨18, []⟩))], last := End.call ⟨21, []⟩ "<Vec<Expr> as Deref>::deref" [Arg.at ⟨22, []⟩] 17 },
   { body := [], last := End.call ⟨20, []⟩ "sum_states" [Arg.nat 2, Arg.at ⟨21, []⟩, Arg.at ⟨2, []⟩, Arg.at ⟨3, []⟩] 18 },
   { body := [], last := End.call ⟨19, []⟩ "<Result<usize, NfaBuildError> as Try>::branch" [Arg.at ⟨20, []⟩] 19 },
   { body := [(⟨23, []⟩, Rhs.disc ⟨19, []⟩)], last := End.switch (Arg.at ⟨23, []⟩) [(0, 20), (1, 21)] (some 13) },
   { body := [(⟨25, []⟩, Rhs.use (Arg.at ⟨19, [Step.variant "Continue", Step.field 0]⟩)), (⟨6, []⟩, Rhs.use (Arg.at ⟨25, []⟩))], last := End.goto 43 },
   { body := [(⟨24, []⟩, Rhs.use (Arg.at ⟨19, [Step.variant "Break", Step.field 0]⟩))], last := End.call ⟨0, []⟩ "<Result<usize, NfaBuildError> as FromResidual<Result<!, NfaBuildError>>>::from_residual" [Arg.at ⟨24, []⟩] 46 },
   { body := [(⟨41, []⟩, Rhs.use (Arg.at ⟨27, [Step.deref]⟩))], last := End.call ⟨40, []⟩ "<usize as Ord>::max" [Arg.at ⟨41, []⟩, Arg.nat 1] 26 },
   { body := [(⟨33, []⟩, Rhs.ref ⟨28, [Step.deref, Step.variant "Some", Step.field 0]⟩), (⟨35, []⟩, Rhs.use (Arg.at ⟨27, [Step.deref]⟩)), (⟨36, []⟩, Rhs.use (Arg.at ⟨33, [Step.deref]⟩))], last := End.call ⟨34, []⟩ "<usize as Ord>::max" [Arg.at ⟨35, []⟩, Arg.at ⟨36, []⟩] 24 },
   { body := [(⟨38, []⟩, Rhs.use (Arg.at ⟨33, [Step.deref]⟩)), (⟨39, []⟩, Rhs.use (Arg.at ⟨27, [Step.deref]⟩))], last := End.call ⟨37, []⟩ "core::num::<impl usize>::saturating_sub" [Arg.at ⟨38, []⟩, Arg.at ⟨39, []⟩] 25 },
   { body := [(⟨31, []⟩, Rhs.make "" [Arg.at ⟨34, []⟩, Arg.at ⟨37, []⟩])], last := End.goto 27 },
   { body := [(⟨31, []⟩, Rhs.make "" [Arg.at ⟨40, []⟩, Arg.nat 1])], last := End.goto 27 },
   { body := [(⟨29, []⟩, Rhs.use (Arg.at ⟨31, [Step.field 0]⟩)), (⟨30, []⟩, Rhs.use (Arg.at ⟨31, [Step.field 1]⟩)), (⟨43, []⟩, Rhs.op "Eq" [Arg.at ⟨29, []⟩, Arg.nat 0])], last := End.switch (Arg.at ⟨43, []⟩) [(0, 29)] (some 28) },
   { body := [(⟨42, []⟩, Rhs.use (Arg.nat 0))], last := End.goto 35 },
   { body := [(⟨69, []⟩, Rhs.use (Arg.at ⟨26, [Step.deref]⟩)), (⟨70, []⟩, Rhs.cast (Cast.boxDeref "ast::Expr") (Arg.at ⟨69, [Step.field 0]⟩)), (⟨71, []⟩, Rhs.cast (Cast.erasePointer) (Arg.at ⟨70, []⟩)), (⟨72, []⟩, Rhs.cast (Cast.pointerAddress) (Arg.at ⟨71, []⟩)), (⟨73, []⟩, Rhs.wordOp "Sub" 64 (Arg.alignment "ast::Expr") (Arg.nat 1)), (⟨74, []⟩, Rhs.op "BitAnd" [Arg.at ⟨72, []⟩, Arg.at ⟨73, []⟩]), (⟨75, []⟩, Rhs.op "Eq" [Arg.at ⟨74, []⟩, Arg.nat 0])], last := End.check true (Arg.at ⟨75, []⟩) 47 },
   { body := [(⟨47, []⟩, Rhs.use (Arg.at ⟨48, [Step.field 0]⟩))], last := End.call ⟨45, []⟩ "count_states" [Arg.at ⟨46, []⟩, Arg.at ⟨2, []⟩, Arg.at ⟨47, []⟩] 31 },
   { body := [], last := End.call ⟨44, []⟩ "<Result<usize, NfaBuildError> as Try>::branch" [Arg.at ⟨45, []⟩] 32 },
   { body := [(⟨49, []⟩, Rhs.disc ⟨44, []⟩)], last := End.switch (Arg.at ⟨49, []⟩) [(0, 33), (1, 34)] (some 13) },
   { body := [(⟨51, []⟩, Rhs.use (Arg.at ⟨44, [Step.variant "Continue", Step.field 0]⟩)), (⟨42, []⟩, Rhs.use (Arg.at ⟨51, []⟩))], last := End.goto 35 },
   { body := [(⟨50, []⟩, Rhs.use (Arg.at ⟨44, [Step.variant "Break", Step.field 0]⟩))], last := End.call ⟨0, []⟩ "<Result<usize, NfaBuildError> as FromResidual<Result<!, NfaBuildError>>>::from_residual" [Arg.at ⟨50, []⟩] 46 },
   { body := [(⟨57, []⟩, Rhs.use (Arg.at ⟨42, []⟩))], last := End.call ⟨56, []⟩ "core::num::<impl usize>::checked_mul" [Arg.at ⟨57, []⟩, Arg.at ⟨29, []⟩] 36 },
   { body := [(⟨59, []⟩, Rhs.ref ⟨30, []⟩), (⟨58, []⟩, Rhs.make "{closure@src/nfa.rs:376:27: 376:35}" [Arg.at ⟨59, []⟩])], last := End.call ⟨55, []⟩ "std::option::Option::<usize>::and_then::<usize, {closure@src/nfa.rs:376:27: 376:35}>" [Arg.at ⟨56, []⟩, Arg.at ⟨58, []⟩] 37 },
   { body := [], last := End.call ⟨54, []⟩ "std::option::Option::<usize>::and_then::<usize, {closure@src/nfa.rs:377:27: 377:35}>" [Arg.at ⟨55, []⟩, Arg.named "ZeroSized: {closure@src/nfa.rs:377:27: 377:35}"] 38 },
   { body := [(⟨60, []⟩, Rhs.make "StateLimit" [])], last := End.call ⟨53, []⟩ "std::option::Option::<usize>::ok_or::<NfaBuildError>" [Arg.at ⟨54, []⟩, Arg.at ⟨60, []⟩] 39 },
   { body := [], last := End.call ⟨52, []⟩ "<Result<usize, NfaBuildError> as Try>::branch" [Arg.at ⟨53, []⟩] 40 },
   { body := [(⟨61, []⟩, Rhs.disc ⟨52, []⟩)], last := End.switch (Arg.at ⟨61, []⟩) [(0, 41), (1, 42)] (some 13) },
   { body := [(⟨63, []⟩, Rhs.use (Arg.at ⟨52, [Step.variant "Continue", Step.field 0]⟩)), (⟨6, []⟩, Rhs.use (Arg.at ⟨63, []⟩))], last := End.goto 43 },
   { body := [(⟨62, []⟩, Rhs.use (Arg.at ⟨52, [Step.variant "Break", Step.field 0]⟩))], last := End.call ⟨0, []⟩ "<Result<usize, NfaBuildError> as FromResidual<Result<!, NfaBuildError>>>::from_residual" [Arg.at ⟨62, []⟩] 46 },
   { body := [(⟨65, []⟩, Rhs.use (Arg.at ⟨6, []⟩)), (⟨64, []⟩, Rhs.op "Gt" [Arg.at ⟨65, []⟩, Arg.at ⟨2, []⟩])], last := End.switch (Arg.at ⟨64, []⟩) [(0, 45)] (some 44) },
   { body := [(⟨66, []⟩, Rhs.make "StateLimit" []), (⟨0, []⟩, Rhs.make "Err" [Arg.at ⟨66, []⟩])], last := End.goto 46 },
   { body := [(⟨67, []⟩, Rhs.use (Arg.at ⟨6, []⟩)), (⟨0, []⟩, Rhs.make "Ok" [Arg.at ⟨67, []⟩])], last := End.goto 46 },
   { body := [], last := End.ret },
   { body := [(⟨76, []⟩, Rhs.cast (Cast.erasePointer) (Arg.at ⟨70, []⟩)), (⟨77, []⟩, Rhs.cast (Cast.pointerAddress) (Arg.at ⟨76, []⟩)), (⟨78, []⟩, Rhs.op "Eq" [Arg.at ⟨77, []⟩, Arg.nat 0]), (⟨79, []⟩, Rhs.op "BitAnd" [Arg.at ⟨78, []⟩, Arg.bool true]), (⟨80, []⟩, Rhs.op "Not" [Arg.at ⟨79, []⟩])], last := End.check true (Arg.at ⟨80, []⟩) 48 },
   { body := [(⟨46, []⟩, Rhs.ref ⟨70, [Step.deref]⟩), (⟨48, []⟩, Rhs.wordOp "AddWithOverflow" 64 (Arg.at ⟨3, []⟩) (Arg.nat 1))], last := End.check false (Arg.at ⟨48, [Step.field 1]⟩) 30 }]
#guard decide (compileTyped countType countCapture.text = some countCode)
#guard countCode.length == 49
def countCheck (img : Array String) : Bool :=
  countCapture.check img && img.extract countCapture.first (countCapture.entry - 1) == countLayout &&
    decide (compileTyped countType countCapture.text = some countCode)
theorem count_admitted {img : Array String} (ok : countCheck img = true) :
    compileTyped countType countCapture.text = some countCode := by
  simp only [countCheck, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok.2

def addJointsCapture : Capture := ⟨78758, 78765,
  "fn count_states::{closure#0}(_1: {closure@src/nfa.rs:376:27: 376:35}, _2: usize) -> std::option::Option<usize> {",
  [(["_4 = no_retag copy (_1.0: &usize);", "_3 = copy (*_4);"],
    "_0 = core::num::<impl usize>::checked_add(copy _2, move _3) -> [return: bb1, unwind unreachable];"),
   ([],
    "return;")]⟩

def addJointsLayout : Array String := #[
  "    debug states => _2;",
  "    debug joints => (*(_1.0: &usize));",
  "    let mut _0: std::option::Option<usize>;",
  "    let mut _3: usize;",
  "    let mut _4: &usize;",
  ""]

def addJointsType : Nat → Option String
  | 2 => some "usize"
  | 3 => some "usize"
  | _ => none

def addJointsCode : List Code :=
  [{ body := [(⟨4, []⟩, Rhs.use (Arg.at ⟨1, [Step.field 0]⟩)), (⟨3, []⟩, Rhs.use (Arg.at ⟨4, [Step.deref]⟩))], last := End.call ⟨0, []⟩ "core::num::<impl usize>::checked_add" [Arg.at ⟨2, []⟩, Arg.at ⟨3, []⟩] 1 },
   { body := [], last := End.ret }]
#guard decide (compileTyped addJointsType addJointsCapture.text = some addJointsCode)
#guard addJointsCode.length == 2
def addJointsCheck (img : Array String) : Bool :=
  addJointsCapture.check img && img.extract addJointsCapture.first (addJointsCapture.entry - 1) == addJointsLayout &&
    decide (compileTyped addJointsType addJointsCapture.text = some addJointsCode)
theorem addJoints_admitted {img : Array String} (ok : addJointsCheck img = true) :
    compileTyped addJointsType addJointsCapture.text = some addJointsCode := by
  simp only [addJointsCheck, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok.2

def addPairCapture : Capture := ⟨78776, 78780,
  "fn count_states::{closure#1}(_1: {closure@src/nfa.rs:377:27: 377:35}, _2: usize) -> std::option::Option<usize> {",
  [([],
    "_0 = core::num::<impl usize>::checked_add(copy _2, const 2_usize) -> [return: bb1, unwind unreachable];"),
   ([],
    "return;")]⟩

def addPairLayout : Array String := #[
  "    debug states => _2;",
  "    let mut _0: std::option::Option<usize>;",
  ""]

def addPairType : Nat → Option String
  | 2 => some "usize"
  | _ => none

def addPairCode : List Code :=
  [{ body := [], last := End.call ⟨0, []⟩ "core::num::<impl usize>::checked_add" [Arg.at ⟨2, []⟩, Arg.nat 2] 1 },
   { body := [], last := End.ret }]
#guard decide (compileTyped addPairType addPairCapture.text = some addPairCode)
#guard addPairCode.length == 2
def addPairCheck (img : Array String) : Bool :=
  addPairCapture.check img && img.extract addPairCapture.first (addPairCapture.entry - 1) == addPairLayout &&
    decide (compileTyped addPairType addPairCapture.text = some addPairCode)
theorem addPair_admitted {img : Array String} (ok : addPairCheck img = true) :
    compileTyped addPairType addPairCapture.text = some addPairCode := by
  simp only [addPairCheck, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok.2

def sumCapture : Capture := ⟨78789, 78851,
  "fn sum_states(_1: usize, _2: &[Expr], _3: usize, _4: usize) -> Result<usize, NfaBuildError> {",
  [(["_5 = copy _1;"],
    "_6 = <&[Expr] as IntoIterator>::into_iter(copy _2) -> [return: bb1, unwind unreachable];"),
   (["_7 = move _6;"],
    "goto -> bb2;"),
   (["_9 = &mut _7;"],
    "_8 = <std::slice::Iter<'_, Expr> as Iterator>::next(copy _9) -> [return: bb3, unwind unreachable];"),
   (["_10 = discriminant(_8);"],
    "switchInt(move _10) -> [0: bb6, 1: bb5, otherwise: bb4];"),
   ([],
    "unreachable;"),
   (["_11 = copy ((_8 as Some).0: &ast::Expr);", "_15 = copy _5;", "_19 = AddWithOverflow(copy _4, const 1_usize);"],
    "assert(!move (_19.1: bool), \"attempt to compute `{} + {}`, which would overflow\", copy _4, const 1_usize) -> [success: bb7, unwind unreachable];"),
   (["_30 = copy _5;", "_0 = Result::<usize, NfaBuildError>::Ok(move _30);"],
    "goto -> bb18;"),
   (["_18 = move (_19.0: usize);"],
    "_17 = count_states(copy _11, copy _3, move _18) -> [return: bb8, unwind unreachable];"),
   ([],
    "_16 = <Result<usize, NfaBuildError> as Try>::branch(move _17) -> [return: bb9, unwind unreachable];"),
   (["_20 = discriminant(_16);"],
    "switchInt(move _20) -> [0: bb10, 1: bb11, otherwise: bb4];"),
   (["_22 = copy ((_16 as Continue).0: usize);"],
    "_14 = core::num::<impl usize>::checked_add(move _15, copy _22) -> [return: bb12, unwind unreachable];"),
   (["_21 = copy ((_16 as Break).0: std::result::Result<!, nfa::NfaBuildError>);"],
    "_0 = <Result<usize, NfaBuildError> as FromResidual<Result<!, NfaBuildError>>>::from_residual(copy _21) -> [return: bb18, unwind unreachable];"),
   (["_23 = NfaBuildError::StateLimit;"],
    "_13 = std::option::Option::<usize>::ok_or::<NfaBuildError>(move _14, move _23) -> [return: bb13, unwind unreachable];"),
   ([],
    "_12 = <Result<usize, NfaBuildError> as Try>::branch(move _13) -> [return: bb14, unwind unreachable];"),
   (["_24 = discriminant(_12);"],
    "switchInt(move _24) -> [0: bb15, 1: bb16, otherwise: bb4];"),
   (["_26 = copy ((_12 as Continue).0: usize);", "_5 = copy _26;", "_28 = copy _5;", "_27 = Gt(move _28, copy _3);"],
    "switchInt(move _27) -> [0: bb2, otherwise: bb17];"),
   (["_25 = copy ((_12 as Break).0: std::result::Result<!, nfa::NfaBuildError>);"],
    "_0 = <Result<usize, NfaBuildError> as FromResidual<Result<!, NfaBuildError>>>::from_residual(copy _25) -> [return: bb18, unwind unreachable];"),
   (["_29 = NfaBuildError::StateLimit;", "_0 = Result::<usize, NfaBuildError>::Err(move _29);"],
    "goto -> bb18;"),
   ([],
    "return;")]⟩

def sumLayout : Array String := #[
  "    debug own => _1;",
  "    debug parts => _2;",
  "    debug max_states => _3;",
  "    debug depth => _4;",
  "    let mut _0: std::result::Result<usize, nfa::NfaBuildError>;",
  "    let mut _5: usize;",
  "    let mut _6: std::slice::Iter<'_, ast::Expr>;",
  "    let mut _8: std::option::Option<&ast::Expr>;",
  "    let mut _9: &mut std::slice::Iter<'_, ast::Expr>;",
  "    let mut _10: isize;",
  "    let mut _12: std::ops::ControlFlow<std::result::Result<!, nfa::NfaBuildError>, usize>;",
  "    let mut _13: std::result::Result<usize, nfa::NfaBuildError>;",
  "    let mut _14: std::option::Option<usize>;",
  "    let mut _15: usize;",
  "    let mut _16: std::ops::ControlFlow<std::result::Result<!, nfa::NfaBuildError>, usize>;",
  "    let mut _17: std::result::Result<usize, nfa::NfaBuildError>;",
  "    let mut _18: usize;",
  "    let mut _19: (usize, bool);",
  "    let mut _20: isize;",
  "    let mut _23: nfa::NfaBuildError;",
  "    let mut _24: isize;",
  "    let mut _27: bool;",
  "    let mut _28: usize;",
  "    let mut _29: nfa::NfaBuildError;",
  "    let mut _30: usize;",
  "    scope 1 {",
  "        debug total => _5;",
  "        let mut _7: std::slice::Iter<'_, ast::Expr>;",
  "        scope 2 {",
  "            debug iter => _7;",
  "            let _11: &ast::Expr;",
  "            scope 3 {",
  "                debug part => _11;",
  "                let _21: std::result::Result<!, nfa::NfaBuildError>;",
  "                let _22: usize;",
  "                let _25: std::result::Result<!, nfa::NfaBuildError>;",
  "                let _26: usize;",
  "                scope 4 {",
  "                    debug residual => _21;",
  "                    scope 5 {",
  "                    }",
  "                }",
  "                scope 6 {",
  "                    debug val => _22;",
  "                    scope 7 {",
  "                    }",
  "                }",
  "                scope 8 {",
  "                    debug residual => _25;",
  "                    scope 9 {",
  "                    }",
  "                }",
  "                scope 10 {",
  "                    debug val => _26;",
  "                    scope 11 {",
  "                    }",
  "                }",
  "            }",
  "        }",
  "    }",
  ""]

def sumType : Nat → Option String
  | 1 => some "usize"
  | 3 => some "usize"
  | 4 => some "usize"
  | 5 => some "usize"
  | 10 => some "isize"
  | 15 => some "usize"
  | 18 => some "usize"
  | 20 => some "isize"
  | 22 => some "usize"
  | 24 => some "isize"
  | 26 => some "usize"
  | 28 => some "usize"
  | 30 => some "usize"
  | _ => none

def sumCode : List Code :=
  [{ body := [(⟨5, []⟩, Rhs.use (Arg.at ⟨1, []⟩))], last := End.call ⟨6, []⟩ "<&[Expr] as IntoIterator>::into_iter" [Arg.at ⟨2, []⟩] 1 },
   { body := [(⟨7, []⟩, Rhs.use (Arg.at ⟨6, []⟩))], last := End.goto 2 },
   { body := [(⟨9, []⟩, Rhs.ref ⟨7, []⟩)], last := End.call ⟨8, []⟩ "<std::slice::Iter<'_, Expr> as Iterator>::next" [Arg.at ⟨9, []⟩] 3 },
   { body := [(⟨10, []⟩, Rhs.disc ⟨8, []⟩)], last := End.switch (Arg.at ⟨10, []⟩) [(0, 6), (1, 5)] (some 4) },
   { body := [], last := End.stop },
   { body := [(⟨11, []⟩, Rhs.use (Arg.at ⟨8, [Step.variant "Some", Step.field 0]⟩)), (⟨15, []⟩, Rhs.use (Arg.at ⟨5, []⟩)), (⟨19, []⟩, Rhs.wordOp "AddWithOverflow" 64 (Arg.at ⟨4, []⟩) (Arg.nat 1))], last := End.check false (Arg.at ⟨19, [Step.field 1]⟩) 7 },
   { body := [(⟨30, []⟩, Rhs.use (Arg.at ⟨5, []⟩)), (⟨0, []⟩, Rhs.make "Ok" [Arg.at ⟨30, []⟩])], last := End.goto 18 },
   { body := [(⟨18, []⟩, Rhs.use (Arg.at ⟨19, [Step.field 0]⟩))], last := End.call ⟨17, []⟩ "count_states" [Arg.at ⟨11, []⟩, Arg.at ⟨3, []⟩, Arg.at ⟨18, []⟩] 8 },
   { body := [], last := End.call ⟨16, []⟩ "<Result<usize, NfaBuildError> as Try>::branch" [Arg.at ⟨17, []⟩] 9 },
   { body := [(⟨20, []⟩, Rhs.disc ⟨16, []⟩)], last := End.switch (Arg.at ⟨20, []⟩) [(0, 10), (1, 11)] (some 4) },
   { body := [(⟨22, []⟩, Rhs.use (Arg.at ⟨16, [Step.variant "Continue", Step.field 0]⟩))], last := End.call ⟨14, []⟩ "core::num::<impl usize>::checked_add" [Arg.at ⟨15, []⟩, Arg.at ⟨22, []⟩] 12 },
   { body := [(⟨21, []⟩, Rhs.use (Arg.at ⟨16, [Step.variant "Break", Step.field 0]⟩))], last := End.call ⟨0, []⟩ "<Result<usize, NfaBuildError> as FromResidual<Result<!, NfaBuildError>>>::from_residual" [Arg.at ⟨21, []⟩] 18 },
   { body := [(⟨23, []⟩, Rhs.make "StateLimit" [])], last := End.call ⟨13, []⟩ "std::option::Option::<usize>::ok_or::<NfaBuildError>" [Arg.at ⟨14, []⟩, Arg.at ⟨23, []⟩] 13 },
   { body := [], last := End.call ⟨12, []⟩ "<Result<usize, NfaBuildError> as Try>::branch" [Arg.at ⟨13, []⟩] 14 },
   { body := [(⟨24, []⟩, Rhs.disc ⟨12, []⟩)], last := End.switch (Arg.at ⟨24, []⟩) [(0, 15), (1, 16)] (some 4) },
   { body := [(⟨26, []⟩, Rhs.use (Arg.at ⟨12, [Step.variant "Continue", Step.field 0]⟩)), (⟨5, []⟩, Rhs.use (Arg.at ⟨26, []⟩)), (⟨28, []⟩, Rhs.use (Arg.at ⟨5, []⟩)), (⟨27, []⟩, Rhs.op "Gt" [Arg.at ⟨28, []⟩, Arg.at ⟨3, []⟩])], last := End.switch (Arg.at ⟨27, []⟩) [(0, 2)] (some 17) },
   { body := [(⟨25, []⟩, Rhs.use (Arg.at ⟨12, [Step.variant "Break", Step.field 0]⟩))], last := End.call ⟨0, []⟩ "<Result<usize, NfaBuildError> as FromResidual<Result<!, NfaBuildError>>>::from_residual" [Arg.at ⟨25, []⟩] 18 },
   { body := [(⟨29, []⟩, Rhs.make "StateLimit" []), (⟨0, []⟩, Rhs.make "Err" [Arg.at ⟨29, []⟩])], last := End.goto 18 },
   { body := [], last := End.ret }]
#guard decide (compileTyped sumType sumCapture.text = some sumCode)
#guard sumCode.length == 19
def sumCheck (img : Array String) : Bool :=
  sumCapture.check img && img.extract sumCapture.first (sumCapture.entry - 1) == sumLayout &&
    decide (compileTyped sumType sumCapture.text = some sumCode)
theorem sum_admitted {img : Array String} (ok : sumCheck img = true) :
    compileTyped sumType sumCapture.text = some sumCode := by
  simp only [sumCheck, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok.2

def check (img : Array String) : Bool := requiredCheck img && countCheck img && addJointsCheck img && addPairCheck img && sumCheck img

end RegexRel.OneReader.SizeRec
