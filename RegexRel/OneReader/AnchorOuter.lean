import RegexRel.OneReader.AnchorModel

namespace RegexRel.OneReader.AnchorReader
open LinkedBodies (Capture)
open RustAstAdapter (Expr Span)
open RustParserAnchors (nested validateAnchors checkPart)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def validateCapture : Capture := ⟨58181, 58233, "fn validate_anchors(_1: &Expr) -> Result<(), FrontendError> {", [
  (["_2 = &((*_1).0: ast::ExprKind);", "_3 = discriminant((*_2));"], "switchInt(move _3) -> [3: bb3, 6: bb2, 7: bb2, otherwise: bb1];"),
  ([], "_0 = reject_nested_anchor(copy _1) -> [return: bb25, unwind unreachable];"),
  (["_0 = Result::<(), FrontendError>::Ok(const ());"], "goto -> bb25;"),
  (["_4 = &(((*_2) as Concat).0: std::vec::Vec<ast::Expr>);"], "_8 = <Vec<Expr> as Deref>::deref(copy _4) -> [return: bb4, unwind unreachable];"),
  ([], "_7 = core::slice::<impl [Expr]>::iter(copy _8) -> [return: bb5, unwind unreachable];"),
  ([], "_6 = <std::slice::Iter<'_, Expr> as Iterator>::enumerate(move _7) -> [return: bb6, unwind unreachable];"),
  ([], "_5 = <Enumerate<std::slice::Iter<'_, Expr>> as IntoIterator>::into_iter(move _6) -> [return: bb7, unwind unreachable];"),
  (["_9 = move _5;"], "goto -> bb8;"),
  (["_11 = &mut _9;"], "_10 = <Enumerate<std::slice::Iter<'_, Expr>> as Iterator>::next(copy _11) -> [return: bb9, unwind unreachable];"),
  (["_12 = discriminant(_10);"], "switchInt(move _12) -> [0: bb12, 1: bb11, otherwise: bb10];"),
  ([], "unreachable;"),
  (["_13 = copy (((_10 as Some).0: (usize, &ast::Expr)).0: usize);", "_14 = copy (((_10 as Some).0: (usize, &ast::Expr)).1: &ast::Expr);", "_15 = &((*_14).0: ast::ExprKind);", "_16 = discriminant((*_15));"], "switchInt(move _16) -> [6: bb15, 7: bb14, otherwise: bb13];"),
  (["_0 = Result::<(), FrontendError>::Ok(const ());"], "goto -> bb25;"),
  ([], "_27 = reject_nested_anchor(copy _14) -> [return: bb22, unwind unreachable];"),
  (["_20 = AddWithOverflow(copy _13, const 1_usize);"], "assert(!move (_20.1: bool), \"attempt to compute `{} + {}`, which would overflow\", copy _13, const 1_usize) -> [success: bb17, unwind unreachable];"),
  (["_17 = Eq(copy _13, const 0_usize);"], "switchInt(move _17) -> [0: bb16, otherwise: bb8];"),
  (["_23 = copy ((*_14).1: ast::Span);"], "_22 = FrontendError::unsupported::<&str>(const \"'^' is only supported at the beginning of the whole regex\", move _23) -> [return: bb20, unwind unreachable];"),
  (["_19 = move (_20.0: usize);"], "_21 = Vec::<Expr>::len(copy _4) -> [return: bb18, unwind unreachable];"),
  (["_18 = Eq(move _19, move _21);"], "switchInt(move _18) -> [0: bb19, otherwise: bb8];"),
  (["_25 = copy ((*_14).1: ast::Span);"], "_24 = FrontendError::unsupported::<&str>(const \"'$' is only supported at the end of the whole regex\", move _25) -> [return: bb21, unwind unreachable];"),
  (["_0 = Result::<(), FrontendError>::Err(move _22);"], "goto -> bb25;"),
  (["_0 = Result::<(), FrontendError>::Err(move _24);"], "goto -> bb25;"),
  ([], "_26 = <Result<(), FrontendError> as Try>::branch(move _27) -> [return: bb23, unwind unreachable];"),
  (["_28 = discriminant(_26);"], "switchInt(move _28) -> [0: bb8, 1: bb24, otherwise: bb10];"),
  (["_29 = move ((_26 as Break).0: std::result::Result<!, parser::FrontendError>);"], "_0 = <Result<(), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _29) -> [return: bb25, unwind unreachable];"),
  ([], "return;")]⟩
def validateLayout : Array String := #[
  "    debug expr => _1;",
  "    let mut _0: std::result::Result<(), parser::FrontendError>;",
  "    let mut _2: &ast::ExprKind;",
  "    let mut _3: isize;",
  "    let _4: &std::vec::Vec<ast::Expr>;",
  "    let mut _5: std::iter::Enumerate<std::slice::Iter<'_, ast::Expr>>;",
  "    let mut _6: std::iter::Enumerate<std::slice::Iter<'_, ast::Expr>>;",
  "    let mut _7: std::slice::Iter<'_, ast::Expr>;",
  "    let _8: &[ast::Expr];",
  "    let mut _10: std::option::Option<(usize, &ast::Expr)>;",
  "    let mut _11: &mut std::iter::Enumerate<std::slice::Iter<'_, ast::Expr>>;",
  "    let mut _12: isize;",
  "    let mut _15: &ast::ExprKind;",
  "    let mut _16: isize;",
  "    let mut _17: bool;",
  "    let mut _18: bool;",
  "    let mut _19: usize;",
  "    let mut _20: (usize, bool);",
  "    let mut _21: usize;",
  "    let mut _22: parser::FrontendError;",
  "    let mut _23: ast::Span;",
  "    let mut _24: parser::FrontendError;",
  "    let mut _25: ast::Span;",
  "    let mut _26: std::ops::ControlFlow<std::result::Result<!, parser::FrontendError>>;",
  "    let mut _27: std::result::Result<(), parser::FrontendError>;",
  "    let mut _28: isize;",
  "    scope 1 {",
  "        debug parts => _4;",
  "        let mut _9: std::iter::Enumerate<std::slice::Iter<'_, ast::Expr>>;",
  "        scope 2 {",
  "            debug iter => _9;",
  "            let _13: usize;",
  "            let _14: &ast::Expr;",
  "            scope 3 {",
  "                debug index => _13;",
  "                debug part => _14;",
  "                let _29: std::result::Result<!, parser::FrontendError>;",
  "                scope 4 {",
  "                    debug residual => _29;",
  "                    scope 5 {",
  "                    }",
  "                }",
  "                scope 6 {",
  "                    debug val => const ();",
  "                    scope 7 {",
  "                    }",
  "                }",
  "            }",
  "        }",
  "    }",
  ""]

def validateTypes : Nat → Option String
  | 13 | 19 | 21 => some "usize"
  | _ => none
abbrev endIterName := "<Enumerate<std::slice::Iter<'_, Expr>> as Iterator>::next"
abbrev derefVecName := "<Vec<Expr> as Deref>::deref"
abbrev startIterName := "core::slice::<impl [Expr]>::iter"
abbrev enumerateName := "<std::slice::Iter<'_, Expr> as Iterator>::enumerate"
abbrev ownIterName := "<Enumerate<std::slice::Iter<'_, Expr>> as IntoIterator>::into_iter"
abbrev vecLenName := "Vec::<Expr>::len"
abbrev startMsg := "'^' is only supported at the beginning of the whole regex"
abbrev endMsg := "'$' is only supported at the end of the whole regex"

def validateCode : List Code :=
  [⟨[rf 2 1 [.deref,.field 0],disc 3 2 [.deref]],.switch (a 3) [(3,3),(6,2),(7,2)] (some 1)⟩,
   ⟨[],call 0 recurseName [a 1] 25⟩,
   ⟨[mk 0 "Ok" [.unit]],.goto 25⟩,
   ⟨[rf 4 2 [.deref,.variant "Concat",.field 0]],call 8 derefVecName [a 4] 4⟩,
   ⟨[],call 7 startIterName [a 8] 5⟩,
   ⟨[],call 6 enumerateName [a 7] 6⟩,
   ⟨[],call 5 ownIterName [a 6] 7⟩,
   ⟨[cp 9 5],.goto 8⟩,
   ⟨[rf 11 9],call 10 endIterName [a 11] 9⟩,
   ⟨[disc 12 10],.switch (a 12) [(0,12),(1,11)] (some 10)⟩,
   ⟨[],.stop⟩,
   ⟨[cp 13 10 [.variant "Some",.field 0,.field 0],
     cp 14 10 [.variant "Some",.field 0,.field 1],
     rf 15 14 [.deref,.field 0],disc 16 15 [.deref]],.switch (a 16) [(6,15),(7,14)] (some 13)⟩,
   ⟨[mk 0 "Ok" [.unit]],.goto 25⟩,
   ⟨[],call 27 recurseName [a 14] 22⟩,
   ⟨[(l 20,.wordOp "AddWithOverflow" 64 (a 13) (.nat 1))],.check false (a 20 [.field 1]) 17⟩,
   ⟨[(l 17,.op "Eq" [a 13,.nat 0])],.switch (a 17) [(0,16)] (some 8)⟩,
   ⟨[cp 23 14 [.deref,.field 1]],call 22 unsupportedName [.str startMsg,a 23] 20⟩,
   ⟨[cp 19 20 [.field 0]],call 21 vecLenName [a 4] 18⟩,
   ⟨[(l 18,.op "Eq" [a 19,a 21])],.switch (a 18) [(0,19)] (some 8)⟩,
   ⟨[cp 25 14 [.deref,.field 1]],call 24 unsupportedName [.str endMsg,a 25] 21⟩,
   ⟨[mk 0 "Err" [a 22]],.goto 25⟩,
   ⟨[mk 0 "Err" [a 24]],.goto 25⟩,
   ⟨[],call 26 branchName [a 27] 23⟩,
   ⟨[disc 28 26],.switch (a 28) [(0,8),(1,24)] (some 10)⟩,
   ⟨[cp 29 26 [.variant "Break",.field 0]],call 0 residualName [a 29] 25⟩,
   ⟨[],.ret⟩]

#guard decide (compileTyped validateTypes validateCapture.text = some validateCode)

def validateCheck (img : Array String) : Bool :=
  validateCapture.check img && img.extract validateCapture.first (validateCapture.entry-1) == validateLayout &&
  decide (compileTyped validateTypes validateCapture.text = some validateCode)

def enum (p : Val) (n : Nat) := Val.node "Enumerate" [p,.nat n]

def outerCall (img : Array String) (recurse : Val → Option Val) (name : String)
    (args : List Val) (s : Store) : Option (Val × Store) := do
  match name,args with
  | "<Vec<Expr> as Deref>::deref",[v@(.ref r p)] =>
    let .node "slice" _ ← sub (s r) p | none
    return (v,s)
  | "core::slice::<impl [Expr]>::iter",[v@(.ref r p)] =>
    let .node "slice" _ ← sub (s r) p | none
    return (iter v 0,s)
  | "<std::slice::Iter<'_, Expr> as Iterator>::enumerate",[.node "Iter" [v,.nat i]] =>
    return (enum v i,s)
  | "<Enumerate<std::slice::Iter<'_, Expr>> as IntoIterator>::into_iter",[v@(.node "Enumerate" [_ ,_])] =>
    return (v,s)
  | "<Enumerate<std::slice::Iter<'_, Expr>> as Iterator>::next",[.ref root path] =>
    let .node "Enumerate" [.ref r p,.nat idx] ← sub (s root) path | none
    let .node "slice" vals ← sub (s r) p | none
    if idx < vals.length then
      let t ← put (enum (.ref r p) (idx+1)) (s root) path
      return (.node "Some" [.node "" [.nat idx,.ref r (p++[idx])]],s.set root t)
    else return (.node "None" [],s)
  | "Vec::<Expr>::len",[.ref r p] =>
    let .node "slice" vals ← sub (s r) p | none
    return (.nat vals.length,s)
  | _,_ => baseCall img recurse name args s

def outerWorld (img : Array String) (recurse : Val → Option Val) : World :=
  { world img recurse with call := outerCall img recurse }

def runOuter (img : Array String) (blocks depth : Nat) (x : Expr) : Option Val :=
  if validateCheck img then
    (run (outerWorld img (execute img blocks depth)) validateCode blocks 0
      (frame (encoded x))).map (· 0)
  else none

end RegexRel.OneReader.AnchorReader
