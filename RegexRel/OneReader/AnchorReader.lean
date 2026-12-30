import RegexRel.OneReader.FrontendErrors
import RegexRel.RustParserAnchors

/-! The compiler's anchor checker is read by the shared interpreter.
Recursive calls use a fresh callee store carrying just the referenced tree.
The Box field stores an abstract pointer plus a logical backing value; frame
entry rebases the backing to that callee. No machine addresses are claimed. -/
namespace RegexRel.OneReader.AnchorReader
open LinkedBodies (Capture)
open RustAstAdapter (Expr Span)
open RustParserAnchors (AnchorError AnchorErrorKind)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def l (r : Nat) (p : List Step := []) : Loc := ⟨r,p⟩
def a (r : Nat) (p : List Step := []) : Arg := .at (l r p)
def cp (r src : Nat) (p : List Step := []) : Loc × Rhs := (l r,.use (a src p))
def rf (r src : Nat) (p : List Step := []) : Loc × Rhs := (l r,.ref (l src p))
def mk (r : Nat) (t : String) (args : List Arg := []) : Loc × Rhs := (l r,.make t args)
def disc (r src : Nat) (p : List Step := []) : Loc × Rhs := (l r,.disc (l src p))
def call (r : Nat) (n : String) (xs : List Arg) (k : Nat) : End := .call (l r) n xs k
abbrev unsupportedName := "FrontendError::unsupported::<&str>"
abbrev recurseName := "reject_nested_anchor"
abbrev iterName := "<&Vec<Expr> as IntoIterator>::into_iter"
abbrev nextName := "<std::slice::Iter<'_, Expr> as Iterator>::next"
abbrev branchName := "<Result<(), FrontendError> as Try>::branch"
abbrev residualName := "<Result<(), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual"
abbrev message := "anchors are only supported at the outer full-expression boundary"
def nestedCode : List Code :=
  [⟨[rf 2 1 [.deref,.field 0],disc 3 2 [.deref]],.switch (a 3) [(3,4),(4,3),(5,2),(6,5),(7,5)] (some 1)⟩,
   ⟨[mk 0 "Ok" [.unit]],.goto 17⟩,
   ⟨[rf 18 2 [.deref,.variant "Repeat",.field 0],cp 20 18 [.deref],
    (l 21,.cast (.boxDeref "ast::Expr") (a 20 [.field 0])),
    (l 22,.cast .erasePointer (a 21)),(l 23,.cast .pointerAddress (a 22)),
    (l 24,.wordOp "Sub" 64 (.alignment "ast::Expr") (.nat 1)),
    (l 25,.op "BitAnd" [a 23,a 24]),(l 26,.op "Eq" [a 25,.nat 0])],.check true (a 26) 18⟩,
   ⟨[rf 6 2 [.deref,.variant "Alt",.field 0]],.goto 7⟩,
   ⟨[rf 6 2 [.deref,.variant "Concat",.field 0]],.goto 7⟩,
   ⟨[cp 5 1 [.deref,.field 1]],call 4 unsupportedName [.str message,a 5] 6⟩,
   ⟨[mk 0 "Err" [a 4]],.goto 17⟩,
   ⟨[cp 8 6],call 7 iterName [a 8] 8⟩,
   ⟨[cp 9 7],.goto 9⟩,
   ⟨[rf 11 9],call 10 nextName [a 11] 10⟩,
   ⟨[disc 12 10],.switch (a 12) [(0,13),(1,12)] (some 11)⟩,
   ⟨[],.stop⟩,
   ⟨[cp 13 10 [.variant "Some",.field 0]],call 15 recurseName [a 13] 14⟩,
   ⟨[mk 0 "Ok" [.unit]],.goto 17⟩,
   ⟨[],call 14 branchName [a 15] 15⟩,
   ⟨[disc 16 14],.switch (a 16) [(0,9),(1,16)] (some 11)⟩,
   ⟨[cp 17 14 [.variant "Break",.field 0]],call 0 residualName [a 17] 17⟩,
   ⟨[],.ret⟩,
   ⟨[(l 27,.cast .erasePointer (a 21)),(l 28,.cast .pointerAddress (a 27)),
    (l 29,.op "Eq" [a 28,.nat 0]),(l 30,.op "BitAnd" [a 29,.bool true]),
    (l 31,.op "Not" [a 30])],.check true (a 31) 19⟩,
   ⟨[rf 19 21 [.deref]],call 0 recurseName [a 19] 17⟩]
def nestedCapture : Capture := ⟨58374, 58430, "fn reject_nested_anchor(_1: &Expr) -> Result<(), FrontendError> {", [
  (["_2 = &((*_1).0: ast::ExprKind);", "_3 = discriminant((*_2));"], "switchInt(move _3) -> [3: bb4, 4: bb3, 5: bb2, 6: bb5, 7: bb5, otherwise: bb1];"),
  (["_0 = Result::<(), FrontendError>::Ok(const ());"], "goto -> bb17;"),
  (["_18 = &(((*_2) as Repeat).0: std::boxed::Box<ast::Expr>);", "_20 = no_retag copy (*_18);", "_21 = copy (_20.0: std::ptr::Unique<ast::Expr>) as *const ast::Expr (BoxDerefTransmute);", "_22 = copy _21 as *const () (PtrToPtr);", "_23 = copy _22 as usize (Transmute);", "_24 = Sub(const <ast::Expr as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);", "_25 = BitAnd(copy _23, copy _24);", "_26 = Eq(copy _25, const 0_usize);"], "assert(copy _26, \"misaligned pointer dereference: address must be a multiple of {} but is {}\", const <ast::Expr as std::mem::SizedTypeProperties>::ALIGN, copy _23) -> [success: bb18, unwind unreachable];"),
  (["_6 = &(((*_2) as Alt).0: std::vec::Vec<ast::Expr>);"], "goto -> bb7;"),
  (["_6 = &(((*_2) as Concat).0: std::vec::Vec<ast::Expr>);"], "goto -> bb7;"),
  (["_5 = copy ((*_1).1: ast::Span);"], "_4 = FrontendError::unsupported::<&str>(const \"anchors are only supported at the outer full-expression boundary\", move _5) -> [return: bb6, unwind unreachable];"),
  (["_0 = Result::<(), FrontendError>::Err(move _4);"], "goto -> bb17;"),
  (["_8 = copy _6;"], "_7 = <&Vec<Expr> as IntoIterator>::into_iter(move _8) -> [return: bb8, unwind unreachable];"),
  (["_9 = move _7;"], "goto -> bb9;"),
  (["_11 = &mut _9;"], "_10 = <std::slice::Iter<'_, Expr> as Iterator>::next(copy _11) -> [return: bb10, unwind unreachable];"),
  (["_12 = discriminant(_10);"], "switchInt(move _12) -> [0: bb13, 1: bb12, otherwise: bb11];"),
  ([], "unreachable;"),
  (["_13 = copy ((_10 as Some).0: &ast::Expr);"], "_15 = reject_nested_anchor(copy _13) -> [return: bb14, unwind unreachable];"),
  (["_0 = Result::<(), FrontendError>::Ok(const ());"], "goto -> bb17;"),
  ([], "_14 = <Result<(), FrontendError> as Try>::branch(move _15) -> [return: bb15, unwind unreachable];"),
  (["_16 = discriminant(_14);"], "switchInt(move _16) -> [0: bb9, 1: bb16, otherwise: bb11];"),
  (["_17 = move ((_14 as Break).0: std::result::Result<!, parser::FrontendError>);"], "_0 = <Result<(), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _17) -> [return: bb17, unwind unreachable];"),
  ([], "return;"),
  (["_27 = copy _21 as *const () (PtrToPtr);", "_28 = copy _27 as usize (Transmute);", "_29 = Eq(copy _28, const 0_usize);", "_30 = BitAnd(copy _29, const true);", "_31 = Not(copy _30);"], "assert(copy _31, \"null reference produced\") -> [success: bb19, unwind unreachable];"),
  (["_19 = &(*_21);"], "_0 = reject_nested_anchor(move _19) -> [return: bb17, unwind unreachable];")]⟩
def nestedLayout : Array String := #[
  "    debug expr => _1;",
  "    let mut _0: std::result::Result<(), parser::FrontendError>;",
  "    let mut _2: &ast::ExprKind;",
  "    let mut _3: isize;",
  "    let mut _4: parser::FrontendError;",
  "    let mut _5: ast::Span;",
  "    let _6: &std::vec::Vec<ast::Expr>;",
  "    let mut _7: std::slice::Iter<'_, ast::Expr>;",
  "    let mut _8: &std::vec::Vec<ast::Expr>;",
  "    let mut _10: std::option::Option<&ast::Expr>;",
  "    let mut _11: &mut std::slice::Iter<'_, ast::Expr>;",
  "    let mut _12: isize;",
  "    let mut _14: std::ops::ControlFlow<std::result::Result<!, parser::FrontendError>>;",
  "    let mut _15: std::result::Result<(), parser::FrontendError>;",
  "    let mut _16: isize;",
  "    let _18: &std::boxed::Box<ast::Expr>;",
  "    let mut _19: &ast::Expr;",
  "    let mut _20: std::boxed::Box<ast::Expr>;",
  "    let mut _21: *const ast::Expr;",
  "    scope 1 {",
  "        debug parts => _6;",
  "        let mut _9: std::slice::Iter<'_, ast::Expr>;",
  "        scope 2 {",
  "            debug iter => _9;",
  "            let _13: &ast::Expr;",
  "            scope 3 {",
  "                debug part => _13;",
  "                let _17: std::result::Result<!, parser::FrontendError>;",
  "                scope 4 {",
  "                    debug residual => _17;",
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
  "    scope 8 {",
  "        debug expr => _18;",
  "        let mut _22: *const ();",
  "        let mut _23: usize;",
  "        let mut _24: usize;",
  "        let mut _25: usize;",
  "        let mut _26: bool;",
  "        let mut _27: *const ();",
  "        let mut _28: usize;",
  "        let mut _29: bool;",
  "        let mut _30: bool;",
  "        let mut _31: bool;",
  "    }",
  ""]
def nestedTypes : Nat → Option String
  | 13 => some "&ast::Expr"
  | 23 => some "usize"
  | 24 => some "usize"
  | 28 => some "usize"
  | _ => none
def nestedCheck (img : Array String) : Bool := nestedCapture.check img && img.extract nestedCapture.first (nestedCapture.entry-1) == nestedLayout && decide (compileTyped nestedTypes nestedCapture.text = some nestedCode)

#guard decide (compileTyped nestedTypes nestedCapture.text = some nestedCode)

def spanVal (s : Span) := FrontendErrors.span s.start s.stop

/-- The read-only projection keeps constructor and span. Leaf payloads which
are never inspected are erased. Box backing is separate from its pointer. -/
def encoded : Expr → Val
  | .empty s => .node "Expr" [.node "Empty" [],spanVal s]
  | .literal _ s => .node "Expr" [.node "Literal" [],spanVal s]
  | .charSet _ s => .node "Expr" [.node "CharSet" [],spanVal s]
  | .anchorStart s => .node "Expr" [.node "AnchorStart" [],spanVal s]
  | .anchorEnd s => .node "Expr" [.node "AnchorEnd" [],spanVal s]
  | .concat xs s => .node "Expr" [.node "Concat" [.node "slice" (xs.map encoded)],spanVal s]
  | .alt xs s => .node "Expr" [.node "Alt" [.node "slice" (xs.map encoded)],spanVal s]
  | .repeat x lo hi s => .node "Expr" [.node "Repeat"
      [.node "Box" [.boxPointer "ast::Expr" 8 40 [0,0,1],encoded x],.nat lo,
        match hi with | none => .node "None" [] | some h => .node "Some" [.nat h]],spanVal s]

def frame (v : Val) : Store :=
  (show Store from fun _ => Val.released) |>.set 1 (.ref 40 []) |>.set 40 v

def okay : Val := .node "Ok" [.node "()" []]
def failure (msg : String) (sp : Span) : Val :=
  .node "Err" [FrontendErrors.error (.node "Unsupported" []) msg sp.start sp.stop FrontendErrors.absent]

def readResult (e : Option AnchorError) : Val :=
  match e with
  | none => okay
  | some a => failure (match a.kind with
      | .nested => message
      | .start => "'^' is only supported at the beginning of the whole regex"
      | .finish => "'$' is only supported at the end of the whole regex") a.span

def iter (p : Val) (n : Nat) := Val.node "Iter" [p,.nat n]

def baseCall (img : Array String) (recurse : Val → Option Val) (name : String)
    (args : List Val) (s : Store) : Option (Val × Store) := do
  match name,args with
  | "reject_nested_anchor", [.ref r p] =>
    return (← recurse (← sub (s r) p),s)
  | "FrontendError::unsupported::<&str>",[.str msg,sp] =>
    return (← FrontendErrors.unsupported img msg sp,s)
  | "<&Vec<Expr> as IntoIterator>::into_iter",[v@(.ref r p)] =>
    let .node "slice" _ ← sub (s r) p | none
    return (iter v 0,s)
  | "<std::slice::Iter<'_, Expr> as Iterator>::next",[.ref r p] =>
    let .node "Iter" [.ref root path,.nat index] ← sub (s r) p | none
    let .node "slice" vals ← sub (s root) path | none
    if index < vals.length then
      let t ← put (iter (.ref root path) (index+1)) (s r) p
      return (.node "Some" [.ref root (path++[index])],s.set r t)
    else return (.node "None" [],s)
  | "<Result<(), FrontendError> as Try>::branch",[.node "Ok" [v]] => return (.node "Continue" [v],s)
  | "<Result<(), FrontendError> as Try>::branch",[v@(.node "Err" [_])] => return (.node "Break" [v],s)
  | "<Result<(), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual",[v@(.node "Err" [_])] => return (v,s)
  | _,_ => none

def world (img : Array String) (recurse : Val → Option Val) : World where
  tagNumber := fun name => match name with
    | "Literal" | "Some" | "Break" | "Err" => 1
    | "CharSet" => 2
    | "Concat" => 3 | "Alt" => 4 | "Repeat" => 5
    | "AnchorStart" => 6 | "AnchorEnd" => 7
    | _ => 0
  const := fun name => if name = layoutName "ast::Expr" "ALIGN" then some (.nat 8) else none
  call := baseCall img recurse

/-- Two independent fuel bounds. The depth always decreases at a first-party
recursive call. Block fuel is the budget for each caller. -/
def execute (img : Array String) (blocks : Nat) : Nat → Val → Option Val
  | 0,_ => none
  | n+1,v =>
    if nestedCheck img then
      (run (world img (execute img blocks n)) nestedCode blocks 0 (frame v)).map (· 0)
    else none

end RegexRel.OneReader.AnchorReader
