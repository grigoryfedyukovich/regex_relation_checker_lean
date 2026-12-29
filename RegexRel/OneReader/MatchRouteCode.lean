import RegexRel.OneReader.LinkedBodies
import RegexRel.OneReader.Promotions

namespace RegexRel.OneReader.MatchRoute
open LinkedBodies (Capture)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
def entryText : List (List String × String) := [(["_5 = const analysis::analyze_match::promoted[0];",
   "_4 = copy _5 as &dyn analysis::RelationBackend (PointerCoercion(Unsize, Implicit));"],
  "_0 = analyze_match_with_backend(copy _1, copy _2, copy _3, move _4) -> [return: bb1, unwind unreachable];"),
 ([], "return;")]

def entryCode: List Code := [{ body := [({ base := 5, path := [] }, Rhs.use (Arg.named "analysis::analyze_match::promoted[0]")), ({ base := 4, path := [] }, Rhs.cast (Cast.unsize "analysis::RelationBackend") (Arg.at { base := 5, path := [] }))], last := End.call { base := 0, path := [] } "analyze_match_with_backend" [Arg.at { base := 1, path := [] }, Arg.at { base := 2, path := [] }, Arg.at { base := 3, path := [] }, Arg.at { base := 4, path := [] }] 1 },
  { body := [], last := End.ret }]
def entryCapture : Capture := ⟨14890, 14898, "fn analyze_match(_1: &str, _2: &str, _3: &Config) -> Result<report::Report, AnalyzeError> {", entryText⟩

def coreText : List (List String × String) := [([], "_5 = Instant::now() -> [return: bb1, unwind unreachable];"),
 ([], "_7 = parse(copy _1, copy _3) -> [return: bb2, unwind unreachable];"),
 (["_8 = discriminant(_7);"], "switchInt(move _8) -> [0: bb5, 1: bb4, otherwise: bb3];"),
 ([], "unreachable;"),
 (["_11 = &((_7 as Err).0: parser::FrontendError);", "_13 = &((*_11).0: parser::FrontendErrorKind);",
   "_14 = const analysis::analyze_match_with_backend::promoted[0];"],
  "_12 = <FrontendErrorKind as PartialEq>::eq(move _13, move _14) -> [return: bb6, unwind unreachable];"),
 (["_9 = move ((_7 as Ok).0: ast::Expr);", "_6 = move _9;", "_23 = &_5;"],
  "_22 = Instant::elapsed(move _23) -> [return: bb12, unwind unreachable];"),
 ([], "switchInt(move _12) -> [0: bb8, otherwise: bb7];"),
 (["_10 = move ((_7 as Err).0: parser::FrontendError);", "_16 = Query::Match;", "_17 = const \"regex\";", "_19 = &_5;"],
  "_18 = Instant::elapsed(move _19) -> [return: bb9, unwind unreachable];"),
 (["_20 = move ((_7 as Err).0: parser::FrontendError);"],
  "_21 = <FrontendError as Into<AnalyzeError>>::into(copy _20) -> [return: bb11, unwind unreachable];"),
 ([],
  "_15 = unsupported_report(move _16, move _17, copy _10, copy _3, move _18, copy _4) -> [return: bb10, unwind unreachable];"),
 (["_0 = Result::<report::Report, AnalyzeError>::Ok(move _15);"], "goto -> bb34;"),
 (["_0 = Result::<report::Report, AnalyzeError>::Err(move _21);"], "goto -> bb34;"),
 (["_25 = &_6;", "_26 = copy ((*_3).1: usize);"],
  "_24 = required_states(copy _25, move _26) -> [return: bb13, unwind unreachable];"),
 (["_27 = discriminant(_24);"], "switchInt(move _27) -> [0: bb15, 1: bb14, otherwise: bb3];"),
 (["_29 = copy ((_24 as Err).0: nfa::NfaBuildError);", "_31 = Query::Match;", "_32 = const \"regex\";",
   "_34 = std::option::Option::<usize>::None;", "_33 = (const 0_usize, move _34);",
   "_35 = (copy _22, const std::time::Duration::ZERO);"],
  "_30 = build_refusal_report(move _31, move _32, copy _29, move _33, copy _3, move _35, copy _4) -> [return: bb16, unwind unreachable];"),
 (["_28 = copy ((_24 as Ok).0: usize);"], "_36 = Instant::now() -> [return: bb17, unwind unreachable];"),
 (["_0 = Result::<report::Report, AnalyzeError>::Ok(move _30);"], "goto -> bb33;"),
 (["_38 = &_6;"], "_37 = Nfa::from_expr(copy _38) -> [return: bb18, unwind unreachable];"),
 (["_40 = &_36;"], "_39 = Instant::elapsed(move _40) -> [return: bb19, unwind unreachable];"),
 ([], "_49 = remaining_budget(copy _3, copy _39) -> [return: bb21, unwind unreachable];"),
 (["_0 = Result::<report::Report, AnalyzeError>::Ok(move _41);"], "goto -> bb32;"),
 (["_50 = discriminant(_49);"], "switchInt(move _50) -> [1: bb22, 0: bb23, otherwise: bb3];"),
 (["_48 = move ((_49 as Some).0: config::Config);", "_52 = &_6;", "_53 = &_37;", "_54 = &_48;"],
  "_51 = <dyn RelationBackend as RelationBackend>::match_input(copy _4, copy _52, copy _53, copy _2, copy _54) -> [return: bb24, unwind unreachable];"),
 (["_42 = Query::Match;", "_43 = const \"regex\";", "_44 = NfaBuildError::Timeout;",
   "_46 = std::option::Option::<usize>::None;", "_45 = (copy _28, move _46);", "_47 = (copy _22, copy _39);"],
  "_41 = build_refusal_report(move _42, move _43, move _44, move _45, copy _3, move _47, copy _4) -> [return: bb20, unwind unreachable];"),
 (["_56 = &_37;"],
  "_55 = report_from_match_outcome(copy _56, copy _2, copy _51, copy _3, copy _22, copy _39, copy _4) -> [return: bb25, unwind unreachable];"),
 (["_59 = &mut _55;", "_60 = &_37;"],
  "_58 = validate_match_witness(copy _59, copy _60, copy _2) -> [return: bb26, unwind unreachable];"),
 ([], "_57 = <Result<(), AnalyzeError> as Try>::branch(move _58) -> [return: bb27, unwind unreachable];"),
 (["_61 = discriminant(_57);"], "switchInt(move _61) -> [0: bb28, 1: bb29, otherwise: bb3];"),
 (["_63 = move _55;", "_0 = Result::<report::Report, AnalyzeError>::Ok(move _63);"],
  "drop(_37) -> [return: bb31, unwind unreachable];"),
 (["_62 = move ((_57 as Break).0: std::result::Result<!, analysis::AnalyzeError>);"],
  "_0 = <Result<report::Report, AnalyzeError> as FromResidual<Result<!, AnalyzeError>>>::from_residual(copy _62) -> [return: bb30, unwind unreachable];"),
 ([], "drop(_55) -> [return: bb32, unwind unreachable];"),
 ([], "drop(_6) -> [return: bb34, unwind unreachable];"),
 ([], "drop(_37) -> [return: bb33, unwind unreachable];"),
 ([], "drop(_6) -> [return: bb34, unwind unreachable];"),
 ([], "return;")]

def coreCode: List Code := [{ body := [], last := End.call { base := 5, path := [] } "Instant::now" [] 1 },
  { body := [], last := End.call { base := 7, path := [] } "parse" [Arg.at { base := 1, path := [] }, Arg.at { base := 3, path := [] }] 2 },
  { body := [({ base := 8, path := [] }, Rhs.disc { base := 7, path := [] })], last := End.switch (Arg.at { base := 8, path := [] }) [(0, 5), (1, 4)] (some 3) },
  { body := [], last := End.stop },
  { body := [({ base := 11, path := [] }, Rhs.ref { base := 7, path := [Step.variant "Err", Step.field 0] }), ({ base := 13, path := [] }, Rhs.ref { base := 11, path := [Step.deref, Step.field 0] }), ({ base := 14, path := [] }, Rhs.use (Arg.named "analysis::analyze_match_with_backend::promoted[0]"))], last := End.call { base := 12, path := [] } "<FrontendErrorKind as PartialEq>::eq" [Arg.at { base := 13, path := [] }, Arg.at { base := 14, path := [] }] 6 },
  { body := [({ base := 9, path := [] }, Rhs.use (Arg.at { base := 7, path := [Step.variant "Ok", Step.field 0] })), ({ base := 6, path := [] }, Rhs.use (Arg.at { base := 9, path := [] })), ({ base := 23, path := [] }, Rhs.ref { base := 5, path := [] })], last := End.call { base := 22, path := [] } "Instant::elapsed" [Arg.at { base := 23, path := [] }] 12 },
  { body := [], last := End.switch (Arg.at { base := 12, path := [] }) [(0, 8)] (some 7) },
  { body := [({ base := 10, path := [] }, Rhs.use (Arg.at { base := 7, path := [Step.variant "Err", Step.field 0] })), ({ base := 16, path := [] }, Rhs.make "Match" []), ({ base := 17, path := [] }, Rhs.use (Arg.str "regex")), ({ base := 19, path := [] }, Rhs.ref { base := 5, path := [] })], last := End.call { base := 18, path := [] } "Instant::elapsed" [Arg.at { base := 19, path := [] }] 9 },
  { body := [({ base := 20, path := [] }, Rhs.use (Arg.at { base := 7, path := [Step.variant "Err", Step.field 0] }))], last := End.call { base := 21, path := [] } "<FrontendError as Into<AnalyzeError>>::into" [Arg.at { base := 20, path := [] }] 11 },
  { body := [], last := End.call { base := 15, path := [] } "unsupported_report" [Arg.at { base := 16, path := [] }, Arg.at { base := 17, path := [] }, Arg.at { base := 10, path := [] }, Arg.at { base := 3, path := [] }, Arg.at { base := 18, path := [] }, Arg.at { base := 4, path := [] }] 10 },
  { body := [({ base := 0, path := [] }, Rhs.make "Ok" [Arg.at { base := 15, path := [] }])], last := End.goto 34 },
  { body := [({ base := 0, path := [] }, Rhs.make "Err" [Arg.at { base := 21, path := [] }])], last := End.goto 34 },
  { body := [({ base := 25, path := [] }, Rhs.ref { base := 6, path := [] }), ({ base := 26, path := [] }, Rhs.use (Arg.at { base := 3, path := [Step.deref, Step.field 1] }))], last := End.call { base := 24, path := [] } "required_states" [Arg.at { base := 25, path := [] }, Arg.at { base := 26, path := [] }] 13 },
  { body := [({ base := 27, path := [] }, Rhs.disc { base := 24, path := [] })], last := End.switch (Arg.at { base := 27, path := [] }) [(0, 15), (1, 14)] (some 3) },
  { body := [({ base := 29, path := [] }, Rhs.use (Arg.at { base := 24, path := [Step.variant "Err", Step.field 0] })), ({ base := 31, path := [] }, Rhs.make "Match" []), ({ base := 32, path := [] }, Rhs.use (Arg.str "regex")), ({ base := 34, path := [] }, Rhs.make "None" []), ({ base := 33, path := [] }, Rhs.make "" [Arg.nat 0, Arg.at { base := 34, path := [] }]), ({ base := 35, path := [] }, Rhs.make "" [Arg.at { base := 22, path := [] }, Arg.named "std::time::Duration::ZERO"])], last := End.call { base := 30, path := [] } "build_refusal_report" [Arg.at { base := 31, path := [] }, Arg.at { base := 32, path := [] }, Arg.at { base := 29, path := [] }, Arg.at { base := 33, path := [] }, Arg.at { base := 3, path := [] }, Arg.at { base := 35, path := [] }, Arg.at { base := 4, path := [] }] 16 },
  { body := [({ base := 28, path := [] }, Rhs.use (Arg.at { base := 24, path := [Step.variant "Ok", Step.field 0] }))], last := End.call { base := 36, path := [] } "Instant::now" [] 17 },
  { body := [({ base := 0, path := [] }, Rhs.make "Ok" [Arg.at { base := 30, path := [] }])], last := End.goto 33 },
  { body := [({ base := 38, path := [] }, Rhs.ref { base := 6, path := [] })], last := End.call { base := 37, path := [] } "Nfa::from_expr" [Arg.at { base := 38, path := [] }] 18 },
  { body := [({ base := 40, path := [] }, Rhs.ref { base := 36, path := [] })], last := End.call { base := 39, path := [] } "Instant::elapsed" [Arg.at { base := 40, path := [] }] 19 },
  { body := [], last := End.call { base := 49, path := [] } "remaining_budget" [Arg.at { base := 3, path := [] }, Arg.at { base := 39, path := [] }] 21 },
  { body := [({ base := 0, path := [] }, Rhs.make "Ok" [Arg.at { base := 41, path := [] }])], last := End.goto 32 },
  { body := [({ base := 50, path := [] }, Rhs.disc { base := 49, path := [] })], last := End.switch (Arg.at { base := 50, path := [] }) [(1, 22), (0, 23)] (some 3) },
  { body := [({ base := 48, path := [] }, Rhs.use (Arg.at { base := 49, path := [Step.variant "Some", Step.field 0] })), ({ base := 52, path := [] }, Rhs.ref { base := 6, path := [] }), ({ base := 53, path := [] }, Rhs.ref { base := 37, path := [] }), ({ base := 54, path := [] }, Rhs.ref { base := 48, path := [] })], last := End.call { base := 51, path := [] } "<dyn RelationBackend as RelationBackend>::match_input" [Arg.at { base := 4, path := [] }, Arg.at { base := 52, path := [] }, Arg.at { base := 53, path := [] }, Arg.at { base := 2, path := [] }, Arg.at { base := 54, path := [] }] 24 },
  { body := [({ base := 42, path := [] }, Rhs.make "Match" []), ({ base := 43, path := [] }, Rhs.use (Arg.str "regex")), ({ base := 44, path := [] }, Rhs.make "Timeout" []), ({ base := 46, path := [] }, Rhs.make "None" []), ({ base := 45, path := [] }, Rhs.make "" [Arg.at { base := 28, path := [] }, Arg.at { base := 46, path := [] }]), ({ base := 47, path := [] }, Rhs.make "" [Arg.at { base := 22, path := [] }, Arg.at { base := 39, path := [] }])], last := End.call { base := 41, path := [] } "build_refusal_report" [Arg.at { base := 42, path := [] }, Arg.at { base := 43, path := [] }, Arg.at { base := 44, path := [] }, Arg.at { base := 45, path := [] }, Arg.at { base := 3, path := [] }, Arg.at { base := 47, path := [] }, Arg.at { base := 4, path := [] }] 20 },
  { body := [({ base := 56, path := [] }, Rhs.ref { base := 37, path := [] })], last := End.call { base := 55, path := [] } "report_from_match_outcome" [Arg.at { base := 56, path := [] }, Arg.at { base := 2, path := [] }, Arg.at { base := 51, path := [] }, Arg.at { base := 3, path := [] }, Arg.at { base := 22, path := [] }, Arg.at { base := 39, path := [] }, Arg.at { base := 4, path := [] }] 25 },
  { body := [({ base := 59, path := [] }, Rhs.ref { base := 55, path := [] }), ({ base := 60, path := [] }, Rhs.ref { base := 37, path := [] })], last := End.call { base := 58, path := [] } "validate_match_witness" [Arg.at { base := 59, path := [] }, Arg.at { base := 60, path := [] }, Arg.at { base := 2, path := [] }] 26 },
  { body := [], last := End.call { base := 57, path := [] } "<Result<(), AnalyzeError> as Try>::branch" [Arg.at { base := 58, path := [] }] 27 },
  { body := [({ base := 61, path := [] }, Rhs.disc { base := 57, path := [] })], last := End.switch (Arg.at { base := 61, path := [] }) [(0, 28), (1, 29)] (some 3) },
  { body := [({ base := 63, path := [] }, Rhs.use (Arg.at { base := 55, path := [] })), ({ base := 0, path := [] }, Rhs.make "Ok" [Arg.at { base := 63, path := [] }])], last := End.drop { base := 37, path := [] } 31 },
  { body := [({ base := 62, path := [] }, Rhs.use (Arg.at { base := 57, path := [Step.variant "Break", Step.field 0] }))], last := End.call { base := 0, path := [] } "<Result<report::Report, AnalyzeError> as FromResidual<Result<!, AnalyzeError>>>::from_residual" [Arg.at { base := 62, path := [] }] 30 },
  { body := [], last := End.drop { base := 55, path := [] } 32 },
  { body := [], last := End.drop { base := 6, path := [] } 34 },
  { body := [], last := End.drop { base := 37, path := [] } 33 },
  { body := [], last := End.drop { base := 6, path := [] } 34 },
  { body := [], last := End.ret }]
def coreCapture : Capture := ⟨75947, 76069, "fn analyze_match_with_backend(_1: &str, _2: &str, _3: &Config, _4: &dyn RelationBackend) -> Result<report::Report, AnalyzeError> {", coreText⟩


/-- Calls that still have independent proof obligations. Each callback receives
the values supplied at the actual call site. Clock samples describe one trace. -/
structure Calls where
  parse : Val → Val → Except (String × Val) Val
  unsupported : Val → Val → Val → Val → Val → Val → Val
  into : Val → Val
  required : Val → Nat → Except Val Nat
  refusal : Val → Val → Val → Val → Val → Val → Val → Val
  build : Val → Val
  remaining : Val → Val → Option Val
  backend : Val → Val → Val → Val → Val → Val
  makeReport : Val → Val → Val → Val → Val → Val → Val → Val
  validate : Val → Val → Val → Except Val Unit × Val
  parseTime : Val
  buildTime : Val

def err (kind : String) (payload : Val) : Val := .node "FrontendError" [.node kind [],payload]
def packParse : Except (String × Val) Val → Val
  | .ok e => .node "Ok" [e]
  | .error (k,d) => .node "Err" [err k d]
def packRequired : Except Val Nat → Val
  | .ok n => .node "Ok" [.nat n]
  | .error e => .node "Err" [e]
def packRemaining : Option Val → Val
  | some c => .node "Some" [c]
  | none => .node "None" []
def packCheck : Except Val Unit → Val
  | .ok _ => .node "Ok" [.node "()" []]
  | .error e => .node "Err" [e]
def record (log : Val) (k : Nat) (v : Val) : Val := .node "drop" [.nat k,v,log]

def world (e : Calls) : World where
  tagNumber t := if t == "Err" || t == "Some" || t == "Break" then 1 else 0
  const n := match n with
    | "analysis::analyze_match_with_backend::promoted[0]" => some (.ref 72 [])
    | "std::time::Duration::ZERO" => some (.nat 0)
    | _ => none
  call name args s :=
    match name, args with
    | "Instant::now", [] => some (.node "Instant" [],s)
    | "Instant::elapsed", [.ref 5 []] => some (e.parseTime,s)
    | "Instant::elapsed", [.ref 36 []] => some (e.buildTime,s)
    | "parse", [a,.ref 70 []] => some (packParse (e.parse a (s 70)),s)
    | "<FrontendErrorKind as PartialEq>::eq", [.ref 7 [0,0],.ref 72 []] => do
      let .node k [] ← sub (s 7) [0,0] | none
      let .node v [] := s 72 | none
      return (.bool (k == v),s)
    | "<FrontendError as Into<AnalyzeError>>::into",[x] => some (e.into x,s)
    | "unsupported_report", [q,r,x,.ref 70 [],t,b] => some (e.unsupported q r x (s 70) t b,s)
    | "required_states", [.ref 6 [],.nat n] => some (packRequired (e.required (s 6) n),s)
    | "Nfa::from_expr", [.ref 6 []] => some (e.build (s 6), s)
    | "remaining_budget", [.ref 70 [],t] => some (packRemaining (e.remaining (s 70) t),s)
    | "build_refusal_report", [q,r,x,a,.ref 70 [],t,b] => some (e.refusal q r x a (s 70) t b,s)
    | "<dyn RelationBackend as RelationBackend>::match_input", [b,.ref 6 [],.ref 37 [],i,.ref 48 []] =>
        some (e.backend b (s 6) (s 37) i (s 48),s)
    | "report_from_match_outcome", [.ref 37 [],i,res,.ref 70 [],p,t,b] =>
        some (e.makeReport (s 37) i res (s 70) p t b,s)
    | "validate_match_witness", [.ref 55 [],.ref 37 [],i] =>
        let v := e.validate (s 55) (s 37) i
        some (packCheck v.1,s.set 55 v.2)
    | "<Result<(), AnalyzeError> as Try>::branch", [.node "Err" [x]] =>
        some (.node "Break" [.node "Err" [x]],s)
    | "<Result<(), AnalyzeError> as Try>::branch", [.node "Ok" [x]] =>
        some (.node "Continue" [x],s)
    | "<Result<report::Report, AnalyzeError> as FromResidual<Result<!, AnalyzeError>>>::from_residual",
        [.node "Err" [x]] => some (.node "Err" [x],s)
    | "@drop",[.ref k [],v] => some (.node "()" [],s.set 73 (record (s 73) k v))
    | _,_ => none

def check (img : Array String) : Bool :=
  (coreCapture.check img && entryCapture.check img) &&
    (decide (compile coreText = some coreCode) && decide (compile entryText = some entryCode))

def config (a : Val) (cap : Nat) (rest : List Val) : Val := .node "Config" (a :: .nat cap :: rest)
def initial (s : Store) (pat input cfg backend : Val) : Store :=
  (((((s.set 1 pat).set 2 input).set 3 (.ref 70 [])).set 4 backend).set 70 cfg).set 72 (.node "Unsupported" [])

def runCore (img : Array String) (e : Calls) (s : Store) (pat input cfg backend : Val)
    (fuel : Nat) : Option (Val × Val) := do
  guard (check img)
  let g ← compile coreText
  let t ← run (world e) g fuel 0 (initial s pat input cfg backend)
  return (t 0,t 73)
end RegexRel.OneReader.MatchRoute
