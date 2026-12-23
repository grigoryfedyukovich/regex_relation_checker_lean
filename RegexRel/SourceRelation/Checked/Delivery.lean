module

public import RegexRel.SourceRelation.Checked.Pipeline
public import RegexRel.SourceRelation.Diagnostics
public import RegexRel.SourceMatch.EmitFirst
public import RegexRel.SourceMatch.Fix04.PublicPinBodies
public import RegexRel.SourceRelation.Checked.CliFix04

/-! CLI writes and early exits. The interpreter checks the local call and
return edges from run and main, the rule and verdict switches in policy_fails,
and the exits of the error handlers. A write service returns a receipt for
the aggregate print call. OS buffering, panic hooks, serializers, argv debug
strings and general cleanup remain external. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Delivery

open SourceMatch
open SourceMatch.Artifact (rows)
open SourceMatch.Trust.Parser (branchPairs branchTarget uniqueLine literalBetween)
open SourceMatch.Emit (Action Script Service Site Receipt Fault Stop Trace play observe stream body)
open MatchCLI (Rule Status)
open Publication (Options)
open RustNfaBackend (BackendReport)
open MatchRelG3RawNfa (NativeConfig)
open RelationModel (Request)

def entry : Pin.Body := ⟨16388, "fn main() -> ExitCode {", [
    ⟨0, r###"        _2 = args() -> [return: bb1, unwind unreachable];
"###⟩,
    ⟨1, r###"        _1 = <std::env::Args as Iterator>::collect::<Vec<std::string::String>>(move _2) -> [return: bb2, unwind unreachable];
"###⟩,
    ⟨2, r###"        _5 = &_1;
        _4 = <Vec<std::string::String> as Deref>::deref(copy _5) -> [return: bb3, unwind unreachable];
"###⟩,
    ⟨3, r###"        _3 = rewrite_draw_option(copy _4) -> [return: bb4, unwind unreachable];
"###⟩,
    ⟨4, r###"        _9 = &_3;
        _8 = <Vec<std::string::String> as Deref>::deref(copy _9) -> [return: bb5, unwind unreachable];
"###⟩,
    ⟨5, r###"        _7 = expand_benchmark_file(copy _8) -> [return: bb6, unwind unreachable];
"###⟩,
    ⟨6, r###"        _11 = discriminant(_7);
        switchInt(move _11) -> [0: bb8, 1: bb9, otherwise: bb7];
"###⟩,
    ⟨7, r###"        unreachable;
"###⟩,
    ⟨8, r###"        _10 = discriminant(((_7 as Ok).0: std::option::Option<std::vec::Vec<std::string::String>>));
        switchInt(move _10) -> [0: bb10, 1: bb11, otherwise: bb7];
"###⟩,
    ⟨9, r###"        _14 = move ((_7 as Err).0: std::string::String);
        _18 = &_14;
        _17 = (move _18,);
        _37 = no_retag copy (_17.0: &std::string::String);
        _20 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _37) -> [return: bb12, unwind unreachable];
"###⟩,
    ⟨10, r###"        _13 = &_3;
        _6 = <Cli as Parser>::parse_from::<&Vec<std::string::String>, &std::string::String>(move _13) -> [return: bb30, unwind unreachable];
"###⟩,
    ⟨11, r###"        _12 = move ((((_7 as Ok).0: std::option::Option<std::vec::Vec<std::string::String>>) as Some).0: std::vec::Vec<std::string::String>);
        _6 = <Cli as Parser>::parse_from::<Vec<std::string::String>, std::string::String>(copy _12) -> [return: bb30, unwind unreachable];
"###⟩,
    ⟨12, r###"        _19 = [move _20];
        _21 = const b"\xc0\x01\n\x00";
        _22 = &_19;
        _16 = Arguments::<'_>::new::<4, 1>(move _21, copy _22) -> [return: bb13, unwind unreachable];
"###⟩,
    ⟨14, r###"        _0 = <ExitCode as From<u8>>::from(const INPUT_ERROR_EXIT) -> [return: bb26, unwind unreachable];
"###⟩,
    ⟨15, r###"        _24 = move _6;
        _23 = run(move _24) -> [return: bb16, unwind unreachable];
"###⟩,
    ⟨16, r###"        _25 = discriminant(_23);
        switchInt(move _25) -> [0: bb18, 1: bb17, otherwise: bb7];
"###⟩,
    ⟨17, r###"        _27 = copy (((_23 as Err).0: (u8, std::string::String)).0: u8);
        _28 = move (((_23 as Err).0: (u8, std::string::String)).1: std::string::String);
        _32 = &_28;
        _31 = (move _32,);
        _38 = no_retag copy (_31.0: &std::string::String);
        _34 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _38) -> [return: bb19, unwind unreachable];
"###⟩,
    ⟨18, r###"        _26 = copy ((_23 as Ok).0: u8);
        _0 = <ExitCode as From<u8>>::from(copy _26) -> [return: bb23, unwind unreachable];
"###⟩,
    ⟨19, r###"        _33 = [move _34];
        _35 = const b"\xc0\x01\n\x00";
        _36 = &_33;
        _30 = Arguments::<'_>::new::<4, 1>(move _35, copy _36) -> [return: bb20, unwind unreachable];
"###⟩,
    ⟨21, r###"        _0 = <ExitCode as From<u8>>::from(copy _27) -> [return: bb22, unwind unreachable];
"###⟩,
    ⟨22, r###"        drop(_28) -> [return: bb23, unwind unreachable];
"###⟩,
    ⟨23, r###"        drop(_3) -> [return: bb24, unwind unreachable];
"###⟩,
    ⟨24, r###"        drop(_1) -> [return: bb25, unwind unreachable];
"###⟩,
    ⟨25, r###"        _40 = discriminant(_23);
        switchInt(move _40) -> [1: bb29, 0: bb29, otherwise: bb7];
"###⟩,
    ⟨26, r###"        drop(_14) -> [return: bb27, unwind unreachable];
"###⟩,
    ⟨27, r###"        drop(_3) -> [return: bb28, unwind unreachable];
"###⟩,
    ⟨28, r###"        drop(_1) -> [return: bb29, unwind unreachable];
"###⟩,
    ⟨29, r###"        return;
"###⟩,
    ⟨30, r###"        _39 = discriminant(_7);
        switchInt(move _39) -> [0: bb15, 1: bb15, otherwise: bb7];
"###⟩
  ]⟩

def runner : Pin.Body := ⟨16620, "fn run(_1: Cli) -> Result<u8, (u8, std::string::String)> {", [
    ⟨0, r###"        _7 = &(_1.0: std::option::Option<std::path::PathBuf>);
        _6 = Option::<PathBuf>::as_deref(move _7) -> [return: bb1, unwind unreachable];
"###⟩,
    ⟨1, r###"        _5 = load_config(move _6) -> [return: bb2, unwind unreachable];
"###⟩,
    ⟨2, r###"        _4 = Result::<Config, ConfigError>::map_err::<(u8, std::string::String), {closure@src/main.rs:464:18: 464:25}>(move _5, const ZeroSized: {closure@src/main.rs:464:18: 464:25}) -> [return: bb3, unwind unreachable];
"###⟩,
    ⟨3, r###"        _3 = <Result<Config, (u8, std::string::String)> as Try>::branch(move _4) -> [return: bb4, unwind unreachable];
"###⟩,
    ⟨4, r###"        _8 = discriminant(_3);
        switchInt(move _8) -> [0: bb6, 1: bb7, otherwise: bb5];
"###⟩,
    ⟨5, r###"        unreachable;
"###⟩,
    ⟨6, r###"        _10 = move ((_3 as Continue).0: regexrel::Config);
        _2 = move _10;
        _12 = &_1;
        _13 = &mut _2;
        _11 = apply_overrides(copy _12, copy _13) -> [return: bb8, unwind unreachable];
"###⟩,
    ⟨7, r###"        _9 = move ((_3 as Break).0: std::result::Result<!, (u8, std::string::String)>);
        _0 = <Result<u8, (u8, std::string::String)> as FromResidual<Result<!, (u8, std::string::String)>>>::from_residual(copy _9) -> [return: bb137, unwind unreachable];
"###⟩,
    ⟨8, r###"        _17 = move _2;
        _16 = Config::validate(move _17) -> [return: bb9, unwind unreachable];
"###⟩,
    ⟨9, r###"        _15 = Result::<Config, ConfigError>::map_err::<(u8, std::string::String), {closure@src/main.rs:467:18: 467:25}>(move _16, const ZeroSized: {closure@src/main.rs:467:18: 467:25}) -> [return: bb10, unwind unreachable];
"###⟩,
    ⟨10, r###"        _14 = <Result<Config, (u8, std::string::String)> as Try>::branch(move _15) -> [return: bb11, unwind unreachable];
"###⟩,
    ⟨11, r###"        _18 = discriminant(_14);
        switchInt(move _18) -> [0: bb12, 1: bb13, otherwise: bb5];
"###⟩,
    ⟨12, r###"        _20 = move ((_14 as Continue).0: regexrel::Config);
        _2 = copy _20;
        _21 = copy (_1.8: bool);
        switchInt(move _21) -> [0: bb23, otherwise: bb14];
"###⟩,
    ⟨13, r###"        _19 = move ((_14 as Break).0: std::result::Result<!, (u8, std::string::String)>);
        _0 = <Result<u8, (u8, std::string::String)> as FromResidual<Result<!, (u8, std::string::String)>>>::from_residual(copy _19) -> [return: bb137, unwind unreachable];
"###⟩,
    ⟨14, r###"        _26 = &_2;
        _25 = toml::to_string_pretty::<Config>(copy _26) -> [return: bb15, unwind unreachable];
"###⟩,
    ⟨15, r###"        _24 = Result::<std::string::String, toml::ser::Error>::map_err::<(u8, std::string::String), {closure@src/main.rs:470:64: 470:71}>(move _25, const ZeroSized: {closure@src/main.rs:470:64: 470:71}) -> [return: bb16, unwind unreachable];
"###⟩,
    ⟨16, r###"        _23 = <Result<std::string::String, (u8, std::string::String)> as Try>::branch(move _24) -> [return: bb17, unwind unreachable];
"###⟩,
    ⟨17, r###"        _27 = discriminant(_23);
        switchInt(move _27) -> [0: bb18, 1: bb19, otherwise: bb5];
"###⟩,
    ⟨18, r###"        _29 = move ((_23 as Continue).0: std::string::String);
        _22 = move _29;
        _33 = &_22;
        _32 = (move _33,);
        _213 = no_retag copy (_32.0: &std::string::String);
        _35 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _213) -> [return: bb20, unwind unreachable];
"###⟩,
    ⟨19, r###"        _28 = move ((_23 as Break).0: std::result::Result<!, (u8, std::string::String)>);
        _0 = <Result<u8, (u8, std::string::String)> as FromResidual<Result<!, (u8, std::string::String)>>>::from_residual(copy _28) -> [return: bb137, unwind unreachable];
"###⟩,
    ⟨20, r###"        _34 = [move _35];
        _36 = const b"\xc0\x01\n\x00";
        _37 = &_34;
        _31 = Arguments::<'_>::new::<4, 1>(move _36, copy _37) -> [return: bb21, unwind unreachable];
"###⟩,
    ⟨22, r###"        drop(_22) -> [return: bb23, unwind unreachable];
"###⟩,
    ⟨23, r###"        _48 = discriminant((_1.17: std::option::Option<Command>));
        switchInt(move _48) -> [1: bb32, 0: bb24, otherwise: bb5];
"###⟩,
    ⟨83, r###"        _101 = Result::<regexrel::Report, AnalyzeError>::map_err::<(u8, std::string::String), fn(AnalyzeError) -> (u8, std::string::String) {render_analysis_error}>(move _102, render_analysis_error) -> [return: bb84, unwind unreachable];
"###⟩,
    ⟨84, r###"        _100 = <Result<regexrel::Report, (u8, std::string::String)> as Try>::branch(move _101) -> [return: bb85, unwind unreachable];
"###⟩,
    ⟨85, r###"        _131 = discriminant(_100);
        switchInt(move _131) -> [0: bb86, 1: bb87, otherwise: bb5];
"###⟩,
    ⟨87, r###"        _132 = move ((_100 as Break).0: std::result::Result<!, (u8, std::string::String)>);
        _0 = <Result<u8, (u8, std::string::String)> as FromResidual<Result<!, (u8, std::string::String)>>>::from_residual(copy _132) -> [return: bb136, unwind unreachable];
"###⟩,
    ⟨106, r###"        _170 = [move _171];
        _172 = const b"\xc0\x01\n\x00";
        _173 = &_170;
        _167 = Arguments::<'_>::new::<4, 1>(move _172, copy _173) -> [return: bb107, unwind unreachable];
"###⟩,
    ⟨108, r###"        drop(_138) -> [return: bb127, unwind unreachable];
"###⟩,
    ⟨123, r###"        _203 = &_175;
        _202 = (move _203,);
        _217 = no_retag copy (_202.0: &std::string::String);
        _205 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _217) -> [return: bb124, unwind unreachable];
"###⟩,
    ⟨124, r###"        _204 = [move _205];
        _206 = const b"\xc0\x00";
        _207 = &_204;
        _201 = Arguments::<'_>::new::<2, 1>(move _206, copy _207) -> [return: bb125, unwind unreachable];
"###⟩,
    ⟨126, r###"        drop(_175) -> [return: bb127, unwind unreachable];
"###⟩,
    ⟨127, r###"        _209 = copy (_1.9: FailOn);
        _210 = copy (_99.4: regexrel::Verdict);
        _208 = policy_fails(move _209, move _210) -> [return: bb128, unwind unreachable];
"###⟩,
    ⟨129, r###"        _212 = copy (_2.5: i32);
        _211 = move _212 as u8 (IntToInt);
        _0 = Result::<u8, (u8, std::string::String)>::Ok(move _211);
        goto -> bb131;
"###⟩,
    ⟨130, r###"        _0 = Result::<u8, (u8, std::string::String)>::Ok(const 0_u8);
        goto -> bb131;
"###⟩,
    ⟨131, r###"        drop(_99) -> [return: bb132, unwind unreachable];
"###⟩,
    ⟨132, r###"        drop(_94) -> [return: bb133, unwind unreachable];
"###⟩,
    ⟨137, r###"        drop(_1) -> [return: bb138, unwind unreachable];
"###⟩
  ]⟩

def policy : Pin.Body := ⟨20787, "fn policy_fails(_1: FailOn, _2: Verdict) -> bool {", [
    ⟨1, r###"        unreachable;
"###⟩,
    ⟨2, r###"        _7 = &_2;
        _8 = const policy_fails::promoted[0];
        _0 = <Verdict as PartialEq>::ne(move _7, move _8) -> [return: bb8, unwind unreachable];
"###⟩,
    ⟨4, r###"        _4 = &_2;
        _5 = const policy_fails::promoted[1];
        _0 = <Verdict as PartialEq>::eq(move _4, move _5) -> [return: bb8, unwind unreachable];
"###⟩,
    ⟨8, r###"        return;
"###⟩
  ]⟩

def yes : Pin.Body := ⟨20846, "const policy_fails::promoted[0]: &Verdict = {", []⟩

def no : Pin.Body := ⟨20857, "const policy_fails::promoted[1]: &Verdict = {", []⟩

def renderError : Pin.Body := ⟨19168, "fn render_analysis_error(_1: AnalyzeError) -> (u8, std::string::String) {", [
    ⟨0, r###"        _2 = discriminant(_1);
        switchInt(move _2) -> [0: bb3, 1: bb2, otherwise: bb1];
"###⟩,
    ⟨2, r###"        _37 = move ((_1 as Internal).0: std::string::String);
        _43 = args() -> [return: bb23, unwind unreachable];
"###⟩,
    ⟨3, r###"        _3 = move ((_1 as Input).0: regexrel::FrontendError);
        _10 = discriminant((_3.0: regexrel::FrontendErrorKind));
        switchInt(move _10) -> [0: bb5, 1: bb4, otherwise: bb1];
"###⟩,
    ⟨4, r###"        _9 = const "unsupported";
        goto -> bb6;
"###⟩,
    ⟨5, r###"        _9 = const "syntax";
        goto -> bb6;
"###⟩,
    ⟨10, r###"        _14 = [move _15, move _16, move _17, move _18];
        _19 = const b"\rinput error [\xc0\x0b] at bytes \xc0\x02..\xc0\x02: \xc0\x00";
        _20 = &_14;
        _6 = Arguments::<'_>::new::<37, 4>(move _19, copy _20) -> [return: bb11, unwind unreachable];
"###⟩,
    ⟨22, r###"        _36 = move _4;
        _0 = (const INPUT_ERROR_EXIT, move _36);
        drop((_3.1: std::string::String)) -> [return: bb35, unwind unreachable];
"###⟩,
    ⟨23, r###"        _42 = <std::env::Args as Iterator>::map::<std::string::String, {closure@src/main.rs:720:22: 720:27}>(move _43, const ZeroSized: {closure@src/main.rs:720:22: 720:27}) -> [return: bb24, unwind unreachable];
"###⟩,
    ⟨26, r###"        _44 = const " ";
        _38 = std::slice::<impl [std::string::String]>::join::<&str>(copy _39, move _44) -> [return: bb27, unwind unreachable];
"###⟩,
    ⟨30, r###"        _51 = [move _52, move _53];
        _54 = const b"\x10internal error: \xc0\x19\nreproduce locally with: \xc0\x15\nno data was uploaded\x00";
        _55 = &_51;
        _47 = Arguments::<'_>::new::<68, 2>(move _54, copy _55) -> [return: bb31, unwind unreachable];
"###⟩,
    ⟨33, r###"        _0 = (const INTERNAL_ERROR_EXIT, move _45);
        drop(_38) -> [return: bb34, unwind unreachable];
"###⟩,
    ⟨34, r###"        drop(_37) -> [return: bb35, unwind unreachable];
"###⟩,
    ⟨35, r###"        return;
"###⟩
  ]⟩

def configLoad : Pin.Body := ⟨17882, "fn run::{closure#0}(_1: {closure@src/main.rs:464:18: 464:25}, _2: ConfigError) -> (u8, std::string::String) {", [
    ⟨4, r###"        _0 = (const INPUT_ERROR_EXIT, move _3);
        drop(_2) -> [return: bb5, unwind unreachable];
"###⟩
  ]⟩

def configCheck : Pin.Body := ⟨17939, "fn run::{closure#1}(_1: {closure@src/main.rs:467:18: 467:25}, _2: ConfigError) -> (u8, std::string::String) {", [
    ⟨4, r###"        _0 = (const INPUT_ERROR_EXIT, move _3);
        drop(_2) -> [return: bb5, unwind unreachable];
"###⟩
  ]⟩

def configFormat : Pin.Body := ⟨17996, "fn run::{closure#2}(_1: {closure@src/main.rs:470:64: 470:71}, _2: toml::ser::Error) -> (u8, std::string::String) {", [
    ⟨4, r###"        _0 = (const INTERNAL_ERROR_EXIT, move _3);
        drop(_2) -> [return: bb5, unwind unreachable];
"###⟩
  ]⟩

def jsonFormat : Pin.Body := ⟨18055, "fn run::{closure#3}(_1: {closure@src/main.rs:554:70: 554:77}, _2: serde_json::Error) -> (u8, std::string::String) {", [
    ⟨4, r###"        _0 = (const INTERNAL_ERROR_EXIT, move _3);
        drop(_2) -> [return: bb5, unwind unreachable];
"###⟩
  ]⟩

def fixed : List Pin.Body :=
  [entry,runner,policy,yes,no,renderError,configLoad,configCheck,configFormat,jsonFormat]

def shape (lines : List String) :=
  fixed.all (·.check lines) ||
    ((CliFix04.checkedCode lines 25815).isSome && (CliFix04.checkedCode lines 26049).isSome &&
      (fixed.drop 2).all (·.check lines))

/-- Only the channel varies in this instruction. Register and continuation
selection are checked for each individual call. -/
def readWrite (ls : List String) (pc dest arg next : Nat) : Option Bool := do
  let line ← (Pin.Block.mk pc "").select ls
  let before := "        _" ++ toString dest ++ " = std::io::_"
  let after := "(move _" ++ toString arg ++ ") -> [return: bb" ++ toString next ++
    ", unwind unreachable];\n"
  if line = before ++ "print" ++ after then some true
  else if line = before ++ "eprint" ++ after then some false
  else none

def readSwitch (ls : List String) (pc reg : Nat) (before : List String) :
    Option (List (String × Nat)) := do
  let block ← (Pin.Block.mk pc "").select ls
  let source := rows block
  let line ← uniqueLine source (Trust.Parser.branchLeading reg)
  if source = before ++ [line,""] then branchPairs source reg else none

def readConstant (ls : List String) (name : String) : Option UInt8 := do
  let pre := "const " ++ name ++ ": u8 = const "
  let line ← uniqueLine ls pre
  let n ← (← literalBetween line pre "_u8;").toNat?
  if n < 256 then some (UInt8.ofNat n) else none

def readVerdict (ls : List String) : Option Nat := do
  let line ← (Pin.Block.mk 0 "").select ls
  let name ← literalBetween line "        _1 = " ";\n        _0 = &_1;\n        return;\n"
  match name with
  | "Yes" => some 0
  | "No" => some 1
  | "Unknown" => some 2
  | "Unsupported" => some 3
  | _ => none

def readBool (ls : List String) (pc : Nat) : Option Bool := do
  let line ← (Pin.Block.mk pc "").select ls
  let v ← literalBetween line "        _0 = const " ";\n        goto -> bb8;\n"
  if v = "true" then some true else if v = "false" then some false else none

structure Control where
  ruleSwitch : List (String × Nat)
  unknownSwitch : List (String × Nat)
  exitSwitch : List (String × Nat)
  modeSwitch : List (String × Nat)
  negated : Nat
  compared : Nat
  neverCode : Bool
  otherCode : Bool
  unknownCode : Bool
  jsonStdout : Bool
  textStdout : Bool
  errorStdout : Bool
  configStdout : Bool
  fileStdout : Bool
  inputExit : UInt8
  internalExit : UInt8
  deriving DecidableEq

def canonical : Control :=
  ⟨[("0",5),("1",4),("2",3),("3",2),("otherwise",1)],
    [("2",7),("3",7),("otherwise",6)],
    [("0",130),("otherwise",129)],[("0",109),("otherwise",88)],
    0,1,false,false,true,true,true,false,true,false,2,3⟩

def operands (ls : List String) : Option Control :=
  let read (main run : List String) (fix04 : Bool) : Option Control := do
    let test := rows (← policy.select ls)
    let exitSwitch ← if fix04 then
      (do
        let exits ← readSwitch run 126 203 []
        -- The checked Fix 04 control flow uses the same two exit roles.
        guard (exits == [("0",128),("otherwise",127)])
        pure (exits.map (fun (tag, pc) => (tag, pc + 2))))
      else readSwitch run 128 208 []
    return ⟨← readSwitch test 0 3 ["        _3 = discriminant(_1);"],
      ← readSwitch test 3 6 ["        _6 = discriminant(_2);"],
      exitSwitch,
      ← readSwitch run 86 134 [
        "        _133 = move ((_100 as Continue).0: regexrel::Report);",
        "        _99 = move _133;","        _134 = copy (_1.6: bool);"],
      ← readVerdict (rows (← yes.select ls)), ← readVerdict (rows (← no.select ls)),
      ← readBool test 5, ← readBool test 6, ← readBool test 7,
      ← readWrite run 107 166 167 108,
      ← if fix04 then readWrite run 123 195 196 124 else readWrite run 125 200 201 126,
      ← if fix04 then readWrite main 23 31 32 24 else readWrite main 20 29 30 21,
      ← readWrite run 21 30 31 22,
      ← if fix04 then readWrite main 16 17 18 17 else readWrite main 13 15 16 14,
      ← readConstant ls "INPUT_ERROR_EXIT", ← readConstant ls "INTERNAL_ERROR_EXIT"⟩

  (do read (rows (← entry.select ls)) (rows (← runner.select ls)) false)
  <|> (do read (rows (← CliFix04.checkedCode ls 25815)) (rows (← CliFix04.checkedCode ls 26049)) true)

structure Program (cli : String) where
  code : Control
  fixedSites : shape (rows cli) = true
  selected : operands (rows cli) = some code
  checked : code = canonical

def decode (cli : String) : Option (Program cli) :=
  let source := rows cli
  if h : shape source = true then
    match q : operands source with
    | some code => if e : code = canonical then some ⟨code,h,q,e⟩ else none
    | none => none
  else none

variable {cli : String}

theorem decode_iff :
    (∃ p, decode cli = some p) ↔ shape (rows cli) = true ∧ operands (rows cli) = some canonical := by
  constructor
  · rintro ⟨p,_⟩
    exact ⟨p.fixedSites,p.checked ▸ p.selected⟩
  · rintro ⟨fixedOk,fields⟩
    unfold decode
    dsimp only
    split
    · split
      · rename_i code h
        have same := Option.some.inj (h.symm.trans fields)
        simp [same]
      · grind
    · contradiction

theorem admitted_block {cli : String} (legacy : fixed.all (·.check (rows cli)) = true)
    {site : Pin.Body} (present : site ∈ fixed) {b : Pin.Block} (here : b ∈ site.blocks) :
    ∃ raw, site.select (rows cli) = some raw ∧ b.select (rows raw) = some b.body :=
  Pin.checked_block (List.all_eq_true.mp legacy site present) here

def route (edges : List (String × Nat)) (tag : String) : Option Nat :=
  branchTarget edges tag <|> branchTarget edges "otherwise"

def ruleTag : Rule → String
  | .never => "0"
  | .no => "1"
  | .unknown => "2"
  | .nonYes => "3"

def verdictTag : Status → String
  | .yes => "0"
  | .no => "1"
  | .unknown => "2"
  | .unsupported => "3"

def fails (c : Control) (rule : Rule) (v : Status) : Option Bool :=
  match route c.ruleSwitch (ruleTag rule) with
  | some 2 => some (Emit.verdictTag v != c.negated)
  | some 3 =>
    match route c.unknownSwitch (verdictTag v) with
    | some 6 => some c.otherCode
    | some 7 => some c.unknownCode
    | _ => none
  | some 4 => some (Emit.verdictTag v == c.compared)
  | some 5 => some c.neverCode
  | _ => none

def exit (c : Control) (rule : Rule) (v : Status) (failure : UInt8) : Option UInt8 := do
  let test ← fails c rule v
  match route c.exitSwitch (if test then "1" else "0") with
  | some 129 => some failure
  | some 130 => some 0
  | _ => none

def select (c : Control) (json : Bool) : Option (Bool × Site) :=
  match route c.modeSwitch (if json then "1" else "0") with
  | some 88 => some (true,if c.jsonStdout then .json else .diagnostic)
  | some 109 => some (false,if c.textStdout then .text else .diagnostic)
  | _ => none

theorem fails_exact (p : Program cli) (rule : Rule) (v : Status) :
    fails p.code rule v = some (MatchCLI.fails rule v) := by
  rw [p.checked]
  cases rule <;> cases v <;> rfl

theorem exit_exact (p : Program cli) (rule : Rule) (v : Status) (failure : UInt8) :
    exit p.code rule v failure = some (if MatchCLI.fails rule v then failure else 0) := by
  rw [exit,fails_exact,p.checked]
  cases MatchCLI.fails rule v <;> rfl

theorem select_exact (p : Program cli) (json : Bool) :
    select p.code json = some (json,body json) := by
  rw [p.checked]
  cases json <;> rfl

def returned (c : Control) (opts : Options) (v : Status) (failure : UInt8)
    (bytes : ByteArray) : Script :=
  match select c opts.json with
  | none => .unavailable
  | some (json,site) =>
    .step (.render json) fun _ =>
      .step (.write site bytes) fun _ =>
        .step (.policy opts.ci.rule v) fun _ =>
          match exit c opts.ci.rule v failure with
          | some code => .exit code
          | none => .unavailable

def script (program : Program cli) (opts : Options) (r : BackendReport) (frame : ByteArray) : Script :=
  .step .analyze fun _ =>
    returned program.code opts (Publication.status r.verdict) (UInt8.ofNat opts.ci.value) frame

theorem script_exact (program : Program cli) (opts : Options) (r : BackendReport) (frame : ByteArray) :
    script program opts r frame = Publication.script opts r frame := by
  simp only [script,returned,select_exact,exit_exact]
  rfl

/-- Keep the bytes even on an abort. The ordinary process projection
discards these prefixes when no ExitCode is returned. -/
structure Seen where
  stop : Stop
  out : ByteArray
  err : ByteArray
  deriving DecidableEq

def seen (t : Trace) : Seen :=
  ⟨t.stop,stream .stdout t.events,stream .stderr t.events⟩

def Seen.process (s : Seen) : Option MatchCLI.Process :=
  match s.stop with
  | .exit code => some ⟨code,s.out,s.err⟩
  | _ => none

theorem seen_process (t : Trace) : (seen t).process = observe t := rfl

def commit (stdout : Bool) (code : UInt8) (frame : ByteArray) (r : Receipt) : Seen :=
  ⟨match r.fault with | some f => .abort f | none => .exit code,
    if stdout then r.bytes frame else ByteArray.empty,
    if stdout then ByteArray.empty else r.bytes frame⟩

theorem commit_process (stdout : Bool) (code : UInt8) (frame : ByteArray) (r : Receipt) :
    (commit stdout code frame r).process =
      if r.fault = none then some ⟨code,if stdout then r.bytes frame else ByteArray.empty,
        if stdout then ByteArray.empty else r.bytes frame⟩ else none := by
  cases r <;> rfl

theorem commit_full (code : UInt8) (frame : ByteArray) (r : Receipt) :
    (commit true code frame r).process = some ⟨code,frame,ByteArray.empty⟩ ↔
      r.fault = none ∧ r.bytes frame = frame := by
  rw [commit_process]
  cases r <;> simp [Receipt.fault]

def count (n : Nat) : Receipt → Nat
  | .delivered => n
  | .short k | .abort _ k => min k n

theorem count_exact (frame : ByteArray) (r : Receipt) :
    (r.bytes frame).size = count frame.size r ∧
    r.bytes frame = frame.extract 0 (count frame.size r) := by
  cases r with
  | delivered => exact ⟨rfl,ByteArray.extract_zero_size.symm⟩
  | short k | abort _ k =>
    change (frame.extract 0 k).size = min k frame.size ∧
      frame.extract 0 k = frame.extract 0 (min k frame.size)
    refine ⟨by simp [ByteArray.size_extract],?_⟩
    by_cases h : k ≤ frame.size
    · rw [Nat.min_eq_left h]
    · have le := Nat.le_of_not_ge h
      rw [Nat.min_eq_right le,ByteArray.extract_zero_size]
      simpa [Nat.max_eq_left le] using (ByteArray.extract_zero_max_size (a := frame) (i := k))

theorem full_iff_count (frame : ByteArray) (r : Receipt) :
    r.bytes frame = frame ↔ count frame.size r = frame.size := by
  constructor
  · intro h
    exact (count_exact frame r).1.symm.trans (congrArg ByteArray.size h)
  · intro h
    rw [(count_exact frame r).2,h,ByteArray.extract_zero_size]

/-- The complete observable at one reached call determines precisely its
committed length and its fault. Oversized short counts saturate, so raw
receipt equality would require a stronger contract. -/
theorem commit_iff (stdout : Bool) (code : UInt8) (frame : ByteArray) (r s : Receipt) :
    commit stdout code frame r = commit stdout code frame s ↔
      count frame.size r = count frame.size s ∧ r.fault = s.fault := by
  constructor
  · intro h
    have bytes : r.bytes frame = s.bytes frame := by
      cases stdout
      · exact congrArg Seen.err h
      · exact congrArg Seen.out h
    have stop := congrArg Seen.stop h
    refine ⟨(count_exact frame r).1.symm.trans
      ((congrArg ByteArray.size bytes).trans (count_exact frame s).1),?_⟩
    cases r <;> cases s <;> simp [commit,Receipt.fault] at stop ⊢; assumption
  · rintro ⟨n,f⟩
    have bytes := (count_exact frame r).2.trans
      ((congrArg (frame.extract 0) n).trans (count_exact frame s).2.symm)
    simp only [commit,f,bytes]

theorem wrong_channel (code : UInt8) (frame : ByteArray) (r s : Receipt)
    (positive : 0 < count frame.size r) :
    commit true code frame r ≠ commit false code frame s := by
  intro h
  have zero : r.bytes frame = ByteArray.empty := congrArg Seen.out h
  have eq : count frame.size r = 0 :=
    (count_exact frame r).1.symm.trans (congrArg ByteArray.size zero)
  omega

theorem published (p : Program cli) (opts : Options) (r : BackendReport) (frame : ByteArray)
    (io : Emit.Service) :
    seen (play io (script p opts r frame)) =
      commit true (Publication.code opts r) frame (io (body opts.json) frame) := by
  rw [script_exact]
  cases h : io (body opts.json) frame <;>
    simp [seen,Publication.script,play,Emit.response,h,Receipt.fault,Trace.push,
      stream,Emit.body_stdout,commit]

theorem delivered_iff (program : Program cli) (opts : Options) (r : BackendReport)
    (frame : ByteArray) (io : Emit.Service) :
    observe (play io (script program opts r frame)) =
        some ⟨Publication.code opts r,frame,ByteArray.empty⟩ ↔
      (io (body opts.json) frame).fault = none ∧
      (io (body opts.json) frame).bytes frame = frame := by
  rw [← seen_process,published,commit_full]

theorem stopped_before_policy (p : Program cli) (opts : Options) (r : BackendReport)
    (frame : ByteArray) (io : Emit.Service) (f : Fault) (n : Nat)
    (h : io (body opts.json) frame = .abort f n) :
    play io (script p opts r frame) =
      ⟨[(.analyze,.delivered),(.render opts.json,.delivered),
        (.write (body opts.json) frame,.abort f n)],.abort f⟩ := by
  rw [script_exact]
  simp [Publication.script,play,Emit.response,h,Receipt.fault,Trace.push]

theorem policy_reached (p : Program cli) (opts : Options) (r : BackendReport)
    (frame : ByteArray) (io : Emit.Service) :
    (Action.policy opts.ci.rule (Publication.status r.verdict),Receipt.delivered) ∈
        (play io (script p opts r frame)).events ↔
      (io (body opts.json) frame).fault = none := by
  rw [script_exact]
  cases h : io (body opts.json) frame <;>
    simp [Publication.script,play,Emit.response,h,Receipt.fault,Trace.push]

/-- No global service assumption is needed. Distinct services can even
supply different receipt constructors at the reached write. -/
theorem observed_equiv (p : Program cli) (opts : Options) (r : BackendReport)
    (frame : ByteArray) (io other : Emit.Service) :
    seen (play io (script p opts r frame)) = seen (play other (script p opts r frame)) ↔
      count frame.size (io (body opts.json) frame) = count frame.size (other (body opts.json) frame) ∧
      (io (body opts.json) frame).fault = (other (body opts.json) frame).fault := by
  rw [published,published,commit_iff]

/-! Startup and exceptional branches. A configuration header, if requested,
is an independent write before analysis. An abort there prevents even the
first action in the continuation. -/

def rejectAt (stdout : Bool) (code : UInt8) (bytes : ByteArray) : Script :=
  .step (.write (if stdout then .text else .diagnostic) bytes) fun _ => .exit code

def fileError (p : Program cli) (message : String) : Script :=
  rejectAt p.code.fileStdout p.code.inputExit (message ++ "\n").toUTF8

theorem rejection (code : UInt8) (frame : ByteArray) (io : Emit.Service) :
    seen (play io (rejectAt false code frame)) =
      commit false code frame (io .diagnostic frame) := by
  cases h : io .diagnostic frame <;>
    simp [seen,rejectAt,play,Emit.response,h,Receipt.fault,Trace.push,
      stream,Site.channel,commit]

theorem file_error (p : Program cli) (message : String) (io : Emit.Service) :
    seen (play io (fileError p message)) =
      commit false 2 (message ++ "\n").toUTF8 (io .diagnostic (message ++ "\n").toUTF8) := by
  rw [fileError,p.checked]
  exact rejection _ _ _

/-- Keep the load and display exits distinct. -/
def startup (p : Program cli) (o : MatchRelG3CliEndpoint.Options)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : MatchRelG3CliEndpoint.Format I S) :
    Except Script (NativeConfig × ByteArray) :=
  match Config.resolved (Startup.configInput o) fs with
  | .error e =>
    .error (rejectAt p.code.errorStdout p.code.inputExit (Config.rejected fmt e).err)
  | .ok v =>
    match MatchRelG3Config.executableDisplay o.printConfig v with
    | .ok header => .ok (Config.native v,header)
    | .error result => .error (rejectAt p.code.errorStdout p.code.internalExit result.err)

theorem startup_exact (p : Program cli) (o : MatchRelG3CliEndpoint.Options)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : MatchRelG3CliEndpoint.Format I S) :
    startup p o fs fmt =
      (Config.startup (Startup.configInput o) fs fmt).mapError (fun t => Emit.reject t.code t.err) := by
  rw [startup,Config.startup,p.checked]
  cases Config.resolved (Startup.configInput o) fs with
  | error => rfl
  | ok v =>
    change (match MatchRelG3Config.executableDisplay o.printConfig v with
      | .ok header => .ok (Config.native v,header)
      | .error result => .error (rejectAt canonical.errorStdout canonical.internalExit result.err)) =
      ((MatchRelG3Config.executableDisplay o.printConfig v).map (fun h =>
        (Config.native v,h))).mapError (fun t => Emit.reject t.code t.err)
    unfold MatchRelG3Config.executableDisplay
    by_cases h : o.printConfig = true
    · rw [ite_eq_left h]
      by_cases display : MatchConfig.Printable v
      · rw [ite_eq_left display]; rfl
      · rw [ite_eq_right display]; rfl
    · rw [ite_eq_right h]; rfl

theorem startup_error (p : Program cli) (o : MatchRelG3CliEndpoint.Options)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : MatchRelG3CliEndpoint.Format I S)
    (io : Emit.Service) (e : MatchCLI.Process)
    (fault : Config.startup (Startup.configInput o) fs fmt = .error e) :
    e.out = ByteArray.empty ∧ (e.code = 2 ∨ e.code = 3) ∧
    ∃ s, startup p o fs fmt = .error s ∧
      seen (play io s) = commit false e.code e.err (io .diagnostic e.err) := by
  have codes : e.out = ByteArray.empty ∧ (e.code = 2 ∨ e.code = 3) := by
    rcases (Config.startup_error_iff _ _ _).mp fault with ⟨_,_,rfl⟩ | ⟨_,_,bad⟩
    · exact ⟨rfl,.inl rfl⟩
    · unfold MatchRelG3Config.executableDisplay at bad
      split at bad
      · split at bad
        · contradiction
        · cases bad; exact ⟨rfl,.inr rfl⟩
      · contradiction
  rw [startup_exact,fault]
  exact ⟨codes.1,codes.2,Emit.reject e.code e.err,rfl,rejection _ _ _⟩

def withHeader (p : Program cli) (enabled : Bool) (header : ByteArray) (rest : Unit → Script) : Script :=
  if enabled then .step (.write (if p.code.configStdout then .header else .diagnostic) header) rest
  else rest ()

def prepend (header : ByteArray) (s : Seen) : Seen := {s with out := header ++ s.out}

theorem header_return (p : Program cli) (header : ByteArray) (rest : Unit → Script)
    (io : Emit.Service) (ok : (io .header header).fault = none) :
    seen (play io (withHeader p true header rest)) =
      prepend ((io .header header).bytes header) (seen (play io (rest ()))) := by
  simp [seen,withHeader,p.checked,canonical,play,Emit.response,ok,Trace.push,stream,Site.channel,prepend]

theorem header_abort (p : Program cli) (header : ByteArray) (rest : Unit → Script)
    (io : Emit.Service) (f : Fault) (n : Nat) (bad : io .header header = .abort f n) :
    play io (withHeader p true header rest) = ⟨[(.write .header header,.abort f n)],.abort f⟩ ∧
    seen (play io (withHeader p true header rest)) =
      ⟨.abort f,header.extract 0 n,ByteArray.empty⟩ := by
  simp [seen,withHeader,p.checked,canonical,play,Emit.response,bad,Receipt.fault,Receipt.bytes,
    stream,Site.channel]

theorem two_writes (p : Program cli) (header : ByteArray) (opts : Options) (r : BackendReport)
    (frame : ByteArray) (io : Emit.Service) (ok : (io .header header).fault = none) :
    seen (play io (withHeader p true header (fun _ => script p opts r frame))) =
      prepend ((io .header header).bytes header)
        (commit true (Publication.code opts r) frame (io (body opts.json) frame)) := by
  rw [header_return _ _ _ _ ok,published]

/-- Bytes from an earlier short header survive even when the later
diagnostic fails. No policy branch follows an internal error. -/
def invalid (p : Program cli) (debugArgs : List String) (message : String) : Script :=
  .step .analyze fun _ => .step .debugArgs fun _ =>
    rejectAt p.code.errorStdout p.code.internalExit
      (TextOut.diagnosticBytes debugArgs (.internal message))

theorem invalid_exact (p : Program cli) (debugArgs : List String) (message : String) :
    invalid p debugArgs message =
      .step .analyze (fun _ => Emit.diagnostic debugArgs (.internal message)) := by
  rw [invalid,p.checked,TextOut.diagnostic_lf]
  rfl

theorem invalid_committed (p : Program cli) (debugArgs : List String) (message : String)
    (io : Emit.Service) :
    let bytes := TextOut.diagnosticBytes debugArgs (.internal message)
    seen (play io (invalid p debugArgs message)) =
      commit false 3 bytes (io .diagnostic bytes) := by
  rw [invalid,p.checked]
  exact rejection _ _ _

theorem aborted_diagnostic (p : Program cli) (debugArgs : List String) (message : String)
    (header : ByteArray) (io : Emit.Service) (n m : Nat) (f : Fault)
    (ok : io .header header = .short n)
    (bad : io .diagnostic (TextOut.diagnosticBytes debugArgs (.internal message)) = .abort f m) :
    seen (play io (withHeader p true header (fun _ => invalid p debugArgs message))) =
      ⟨.abort f,header.extract 0 n,
        (TextOut.diagnosticBytes debugArgs (.internal message)).extract 0 m⟩ := by
  rw [header_return _ _ _ _ (by rw [ok]; rfl),invalid_committed,ok]
  simp [bad,prepend,commit,Receipt.fault,Receipt.bytes]

/-! A rejected parse does not have the six phases of an ordinary report.
A syntax failure reads just the parse origin. An unsupported report also
reads elapsed parsing time and a rendering span. No build, backend, witness
or poll event is accepted on either branch. -/

def diagnostic (p : Program cli) (cfg : NativeConfig) (x : Request) (opts : Options) :
    FrontendFailure → Script
  | .input _ e => .step .analyze fun _ =>
    rejectAt p.code.errorStdout p.code.inputExit (Diagnostics.malformedBytes e)
  | .unsupported side e => .step .analyze fun _ =>
    returned p.code opts .unsupported (UInt8.ofNat cfg.ciExit.toInt.toNat)
      (Diagnostics.unsupportedBytes cfg x side e opts)

theorem diagnostic_exact (p : Program cli) (cfg : NativeConfig) (x : Request)
    (opts : Options) (failure : FrontendFailure) :
    diagnostic p cfg x opts failure = Diagnostics.publication cfg x opts failure := by
  cases failure with
  | input => rw [diagnostic,p.checked]; rfl
  | unsupported =>
    simp only [diagnostic,returned,select_exact,exit_exact]
    rfl

def diagnosticResult (cfg : NativeConfig) (x : Request) (opts : Options)
    (io : Emit.Service) : FrontendFailure → Seen
  | .input _ e =>
    let frame := Diagnostics.malformedBytes e
    commit false 2 frame (io .diagnostic frame)
  | .unsupported side e =>
    let frame := Diagnostics.unsupportedBytes cfg x side e opts
    commit true (Diagnostics.unsupportedCode cfg opts) frame (io (body opts.json) frame)

theorem diagnostic_seen (p : Program cli) (cfg : NativeConfig) (x : Request)
    (opts : Options) (io : Emit.Service) (failure : FrontendFailure) :
    seen (play io (diagnostic p cfg x opts failure)) =
      diagnosticResult cfg x opts io failure := by
  rw [diagnostic_exact]
  cases failure with
  | input _ e => exact rejection 2 (Diagnostics.malformedBytes e) io
  | unsupported side e =>
    cases h : io (body opts.json) (Diagnostics.unsupportedBytes cfg x side e opts) <;>
      simp [seen,Diagnostics.publication,play,Emit.response,h,Receipt.fault,Trace.push,stream,
        Emit.body_stdout,diagnosticResult,commit]

structure Elapsed where
  parse : Nat
  render : Nat
  deriving DecidableEq

def Elapsed.options (time : Elapsed) (opts : Options) : Options :=
  {opts with phases := ⟨time.parse,0,0,0,0⟩,rendering := time.render}

def ordered (a b c d : Nat) : Prop :=
  a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ Clock.millis a b + Clock.millis c d < 2^128

instance (a b c d : Nat) : Decidable (ordered a b c d) := by unfold ordered; infer_instance

def readTime : FrontendFailure → List Clock.Event → Option Elapsed
  | .input .., [⟨.parseStart,_⟩] => some ⟨0,0⟩
  | .unsupported .., [⟨.parseStart,a⟩,⟨.parseEnd,b⟩,⟨.renderStart,c⟩,⟨.renderEnd,d⟩] =>
    if ordered a b c d then some ⟨Clock.millis a b,Clock.millis c d⟩ else none
  | _,_ => none

inductive Timing : FrontendFailure → List Clock.Event → Elapsed → Prop where
  | malformed (s e a) : Timing (.input s e) [⟨.parseStart,a⟩] ⟨0,0⟩
  | unsupported (s e) {a b c d} (ok : ordered a b c d) :
    Timing (.unsupported s e) [⟨.parseStart,a⟩,⟨.parseEnd,b⟩,⟨.renderStart,c⟩,⟨.renderEnd,d⟩]
      ⟨Clock.millis a b,Clock.millis c d⟩

theorem read_time_iff {failure : FrontendFailure} {events : List Clock.Event} {time : Elapsed} :
    readTime failure events = some time ↔ Timing failure events time := by
  constructor
  · intro ok
    unfold readTime at ok
    split at ok
    · cases ok; constructor
    · split at ok
      · cases ok; constructor; assumption
      · contradiction
    · contradiction
  · intro ok
    cases ok with
    | malformed => rfl
    | unsupported _ _ h => simp [readTime,h]

def clockArity : FrontendFailure → Nat
  | .input .. => 1
  | .unsupported .. => 4

theorem no_unread_suffix {failure : FrontendFailure} {events rest : List Clock.Event}
    {time : Elapsed} (seenTime : readTime failure events = some time) (extra : rest ≠ []) :
    readTime failure (events ++ rest) = none := by
  have arity {ev t} (ok : readTime failure ev = some t) :
      ev.length = clockArity failure := by
    cases read_time_iff.mp ok <;> rfl
  cases h : readTime failure (events ++ rest) with
  | none => rfl
  | some =>
    have size := (arity h).trans (arity seenTime).symm
    simp at size
    contradiction

theorem total_fits {failure : FrontendFailure} {events : List Clock.Event}
    {time : Elapsed} (ok : readTime failure events = some time) (opts : Options) :
    MatchJSON.sum (time.options opts).phases (time.options opts).rendering < 2 ^ 128 := by
  cases read_time_iff.mp ok with
  | malformed => exact (by decide : 0 < 2 ^ 128)
  | unsupported _ _ h => exact h.2.2.2

def early (p : Program cli) (ctx : Canonical.Context) (program : Pipeline.Program ctx.pin.mir)
    (x : Request) (events : List Clock.Event) : Option (FrontendFailure × Trace) := do
  let .error failure ← Trust.ClassEscape.read program.parser ctx.cfg x | none
  let time ← readTime failure events
  return (failure,play ctx.io (diagnostic p ctx.cfg x (time.options ctx.options) failure))

theorem first_iff (ctx : Canonical.Context) (program : Pipeline.Program ctx.pin.mir)
    (x : Request) (failure : FrontendFailure) (width : Observed.InRange x) :
    Trust.ClassEscape.read program.parser ctx.cfg x = some (.error failure) ↔
      Diagnostics.FirstFailure ctx.cfg x failure := by
  rw [Trust.ClassEscape.read_exact _ _ _ _ program.same]
  cases x with
  | empty t =>
    cases h : Parse.run ctx.cfg t <;>
      simp [Trust.Frontend.read,Trust.RecursiveParser.parse_exact _ _ t width,h,
        Diagnostics.FirstFailure,eq_comm]
  | pair k l r =>
    obtain ⟨wl,wr⟩ := width
    cases left : Parse.run ctx.cfg l <;> cases right : Parse.run ctx.cfg r <;>
      simp [Trust.Frontend.read,Trust.RecursiveParser.parse_exact _ _ l wl,
        Trust.RecursiveParser.parse_exact _ _ r wr,left,right,Diagnostics.FirstFailure,eq_comm]

theorem early_iff (p : Program cli) (ctx : Canonical.Context)
    (program : Pipeline.Program ctx.pin.mir) (x : Request) (events : List Clock.Event)
    (failure : FrontendFailure) (trace : Trace) (width : Observed.InRange x) :
    early p ctx program x events = some (failure,trace) ↔
      Diagnostics.FirstFailure ctx.cfg x failure ∧
      ∃ time, Timing failure events time ∧
        trace = play ctx.io (Diagnostics.publication ctx.cfg x (time.options ctx.options) failure) := by
  rw [← first_iff ctx program x failure width]
  constructor
  · intro ok
    obtain ⟨result,read,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases result with
    | ok => contradiction
    | error e =>
      obtain ⟨time,elapsed,ok⟩ := Option.bind_eq_some_iff.mp ok
      cases ok
      exact ⟨read,time,read_time_iff.mp elapsed,by rw [diagnostic_exact]⟩
  · rintro ⟨read,time,elapsed,rfl⟩
    simp [early,read,read_time_iff.mpr elapsed,diagnostic_exact]

theorem early_sound (p : Program cli) (ctx : Canonical.Context)
    (program : Pipeline.Program ctx.pin.mir) (x : Request) (events : List Clock.Event)
    (failure : FrontendFailure) (trace : Trace) (width : Observed.InRange x)
    (ok : early p ctx program x events = some (failure,trace)) :
    Pipeline.analyze ctx program x = some (.frontend failure) ∧
    Diagnostics.FirstFailure ctx.cfg x failure ∧
    ∃ time, readTime failure events = some time ∧
      MatchJSON.sum (time.options ctx.options).phases (time.options ctx.options).rendering < 2 ^ 128 ∧
      seen trace = diagnosticResult ctx.cfg x (time.options ctx.options) ctx.io failure := by
  obtain ⟨first,time,elapsed,rfl⟩ := (early_iff p ctx program x events failure trace width).mp ok
  have parsed := (first_iff ctx program x failure width).mpr first
  rw [Trust.ClassEscape.read_exact _ _ _ _ program.same] at parsed
  have read := read_time_iff.mpr elapsed
  refine ⟨?_,first,time,read,total_fits read _,?_⟩
  · rw [Pipeline.analyze_exact]
    exact SourceProcess.frontend_error parsed
  · rw [← diagnostic_exact p,diagnostic_seen]


/-! Link diagnostic execution to one capture. Read the actual operand
labels from unsupported_report's argument registers. Syntax errors carry the
parser's side, but no literal side argument is sent to stderr. -/

structure Labels where
  left : Side
  right : Side
  unary : Side
  deriving DecidableEq

def labels : Labels := ⟨.left,.right,.regex⟩

def readSide (lines : List String) (b : Pin.Body) (pc reg : Nat) : Option Side := do
  let source ← b.select lines
  let block ← (Pin.Block.mk pc "").select (rows source)
  let pre := "        _" ++ toString reg ++ " = const \""
  let literal ← literalBetween (← uniqueLine (rows block) pre) pre "\";"
  match literal with
  | "regex" => some .regex
  | "left" => some .left
  | "right" => some .right
  | _ => none

def readLabels (mir : String) : Option Labels := do
  let source := rows mir
  let binary :: unary :: _ := Diagnostics.diagnosticBodies | none
  let read (binary unary : Pin.Body) : Option Labels := do
    return ⟨← readSide source binary 16 29,← readSide source binary 25 44,← readSide source unary 7 16⟩
  read binary unary <|> (do
    let bin ← Fix04.PublicPin.pinBodies.find? (·.first == 73830)
    let one ← Fix04.PublicPin.pinBodies.find? (·.first == 74374)
    guard (bin.check source && one.check source)
    read {binary with first := bin.first} {unary with first := one.first})

def Labels.apply (s : Labels) : FrontendFailure → FrontendFailure
  | .input side e => .input side e
  | .unsupported .left e => .unsupported s.left e
  | .unsupported .right e => .unsupported s.right e
  | .unsupported .regex e => .unsupported s.unary e

theorem labels_id (failure : FrontendFailure) : labels.apply failure = failure := by
  cases failure with
  | input => rfl
  | unsupported side _ => cases side <;> rfl

structure Linked (cap : Canonical.Capture) (cli : String) where
  output : Program cli
  pipeline : Pipeline.Program cap.mir
  same : cap.files.builtin.publicFiles.cli = cli.toUTF8
  sides : Labels
  selected : readLabels cap.mir = some sides
  expected : sides = labels
  blocks : Diagnostics.check cap.mir = true

def link (cap : Canonical.Capture) (p : Program cli) (program : Pipeline.Program cap.mir) :
    Option (Linked cap cli) :=
  if same : cap.files.builtin.publicFiles.cli = cli.toUTF8 then
    match selected : readLabels cap.mir with
    | none => none
    | some sides =>
      if expected : sides = labels then
        if blocks : Diagnostics.check cap.mir = true then
          some ⟨p,program,same,sides,selected,expected,blocks⟩
        else none
      else none
  else none

theorem link_iff (cap : Canonical.Capture) (p : Program cli) (program : Pipeline.Program cap.mir) :
    (∃ result, link cap p program = some result) ↔
      cap.files.builtin.publicFiles.cli = cli.toUTF8 ∧ readLabels cap.mir = some labels ∧
      Diagnostics.check cap.mir = true := by
  constructor
  · rintro ⟨result,_⟩
    exact ⟨result.same,result.expected ▸ result.selected,result.blocks⟩
  · rintro ⟨same,rowsAgree,blocks⟩
    unfold link
    split
    · split
      · grind
      · rename_i sides read
        have eq := Option.some.inj (read.symm.trans rowsAgree)
        simp [eq]
    · contradiction

def dispatch (ctx : Canonical.Context) (linked : Linked ctx.pin cli)
    (args : List String) (events : List Clock.Event) : Option Diagnostics.Result := do
  let x ← Dispatch.read args
  let .error raw ← Trust.ClassEscape.read linked.pipeline.parser ctx.cfg x | none
  let failure := linked.sides.apply raw
  let time ← readTime failure events
  return ⟨x,failure,play ctx.io (diagnostic linked.output ctx.cfg x (time.options ctx.options) failure)⟩

theorem dispatch_eq (ctx : Canonical.Context) (linked : Linked ctx.pin cli)
    (args : List String) (events : List Clock.Event) (result : Diagnostics.Result) :
    dispatch ctx linked args events = some result ↔
      args = Dispatch.tokens result.request ∧
      early linked.output ctx linked.pipeline result.request events = some (result.failure,result.trace) := by
  rcases result with ⟨x,failure,trace⟩
  simp only [dispatch,early,linked.expected,labels_id]
  constructor
  · intro ok
    obtain ⟨item,read,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨outcome,parse,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases outcome with
    | ok => contradiction
    | error e =>
      obtain ⟨time,clock,ok⟩ := Option.bind_eq_some_iff.mp ok
      cases ok
      exact ⟨(Dispatch.read_exact ..).mp read,by simp [parse,clock]⟩
  · rintro ⟨rfl,ok⟩
    obtain ⟨outcome,parse,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases outcome with
    | ok => contradiction
    | error e =>
      obtain ⟨time,clock,ok⟩ := Option.bind_eq_some_iff.mp ok
      cases ok
      simp [Dispatch.read_tokens,parse,clock]

/-- Relate the byte-producing program back to the existing checked source
route, deriving the exact phase arguments that it previously received from
outside. No assumption about delivery is needed. -/
theorem dispatch_iff (ctx : Canonical.Context) (linked : Linked ctx.pin cli)
    (args : List String) (events : List Clock.Event) (result : Diagnostics.Result)
    (width : Observed.InRange result.request) :
    dispatch ctx linked args events = some result ↔
      ∃ time, Timing result.failure events time ∧
        Diagnostics.process ctx.pin.mir ctx.route ctx.cfg ctx.first ctx.second ctx.clock
          args (time.options ctx.options) ctx.io = some result := by
  rw [dispatch_eq,early_iff _ _ _ _ _ _ _ width]
  constructor
  · rintro ⟨tokens,failed,time,timing,trace⟩
    exact ⟨time,timing,Diagnostics.process_iff.mpr
      ⟨linked.blocks,(gate_exact ..).mpr ⟨ctx.pin.checked,ctx.accepted⟩,tokens,failed,trace⟩⟩
  · rintro ⟨time,timing,ran⟩
    obtain ⟨_,_,tokens,failed,trace⟩ := Diagnostics.process_iff.mp ran
    exact ⟨tokens,failed,time,timing,trace⟩

/-! The benchmark expander and Clap are services. Expansion runs on the
rewritten vector. Its error bypasses Clap, configuration and analysis.
Only successful parsing of a relation request enters this continuation. -/

abbrev Expand := List String → Except String (Option (List String))
abbrev Continue := Startup.Parsed → NativeConfig → Script

def launch (p : Program cli) (expand : Expand) (svc : Startup.Services) (args : List String)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : MatchRelG3CliEndpoint.Format I S)
    (next : Continue) : Script :=
  let rewritten := Argv.rewrite args
  match expand rewritten with
  | .error msg => fileError p msg
  | .ok expanded =>
    match svc.parseFrom (expanded.getD rewritten) with
    | none => .unavailable
    | some fields =>
      match startup p fields.options fs fmt with
      | .error reject => reject
      | .ok (cfg,header) =>
        withHeader p fields.options.printConfig header (fun _ => next fields cfg)

theorem launch_file (p : Program cli) (expand : Expand) (svc : Startup.Services) (args : List String)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : MatchRelG3CliEndpoint.Format I S)
    (next : Continue) (io : Emit.Service) (msg : String)
    (bad : expand (Argv.rewrite args) = .error msg) :
    seen (play io (launch p expand svc args fs fmt next)) =
      commit false 2 (msg ++ "\n").toUTF8 (io .diagnostic (msg ++ "\n").toUTF8) := by
  simp only [launch,bad]
  exact file_error p msg io

theorem launch_expanded (p : Program cli) (expand : Expand) (svc : Startup.Services)
    (args replacement : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (fmt : MatchRelG3CliEndpoint.Format I S) (next : Continue)
    (ok : expand (Argv.rewrite args) = .ok (some replacement)) :
    launch p expand svc args fs fmt next =
      match svc.parseFrom replacement with
      | none => .unavailable
      | some fields =>
        match startup p fields.options fs fmt with
        | .error reject => reject
        | .ok (cfg,header) =>
          withHeader p fields.options.printConfig header (fun _ => next fields cfg) := by
  simp only [launch,ok]
  rfl

theorem launch_ordinary (p : Program cli) (expand : Expand) (svc : Startup.Services)
    (args : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (fmt : MatchRelG3CliEndpoint.Format I S) (next : Continue)
    (ordinary : expand (Argv.rewrite args) = .ok none)
    (noFile : (Argv.pathToProbe (Argv.rewrite args)).any svc.isFile = false) :
    launch p expand svc args fs fmt next =
      match Startup.start svc args fs fmt with
      | none => .unavailable
      | some (.error e) => Emit.reject e.code e.err
      | some (.ok (fields,cfg,header)) =>
        withHeader p fields.options.printConfig header (fun _ => next fields cfg) := by
  simp only [launch,ordinary,Option.getD_none,Startup.start,Startup.decode,noFile,
    Bool.false_eq_true,↓reduceIte]
  cases svc.parseFrom (Argv.rewrite args) with
  | none => rfl
  | some fields =>
    simp only [startup_exact,Bind.bind,Option.bind]
    cases Config.startup (Startup.configInput fields.options) fs fmt with
    | error => rfl
    | ok value => cases value; rfl

theorem launch_rejected (p : Program cli) (expand : Expand) (svc : Startup.Services)
    (args : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (fmt : MatchRelG3CliEndpoint.Format I S) (next : Continue)
    (io : Emit.Service) (e : MatchCLI.Process)
    (ordinary : expand (Argv.rewrite args) = .ok none)
    (noFile : (Argv.pathToProbe (Argv.rewrite args)).any svc.isFile = false)
    (bad : Startup.start svc args fs fmt = some (.error e)) :
    seen (play io (launch p expand svc args fs fmt next)) =
      commit false e.code e.err (io .diagnostic e.err) := by
  rw [launch_ordinary p expand svc args fs fmt next ordinary noFile,bad]
  exact rejection _ _ _

theorem launch_output (p : Program cli) (expand : Expand) (svc : Startup.Services)
    (args : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (fmt : MatchRelG3CliEndpoint.Format I S) (next : Continue)
    (io : Emit.Service) (fields : Startup.Parsed) (cfg : NativeConfig) (header : ByteArray)
    (ordinary : expand (Argv.rewrite args) = .ok none)
    (noFile : (Argv.pathToProbe (Argv.rewrite args)).any svc.isFile = false)
    (ready : Startup.start svc args fs fmt = some (.ok (fields,cfg,header))) :
    seen (play io (launch p expand svc args fs fmt next)) =
      if fields.options.printConfig then
        match (io .header header).fault with
        | some f => ⟨.abort f,(io .header header).bytes header,ByteArray.empty⟩
        | none => prepend ((io .header header).bytes header) (seen (play io (next fields cfg)))
      else seen (play io (next fields cfg)) := by
  rw [launch_ordinary p expand svc args fs fmt next ordinary noFile,ready]
  cases print : fields.options.printConfig with
  | false => simp [withHeader,print]
  | true =>
    cases h : io .header header <;>
      simp [withHeader,print,p.checked,canonical,play,Emit.response,h,Receipt.fault,
        Trace.push,seen,stream,Site.channel,prepend]

end RegexRel.SourceRelation.Checked.Delivery
