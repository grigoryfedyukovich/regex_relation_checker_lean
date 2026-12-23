module

public import RegexRel.SourceRelation.Checked.HeaderRoute
public import RegexRel.SourceRelation.Checked.CliFix04
public import RegexRel.SourceMatch.Trust.LexicalRoute

/-! Configuration startup executes first-party file selection, error construction,
validation and the outer diagnostic format. The file, typed TOML entries,
platform path rendering and nested error display still come from the existing
services. The ordinary argument reader and serializer retain their respective
contracts. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.StartupRoute

open SourceMatch
open SourceMatch.Trust.Parser (uniqueLine literalBetween)
open MatchRelG3ConfigFile (Services Failure ParseFailure deserialize)
open MatchRelG3CliEndpoint (Options Format wordMax)
open MatchRelG3RawNfa (NativeConfig)
open RegexConfig (Error)

/-- Select the unique function or promoted constant by its complete signature.
The required block sequence ends at the enclosing body close. CLI block
position can move after a preceding body changes. -/
structure Body where
  signature : String
  blocks : String

def Body.select (site : Body) (rows : List String) : Option (List String) := do
  if rows.count site.signature != 1 then none else
    let _ :: tail := rows.dropWhile (· != site.signature) | none
    let blocks := tail.dropWhile SourceMatch.PublicPin.preamble
    let close := blocks.dropWhile (· != "}")
    if close.isEmpty then none else some (blocks.takeWhile (· != "}"))

def Body.check (site : Body) (rows : List String) : Bool :=
  site.select rows == some ((Artifact.rows site.blocks).dropLast)

def selectConfig : Body :=
  ⟨r###"fn load_config(_1: Option<&Path>) -> Result<Config, ConfigError> {"###, r###"    bb0: {
        _2 = discriminant(_1);
        switchInt(move _2) -> [1: bb1, 0: bb2, otherwise: bb9];
    }

    bb1: {
        _3 = copy ((_1 as Some).0: &std::path::Path);
        _0 = Config::load_raw(copy _3) -> [return: bb8, unwind unreachable];
    }

    bb2: {
        _5 = const "regexrel.toml";
        _4 = Path::new::<str>(move _5) -> [return: bb3, unwind unreachable];
    }

    bb3: {
        _6 = Path::is_file(copy _4) -> [return: bb4, unwind unreachable];
    }

    bb4: {
        switchInt(move _6) -> [0: bb6, otherwise: bb5];
    }

    bb5: {
        _0 = Config::load_raw(copy _4) -> [return: bb8, unwind unreachable];
    }

    bb6: {
        _7 = <Config as Default>::default() -> [return: bb7, unwind unreachable];
    }

    bb7: {
        _0 = Result::<Config, ConfigError>::Ok(move _7);
        goto -> bb8;
    }

    bb8: {
        return;
    }

    bb9: {
        unreachable;
    }
"###⟩

def defaultConfig : Body :=
  ⟨r###"fn config::<impl at src/config.rs:49:1: 49:24>::default() -> Config {"###, r###"    bb0: {
        _1 = Alphabet::Ascii;
        _0 = Config { alphabet: move _1, max_product_states: const 100000_usize, timeout_ms: const 5000_u64, max_repeat: const 1000_usize, dot_matches_newline: const false, ci_exit_code: const 10_i32 };
        return;
    }
"###⟩

def errorDisplay : Body :=
  ⟨r###"fn config::<impl at src/config.rs:62:17: 62:22>::fmt(_1: &ConfigError, _2: &mut Formatter<'_>) -> Result<(), std::fmt::Error> {"###, r###"    bb0: {
        _3 = discriminant((*_1));
        switchInt(move _3) -> [0: bb7, 1: bb6, 2: bb5, 3: bb4, 4: bb3, 5: bb2, otherwise: bb1];
    }

    bb1: {
        unreachable;
    }

    bb2: {
        _43 = const "timeout_ms must be greater than zero";
        _0 = Formatter::<'_>::write_str(copy _2, move _43) -> [return: bb18, unwind unreachable];
    }

    bb3: {
        _42 = const "max_repeat must be greater than zero";
        _0 = Formatter::<'_>::write_str(copy _2, move _42) -> [return: bb18, unwind unreachable];
    }

    bb4: {
        _41 = const "max_product_states must be greater than zero";
        _0 = Formatter::<'_>::write_str(copy _2, move _41) -> [return: bb18, unwind unreachable];
    }

    bb5: {
        _40 = const "ci_exit_code must be between 1 and 255";
        _0 = Formatter::<'_>::write_str(copy _2, move _40) -> [return: bb18, unwind unreachable];
    }

    bb6: {
        _22 = &(((*_1) as Parse).0: std::string::String);
        _23 = &(((*_1) as Parse).1: toml::de::Error);
        _26 = &_22;
        _25 = <&std::string::String as thiserror::__private20::AsDisplay<'_>>::as_display(move _26) -> [return: bb13, unwind unreachable];
    }

    bb7: {
        _4 = &(((*_1) as Read).0: std::string::String);
        _5 = &(((*_1) as Read).1: std::io::Error);
        _8 = &_4;
        _7 = <&std::string::String as thiserror::__private20::AsDisplay<'_>>::as_display(move _8) -> [return: bb8, unwind unreachable];
    }

    bb8: {
        _10 = &_5;
        _9 = <&std::io::Error as thiserror::__private20::AsDisplay<'_>>::as_display(move _10) -> [return: bb9, unwind unreachable];
    }

    bb9: {
        _6 = (move _7, move _9);
        _11 = copy (_6.0: &std::string::String);
        _12 = copy (_6.1: &std::io::Error);
        _15 = &_11;
        _16 = &_12;
        _14 = (move _15, move _16);
        _44 = no_retag copy (_14.0: &&std::string::String);
        _18 = core::fmt::rt::Argument::<'_>::new_display::<&std::string::String>(copy _44) -> [return: bb10, unwind unreachable];
    }

    bb10: {
        _45 = no_retag copy (_14.1: &&std::io::Error);
        _19 = core::fmt::rt::Argument::<'_>::new_display::<&std::io::Error>(copy _45) -> [return: bb11, unwind unreachable];
    }

    bb11: {
        _17 = [move _18, move _19];
        _20 = const b"\x1dfailed to read configuration \xc0\x02: \xc0\x00";
        _21 = &_17;
        _13 = Arguments::<'_>::new::<36, 2>(move _20, copy _21) -> [return: bb12, unwind unreachable];
    }

    bb12: {
        _0 = Formatter::<'_>::write_fmt(copy _2, move _13) -> [return: bb18, unwind unreachable];
    }

    bb13: {
        _28 = &_23;
        _27 = <&toml::de::Error as thiserror::__private20::AsDisplay<'_>>::as_display(move _28) -> [return: bb14, unwind unreachable];
    }

    bb14: {
        _24 = (move _25, move _27);
        _29 = copy (_24.0: &std::string::String);
        _30 = copy (_24.1: &toml::de::Error);
        _33 = &_29;
        _34 = &_30;
        _32 = (move _33, move _34);
        _46 = no_retag copy (_32.0: &&std::string::String);
        _36 = core::fmt::rt::Argument::<'_>::new_display::<&std::string::String>(copy _46) -> [return: bb15, unwind unreachable];
    }

    bb15: {
        _47 = no_retag copy (_32.1: &&toml::de::Error);
        _37 = core::fmt::rt::Argument::<'_>::new_display::<&toml::de::Error>(copy _47) -> [return: bb16, unwind unreachable];
    }

    bb16: {
        _35 = [move _36, move _37];
        _38 = const b"\x16invalid configuration \xc0\x02: \xc0\x00";
        _39 = &_35;
        _31 = Arguments::<'_>::new::<29, 2>(move _38, copy _39) -> [return: bb17, unwind unreachable];
    }

    bb17: {
        _0 = Formatter::<'_>::write_fmt(copy _2, move _31) -> [return: bb18, unwind unreachable];
    }

    bb18: {
        return;
    }
"###⟩

def loadRaw : Body :=
  ⟨r###"fn config::<impl at src/config.rs:84:1: 84:12>::load_raw(_1: &Path) -> Result<Config, ConfigError> {"###, r###"    bb0: {
        _5 = std::fs::read_to_string::<&Path>(copy _1) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _6 = {closure@src/config.rs:94:57: 94:65} { path: copy _1 };
        _4 = Result::<std::string::String, std::io::Error>::map_err::<ConfigError, {closure@src/config.rs:94:57: 94:65}>(move _5, move _6) -> [return: bb2, unwind unreachable];
    }

    bb2: {
        _3 = <Result<std::string::String, ConfigError> as Try>::branch(move _4) -> [return: bb3, unwind unreachable];
    }

    bb3: {
        _7 = discriminant(_3);
        switchInt(move _7) -> [0: bb5, 1: bb6, otherwise: bb4];
    }

    bb4: {
        unreachable;
    }

    bb5: {
        _9 = move ((_3 as Continue).0: std::string::String);
        _2 = move _9;
        _12 = &_2;
        _11 = <std::string::String as Deref>::deref(copy _12) -> [return: bb7, unwind unreachable];
    }

    bb6: {
        _8 = move ((_3 as Break).0: std::result::Result<!, config::ConfigError>);
        _0 = <Result<Config, ConfigError> as FromResidual<Result<!, ConfigError>>>::from_residual(copy _8) -> [return: bb10, unwind unreachable];
    }

    bb7: {
        _10 = toml::from_str::<Config>(copy _11) -> [return: bb8, unwind unreachable];
    }

    bb8: {
        _13 = {closure@src/config.rs:98:43: 98:51} { path: copy _1 };
        _0 = Result::<Config, toml::de::Error>::map_err::<ConfigError, {closure@src/config.rs:98:43: 98:51}>(move _10, move _13) -> [return: bb9, unwind unreachable];
    }

    bb9: {
        drop(_2) -> [return: bb10, unwind unreachable];
    }

    bb10: {
        return;
    }
"###⟩

def readErrorClosure : Body :=
  ⟨r###"fn config::<impl at src/config.rs:84:1: 84:12>::load_raw::{closure#0}(_1: {closure@src/config.rs:94:57: 94:65}, _2: std::io::Error) -> ConfigError {"###, r###"    bb0: {
        _6 = no_retag copy (_1.0: &std::path::Path);
        _5 = Path::display(copy _6) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _4 = &_5;
        _3 = <std::path::Display<'_> as ToString>::to_string(move _4) -> [return: bb2, unwind unreachable];
    }

    bb2: {
        _0 = ConfigError::Read { path: move _3, source: copy _2 };
        return;
    }
"###⟩

def parseErrorClosure : Body :=
  ⟨r###"fn config::<impl at src/config.rs:84:1: 84:12>::load_raw::{closure#1}(_1: {closure@src/config.rs:98:43: 98:51}, _2: toml::de::Error) -> ConfigError {"###, r###"    bb0: {
        _6 = no_retag copy (_1.0: &std::path::Path);
        _5 = Path::display(copy _6) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _4 = &_5;
        _3 = <std::path::Display<'_> as ToString>::to_string(move _4) -> [return: bb2, unwind unreachable];
    }

    bb2: {
        _0 = ConfigError::Parse { path: move _3, source: copy _2 };
        return;
    }
"###⟩

def validateConfig : Body :=
  ⟨r###"fn config::<impl at src/config.rs:84:1: 84:12>::validate(_1: Config) -> Result<Config, ConfigError> {"###, r###"    bb0: {
        _3 = const config::Config::validate::promoted[0];
        _4 = &(_1.5: i32);
        _2 = std::ops::RangeInclusive::<i32>::contains::<i32>(move _3, copy _4) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        switchInt(move _2) -> [0: bb3, otherwise: bb2];
    }

    bb2: {
        _7 = copy (_1.1: usize);
        _6 = Eq(move _7, const 0_usize);
        switchInt(move _6) -> [0: bb5, otherwise: bb4];
    }

    bb3: {
        _5 = ConfigError::InvalidExitCode;
        _0 = Result::<Config, ConfigError>::Err(move _5);
        goto -> bb10;
    }

    bb4: {
        _8 = ConfigError::InvalidStateLimit;
        _0 = Result::<Config, ConfigError>::Err(move _8);
        goto -> bb10;
    }

    bb5: {
        _10 = copy (_1.3: usize);
        _9 = Eq(move _10, const 0_usize);
        switchInt(move _9) -> [0: bb7, otherwise: bb6];
    }

    bb6: {
        _11 = ConfigError::InvalidRepeatLimit;
        _0 = Result::<Config, ConfigError>::Err(move _11);
        goto -> bb10;
    }

    bb7: {
        _13 = copy (_1.2: u64);
        _12 = Eq(move _13, const 0_u64);
        switchInt(move _12) -> [0: bb9, otherwise: bb8];
    }

    bb8: {
        _14 = ConfigError::InvalidTimeout;
        _0 = Result::<Config, ConfigError>::Err(move _14);
        goto -> bb10;
    }

    bb9: {
        _0 = Result::<Config, ConfigError>::Ok(copy _1);
        goto -> bb10;
    }

    bb10: {
        return;
    }
"###⟩

def exitRange : Body :=
  ⟨r###"const config::<impl at src/config.rs:84:1: 84:12>::validate::promoted[0]: &std::ops::RangeInclusive<i32> = {"###, r###"    bb0: {
        _1 = std::ops::RangeInclusive::<i32>::new(const 1_i32, const 255_i32) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _0 = &_1;
        return;
    }
"###⟩

def loadErrorWrapper : Body :=
  ⟨r###"fn run::{closure#0}(_1: {closure@src/main.rs:464:18: 464:25}, _2: ConfigError) -> (u8, std::string::String) {"###, r###"    bb0: {
        _7 = &_2;
        _6 = (move _7,);
        _12 = no_retag copy (_6.0: &regexrel::config::ConfigError);
        _9 = core::fmt::rt::Argument::<'_>::new_display::<ConfigError>(copy _12) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _8 = [move _9];
        _10 = const b"\x15configuration error: \xc0\x00";
        _11 = &_8;
        _5 = Arguments::<'_>::new::<24, 1>(move _10, copy _11) -> [return: bb2, unwind unreachable];
    }

    bb2: {
        _4 = format(move _5) -> [return: bb3, unwind unreachable];
    }

    bb3: {
        _3 = must_use::<std::string::String>(move _4) -> [return: bb4, unwind unreachable];
    }

    bb4: {
        _0 = (const INPUT_ERROR_EXIT, move _3);
        drop(_2) -> [return: bb5, unwind unreachable];
    }

    bb5: {
        return;
    }
"###⟩

def validationErrorWrapper : Body := {loadErrorWrapper with
  signature := r###"fn run::{closure#1}(_1: {closure@src/main.rs:467:18: 467:25}, _2: ConfigError) -> (u8, std::string::String) {"###}

/-- The command caller checks both error continuations before the print
branch. The guarded capture moves the common CLI drop and return by one
label while leaving this prefix and the dropped operand aligned. -/
def runStartup : Body :=
  ⟨r###"fn run(_1: Cli) -> Result<u8, (u8, std::string::String)> {"###, r###"    bb0: {
        _7 = &(_1.0: std::option::Option<std::path::PathBuf>);
        _6 = Option::<PathBuf>::as_deref(move _7) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _5 = load_config(move _6) -> [return: bb2, unwind unreachable];
    }

    bb2: {
        _4 = Result::<Config, ConfigError>::map_err::<(u8, std::string::String), {closure@src/main.rs:464:18: 464:25}>(move _5, const ZeroSized: {closure@src/main.rs:464:18: 464:25}) -> [return: bb3, unwind unreachable];
    }

    bb3: {
        _3 = <Result<Config, (u8, std::string::String)> as Try>::branch(move _4) -> [return: bb4, unwind unreachable];
    }

    bb4: {
        _8 = discriminant(_3);
        switchInt(move _8) -> [0: bb6, 1: bb7, otherwise: bb5];
    }

    bb5: {
        unreachable;
    }

    bb6: {
        _10 = move ((_3 as Continue).0: regexrel::Config);
        _2 = move _10;
        _12 = &_1;
        _13 = &mut _2;
        _11 = apply_overrides(copy _12, copy _13) -> [return: bb8, unwind unreachable];
    }

    bb7: {
        _9 = move ((_3 as Break).0: std::result::Result<!, (u8, std::string::String)>);
        _0 = <Result<u8, (u8, std::string::String)> as FromResidual<Result<!, (u8, std::string::String)>>>::from_residual(copy _9) -> [return: bb137, unwind unreachable];
    }

    bb8: {
        _17 = move _2;
        _16 = Config::validate(move _17) -> [return: bb9, unwind unreachable];
    }

    bb9: {
        _15 = Result::<Config, ConfigError>::map_err::<(u8, std::string::String), {closure@src/main.rs:467:18: 467:25}>(move _16, const ZeroSized: {closure@src/main.rs:467:18: 467:25}) -> [return: bb10, unwind unreachable];
    }

    bb10: {
        _14 = <Result<Config, (u8, std::string::String)> as Try>::branch(move _15) -> [return: bb11, unwind unreachable];
    }

    bb11: {
        _18 = discriminant(_14);
        switchInt(move _18) -> [0: bb12, 1: bb13, otherwise: bb5];
    }

    bb12: {
        _20 = move ((_14 as Continue).0: regexrel::Config);
        _2 = copy _20;
        _21 = copy (_1.8: bool);
        switchInt(move _21) -> [0: bb23, otherwise: bb14];
    }

    bb13: {
        _19 = move ((_14 as Break).0: std::result::Result<!, (u8, std::string::String)>);
        _0 = <Result<u8, (u8, std::string::String)> as FromResidual<Result<!, (u8, std::string::String)>>>::from_residual(copy _19) -> [return: bb137, unwind unreachable];
    }

"###⟩

def runShape (rows : List String) : Bool :=
  match runStartup.select rows with
  | none => false
  | some body =>
    let layout := fun (dropAt returnAt : Nat) =>
      let startupBlocks := runStartup.blocks.replace "[return: bb137," s!"[return: bb{dropAt},"
      let startupRows := (Artifact.rows startupBlocks).dropLast
      let cleanup := [s!"    bb{dropAt}: " ++ "{",
        s!"        drop(_1) -> [return: bb{returnAt}, unwind unreachable];", "    }", "",
        s!"    bb{returnAt}: " ++ "{", "        return;", "    }"]
      body.take startupRows.length == startupRows &&
        body.drop (body.length - cleanup.length) == cleanup
    layout 137 138 || layout 138 139 ||
      ((CliFix04.checkedCode rows 26049).isSome && layout 135 136)

def libraryBodies : List Body :=
  [defaultConfig, errorDisplay, loadRaw, readErrorClosure, parseErrorClosure, validateConfig, exitRange]

def cliBodies : List Body := [selectConfig, loadErrorWrapper, validationErrorWrapper]

def operand (code : List String) (front back : String) : Option String := do
  literalBetween (← uniqueLine code front) front back

def readDefaults (code : List String) : Option RegexConfig.Config := do
  let alphabet ← operand code "        _1 = Alphabet::" ";"
  let alphabet : Alphabet ← match alphabet with
    | "Ascii" => some .ascii
    | "Unicode" => some .unicode
    | _ => none
  let fields ← operand code "        _0 = Config { alphabet: move _1, " " };"
  let [states, timeout, repetition, dot, exit] := fields.splitOn ", " | none
  let runs ← (← literalBetween states "max_product_states: const " "_usize").toNat?
  let time ← (← literalBetween timeout "timeout_ms: const " "_u64").toNat?
  let count ← (← literalBetween repetition "max_repeat: const " "_usize").toNat?
  let dot ← match dot with
    | "dot_matches_newline: const true" => some true
    | "dot_matches_newline: const false" => some false
    | _ => none
  let status ← (← literalBetween exit "ci_exit_code: const " "_i32").toInt?
  return ⟨alphabet,runs,time,count,dot,status⟩

/-- This formatter layout uses two consecutive default substitutions,
first path and then the nested Display result. Check the two short
literals, their lengths and the final end marker. -/
structure PairFormat where
  leadingText : String
  separator : String
  deriving DecidableEq

def readPair (code : List String) (front : String) (width : Nat) : Option PairFormat := do
  let literal ← operand code front "\";"
  let bytes ← SourceMatch.Trust.LexicalRoute.bytes literal.toList
  if bytes.length != width then none else
    let (leadingText, 192 :: rest) ← SourceMatch.Trust.LexicalRoute.shortLiteral bytes | none
    let (separator, [192, 0]) ← SourceMatch.Trust.LexicalRoute.shortLiteral rest | none
    return ⟨leadingText,separator⟩

def readWrapper (code : List String) : Option String := do
  let literal ← operand code "        _10 = const b\"" "\";"
  let bytes ← SourceMatch.Trust.LexicalRoute.bytes literal.toList
  if bytes.length != 24 then none else
    let (leadingText, [192,0]) ← SourceMatch.Trust.LexicalRoute.shortLiteral bytes | none
    return leadingText

structure Code where
  localFile : String
  defaults : RegexConfig.Config
  exitLower : Int
  exitUpper : Int
  readFormat : PairFormat
  parseFormat : PairFormat
  invalidExit : String
  invalidStates : String
  invalidRepeat : String
  invalidTimeout : String
  loadPrefix : String
  validationPrefix : String
  inputExit : UInt8
  deriving DecidableEq

def readCode (lib cli : List String) : Option Code := do
  let defaults ← readDefaults (← defaultConfig.select lib)
  let localFile ← operand (← selectConfig.select cli) "        _5 = const \"" "\";"
  let bounds ← operand (← exitRange.select lib)
    "        _1 = std::ops::RangeInclusive::<i32>::new(" ") -> [return: bb1, unwind unreachable];"
  let [low,high] := bounds.splitOn ", " | none
  let lower ← (← literalBetween low "const " "_i32").toInt?
  let upper ← (← literalBetween high "const " "_i32").toInt?
  let err ← errorDisplay.select lib
  let inputExit ← (← operand cli "const INPUT_ERROR_EXIT: u8 = const " "_u8;").toNat?
  if 255 < inputExit then none else
    return ⟨localFile,defaults,lower,upper,
      ← readPair err "        _20 = const b\"" 36, ← readPair err "        _38 = const b\"" 29,
      ← operand err "        _40 = const \"" "\";", ← operand err "        _41 = const \"" "\";",
      ← operand err "        _42 = const \"" "\";", ← operand err "        _43 = const \"" "\";",
      ← readWrapper (← loadErrorWrapper.select cli), ← readWrapper (← validationErrorWrapper.select cli),
      UInt8.ofNat inputExit⟩

def expected : Code :=
  ⟨"regexrel.toml",RegexConfig.defaults,1,255,
    ⟨"failed to read configuration ",": "⟩,⟨"invalid configuration ",": "⟩,
    "ci_exit_code must be between 1 and 255","max_product_states must be greater than zero",
    "max_repeat must be greater than zero","timeout_ms must be greater than zero",
    "configuration error: ","configuration error: ",2⟩

structure Program (lib cli : String) where
  code : Code
  libraryShape : libraryBodies.all (·.check (Artifact.rows lib)) = true
  cliShape : cliBodies.all (·.check (Artifact.rows cli)) = true
  callerShape : runShape (Artifact.rows cli) = true
  recovered : readCode (Artifact.rows lib) (Artifact.rows cli) = some code
  exactCode : code = expected

def decode (lib cli : String) : Option (Program lib cli) :=
  let library := Artifact.rows lib
  let executable := Artifact.rows cli
  if h : libraryBodies.all (·.check library) then
    if t : cliBodies.all (·.check executable) then
      if r : runShape executable then
        match q : readCode library executable with
        | none => none
        | some code => if e : code = expected then some ⟨code,h,t,r,q,e⟩ else none
      else none
    else none
  else none

theorem admitted_library {lib cli : String} (p : Program lib cli) {site : Body}
    (covered : site ∈ libraryBodies) :
    site.select (Artifact.rows lib) = some ((Artifact.rows site.blocks).dropLast) := by
  simpa only [Body.check,beq_iff_eq] using List.all_eq_true.mp p.libraryShape site covered

theorem admitted_cli {lib cli : String} (p : Program lib cli) {site : Body}
    (covered : site ∈ cliBodies) :
    site.select (Artifact.rows cli) = some ((Artifact.rows site.blocks).dropLast) := by
  simpa only [Body.check,beq_iff_eq] using List.all_eq_true.mp p.cliShape site covered

def loadPath (fs : Services I S) (path : String) : Config.Load I S :=
  match fs.readText path with
  | .error source => ⟨[.read path],.error (.read (fs.displayPath path) source)⟩
  | .ok contents =>
    match fs.entries contents with
    | .error source => ⟨[.read path,.parse],.error (.parse (fs.displayPath path) (.document source))⟩
    | .ok entries =>
      let returned : Except (Failure I S) RegexConfig.Config := match deserialize wordMax entries with
        | .ok value => .ok value
        | .error source => .error (.parse (fs.displayPath path) (.field contents source))
      ⟨[.read path,.parse,.visit],returned⟩

theorem load_path_exact (fs : Services I S) (path : String) :
    loadPath fs path = Config.loadPath fs path := by
  cases h : fs.readText path with
  | error => simp only [loadPath,Config.loadPath,h]
  | ok contents =>
    cases t : fs.entries contents with
    | error => simp only [loadPath,Config.loadPath,h,t]
    | ok entries =>
      cases result : deserialize wordMax entries <;>
        simp [loadPath,Config.loadPath,h,t,result,Except.mapError]

def load (c : Code) (fs : Services I S) (explicit : Option String) : Config.Load I S :=
  match explicit with
  | some path => loadPath fs path
  | none =>
    if fs.isFile c.localFile then
      let result := loadPath fs c.localFile
      ⟨.probe c.localFile :: result.calls,result.result⟩
    else ⟨[.probe c.localFile,.defaults],.ok c.defaults⟩

theorem load_exact {lib cli : String} (p : Program lib cli) (fs : Services I S)
    (explicit : Option String) :
    load p.code fs explicit = Config.load fs explicit := by
  rw [p.exactCode]
  cases explicit with
  | some path => exact load_path_exact fs path
  | none => simp only [load,Config.load,expected,load_path_exact]

/-- The signed range comes from the promotion. Each later test uses
the config field projected by its block. -/
def validate (c : Code) (value : RegexConfig.Config) : Except Error RegexConfig.Config :=
  if ¬ (c.exitLower ≤ value.ciExitCode ∧ value.ciExitCode ≤ c.exitUpper) then .error .exitCode
  else if value.maxProductStates = 0 then .error .stateLimit
  else if value.maxRepeat = 0 then .error .repeatLimit
  else if value.timeoutMs = 0 then .error .timeout
  else .ok value

theorem validate_exact {lib cli : String} (p : Program lib cli) (value : RegexConfig.Config) :
    validate p.code value = MatchRelG3Config.capturedValidation.run value := by
  rw [p.exactCode,MatchRelG3Config.captured_validation]
  rfl

def detail (c : Code) (fmt : Format I S) : Failure I S → String
  | .read path source => c.readFormat.leadingText ++ path ++ c.readFormat.separator ++ fmt.io source
  | .parse path source => c.parseFormat.leadingText ++ path ++ c.parseFormat.separator ++ fmt.toml source
  | .validation .exitCode => c.invalidExit
  | .validation .stateLimit => c.invalidStates
  | .validation .repeatLimit => c.invalidRepeat
  | .validation .timeout => c.invalidTimeout
  | .validation _ => ""

/-- Both source wrappers use the selected format operand. The diagnostic
write at the established main boundary appends the newline. -/
def refuse (c : Code) (fmt : Format I S) (reason : Failure I S) : MatchCLI.Process :=
  let leadingText := match reason with
    | .validation _ => c.validationPrefix
    | _ => c.loadPrefix
  ⟨c.inputExit, ByteArray.empty, MatchCLI.utf
    (MatchJSON.lit leadingText ++ MatchJSON.lit (detail c fmt reason) ++ ['\n'])⟩

/-- The real visitor failures have only the field constructors. -/
def Displayable : Failure I S → Prop
  | .parse _ (.field _ e) => Config.FieldError e
  | _ => True

theorem refusal_exact {lib cli : String} (p : Program lib cli) (fmt : Format I S)
    (reason : Failure I S) (actual : Displayable reason) :
    refuse p.code fmt reason = Config.rejected fmt reason := by
  rw [p.exactCode]
  cases reason with
  | read => rfl
  | parse _ source =>
    cases source with
    | document => rfl
    | field _ e =>
      cases e <;> first | rfl | (simp [Displayable,Config.FieldError] at actual)
  | validation e => cases e <;> rfl

theorem path_displayable (fs : Services I S) (path : String) {reason : Failure I S}
    (failed : (loadPath fs path).result = .error reason) : Displayable reason := by
  cases read : fs.readText path with
  | error source =>
    simp only [loadPath,read] at failed
    cases failed
    trivial
  | ok contents =>
    cases parsed : fs.entries contents with
    | error source =>
      simp only [loadPath,read,parsed] at failed
      cases failed
      trivial
    | ok entries =>
      cases visited : deserialize wordMax entries with
      | ok value => simp [loadPath,read,parsed,visited] at failed
      | error source =>
        simp only [loadPath,read,parsed,visited] at failed
        cases failed
        exact Config.visitor_error _ _ _ _ _ visited

theorem load_displayable (c : Code) (fs : Services I S) (explicit : Option String)
    {reason : Failure I S} (failed : (load c fs explicit).result = .error reason) :
    Displayable reason := by
  cases explicit with
  | some path => exact path_displayable fs path failed
  | none =>
    by_cases found : fs.isFile c.localFile = true
    · apply path_displayable fs c.localFile
      simpa only [load,found,↓reduceIte] using failed
    · simp [load,found] at failed

/-- The optional stores remain the established entry projection. The
first failed load returns before stores and validation. Validation
returns before the serializer and uses its own configuration wrapper. -/
def startup (c : Code) (stores : Entry.Stores) (o : Options) (fs : Services I S) (fmt : Format I S) :
    Option (Except MatchCLI.Process (NativeConfig × ByteArray)) :=
  match (load c fs o.explicit).result with
  | .error reason => some (.error (refuse c fmt reason))
  | .ok raw => do
    let written ← Entry.applyFields stores o.flags raw
    match validate c written with
    | .error reason => some (.error (refuse c fmt (.validation reason)))
    | .ok result =>
      some ((MatchRelG3Config.executableDisplay o.printConfig result).map
        fun header => (Config.native result,header))

theorem startup_exact {lib cli : String} (p : Program lib cli) {entry : Entry.Program}
    (loaded : Entry.decode cli = some entry) (o : Options) (fs : Services I S) (fmt : Format I S) :
    startup p.code entry.stores o fs fmt = some (Config.startup (Startup.configInput o) fs fmt) := by
  unfold startup Config.startup Config.resolved
  simp only [Startup.configInput]
  have route := load_exact p fs o.explicit
  rw [route]
  cases chosen : (Config.load fs o.explicit).result with
  | error err =>
    have actual := load_displayable p.code fs o.explicit (reason := err) (by rw [route,chosen])
    simp only [Except.bind,refusal_exact p fmt err actual]
  | ok raw =>
    simp only [Entry.writes_exact loaded,Bind.bind,Option.bind_some,Except.bind,validate_exact p]
    cases checked : MatchRelG3Config.capturedValidation.run (Config.writes o.flags raw) with
    | error reason =>
      simp only [Except.mapError,refusal_exact p fmt (.validation reason) (by trivial)]
    | ok => rfl

/-- Execute the checked load and error formatter before handing the printed
configuration and selected command to the existing continuation. -/
def headerStart {pin : Canonical.Capture} (image : CommandTrace.Program pin)
    (p : Program pin.mir image.cli) (svc : Startup.Services) (argv : List String)
    (fs : Services I S) (fmt : Format I S) : Option (Except MatchCLI.Process HeaderRoute.Launch) :=
  if HeaderRoute.serializers pin.mir then do
    let fields ← Entry.read image.entry.args svc argv
    if fields.options.printConfig then
      match ← startup p.code image.entry.stores fields.options fs fmt with
      | .error refusal => some (.error refusal)
      | .ok (cfg,header) =>
        let ci ← HeaderRoute.select image.entry fields cfg
        if h : cfg.alphabet = .ascii ∧ 0 < cfg.cap.toNat then
          some (.ok ⟨⟨⟨fields,cfg,ci⟩,⟨rfl,h⟩⟩,header⟩)
        else none
    else none
  else none

theorem header_start_exact {pin : Canonical.Capture} (image : CommandTrace.Program pin)
    (p : Program pin.mir image.cli) (svc : Startup.Services) (argv : List String)
    (fs : Services I S) (fmt : Format I S) :
    headerStart image p svc argv fs fmt = HeaderRoute.start image svc argv fs fmt := by
  simp only [headerStart,HeaderRoute.start,startup_exact p image.loaded,Bind.bind,Option.bind_some]
  rfl

theorem header_refusal {pin : Canonical.Capture} {pg : GuardedProcess.Program pin}
    {p : Program pin.mir pg.image.cli} {svc argv} {fs : Services I S} {fmt : Format I S}
    {error} (bad : headerStart pg.image p svc argv fs fmt = some (.error error))
    (policy : Resource.LiveStorage.Policy) (limits : RelationEvidence.Schema.Limits)
    (io : Emit.Service) (raw : List ClockSites.Reading) :
    ∃ result, HeaderRoute.run pg policy limits svc argv fs fmt io raw = some result ∧
      result.file = none ∧ Delivery.seen result.trace =
        Delivery.commit false error.code error.err (io .diagnostic error.err) := by
  rw [header_start_exact] at bad
  exact HeaderRoute.run_refusal_seen bad

theorem ordinary_startup {pin : Canonical.Capture} (image : CommandTrace.Program pin)
    (p : Program pin.mir image.cli) (o : Options) (fs : Services I S) (fmt : Format I S) :
    (startup p.code image.entry.stores o fs fmt).map
      (Except.mapError fun t => Emit.reject t.code t.err) =
        some (Delivery.startup image.delivery o fs fmt) := by
  rewrite [Delivery.startup_exact,startup_exact p image.loaded]
  rfl

theorem paired_startup {pin : Canonical.Capture} (pg : GuardedProcess.Program pin)
    (before : Program pin.mir pg.image.cli) (after : Program pin.mir pg.candidate.cli)
    (o : Options) (fs : Services I S) (fmt : Format I S) :
    startup after.code pg.image.entry.stores o fs fmt = startup before.code pg.image.entry.stores o fs fmt := by
  rw [before.exactCode,after.exactCode]

end RegexRel.SourceRelation.Checked.StartupRoute
