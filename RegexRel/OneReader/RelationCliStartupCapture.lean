import RegexRel.OneReader.RelationCliCode
namespace RegexRel.OneReader.RelationCliStartup
open LinkedBodies (Capture)
open ReportHelpers (CheckedBody)
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000
def loadCapture : Capture := ⟨18639,18655,
  "fn load_config(_1: Option<&Path>) -> Result<Config, ConfigError> {",
  [(["_2 = discriminant(_1);"], "switchInt(move _2) -> [1: bb1, 0: bb2, otherwise: bb9];"),
   (["_3 = copy ((_1 as Some).0: &std::path::Path);"], "_0 = Config::load_raw(copy _3) -> [return: bb8, unwind unreachable];"),
   (["_5 = const \"regexrel.toml\";"], "_4 = Path::new::<str>(move _5) -> [return: bb3, unwind unreachable];"),
   ([], "_6 = Path::is_file(copy _4) -> [return: bb4, unwind unreachable];"),
   ([], "switchInt(move _6) -> [0: bb6, otherwise: bb5];"),
   ([], "_0 = Config::load_raw(copy _4) -> [return: bb8, unwind unreachable];"),
   ([], "_7 = <Config as Default>::default() -> [return: bb7, unwind unreachable];"),
   (["_0 = Result::<Config, ConfigError>::Ok(move _7);"], "goto -> bb8;"),
   ([], "return;"),
   ([], "unreachable;")]⟩
def overrideCapture : Capture := ⟨18704,18740,
  "fn apply_overrides(_1: &Cli, _2: &mut Config) -> () {",
  [(["_3 = discriminant(((*_1).1: std::option::Option<AlphabetArg>));"], "switchInt(move _3) -> [1: bb1, 0: bb3, otherwise: bb14];"),
   (["_4 = copy ((((*_1).1: std::option::Option<AlphabetArg>) as Some).0: AlphabetArg);"], "_5 = <AlphabetArg as Into<Alphabet>>::into(copy _4) -> [return: bb2, unwind unreachable];"),
   (["((*_2).0: regexrel::Alphabet) = move _5;"], "goto -> bb3;"),
   (["_6 = discriminant(((*_1).2: std::option::Option<usize>));"], "switchInt(move _6) -> [1: bb4, 0: bb5, otherwise: bb14];"),
   (["_7 = copy ((((*_1).2: std::option::Option<usize>) as Some).0: usize);", "((*_2).1: usize) = copy _7;"], "goto -> bb5;"),
   (["_8 = discriminant(((*_1).3: std::option::Option<u64>));"], "switchInt(move _8) -> [1: bb6, 0: bb7, otherwise: bb14];"),
   (["_9 = copy ((((*_1).3: std::option::Option<u64>) as Some).0: u64);", "((*_2).2: u64) = copy _9;"], "goto -> bb7;"),
   (["_10 = discriminant(((*_1).4: std::option::Option<usize>));"], "switchInt(move _10) -> [1: bb8, 0: bb9, otherwise: bb14];"),
   (["_11 = copy ((((*_1).4: std::option::Option<usize>) as Some).0: usize);", "((*_2).3: usize) = copy _11;"], "goto -> bb9;"),
   (["_12 = discriminant(((*_1).5: std::option::Option<bool>));"], "switchInt(move _12) -> [1: bb10, 0: bb11, otherwise: bb14];"),
   (["_13 = copy ((((*_1).5: std::option::Option<bool>) as Some).0: bool);", "((*_2).4: bool) = copy _13;"], "goto -> bb11;"),
   (["_14 = discriminant(((*_1).10: std::option::Option<i32>));"], "switchInt(move _14) -> [1: bb12, 0: bb13, otherwise: bb14];"),
   (["_15 = copy ((((*_1).10: std::option::Option<i32>) as Some).0: i32);", "((*_2).5: i32) = copy _15;"], "goto -> bb13;"),
   ([], "return;"),
   ([], "unreachable;")]⟩
def alphabetCapture : Capture := ⟨8406,8411,
  "fn <impl at src/main.rs:242:1: 242:36>::from(_1: AlphabetArg) -> Alphabet {",
  [(["_2 = discriminant(_1);"], "switchInt(move _2) -> [0: bb3, 1: bb2, otherwise: bb1];"),
   ([], "unreachable;"),
   (["_0 = Unicode;"], "goto -> bb4;"),
   (["_0 = Ascii;"], "goto -> bb4;"),
   ([], "return;")]⟩
def defaultCapture : Capture := ⟨35584,35588,
  "fn config::<impl at src/config.rs:49:1: 49:24>::default() -> Config {",
  [(["_1 = Alphabet::Ascii;", "_0 = Config { alphabet: move _1, max_product_states: const 100000_usize, timeout_ms: const 5000_u64, max_repeat: const 1000_usize, dot_matches_newline: const false, ci_exit_code: const 10_i32 };"], "return;")]⟩
def validateCapture : Capture := ⟨36201,36218,
  "fn config::<impl at src/config.rs:84:1: 84:12>::validate(_1: Config) -> Result<Config, ConfigError> {",
  [(["_3 = const config::Config::validate::promoted[0];", "_4 = &(_1.5: i32);"], "_2 = std::ops::RangeInclusive::<i32>::contains::<i32>(move _3, copy _4) -> [return: bb1, unwind unreachable];"),
   ([], "switchInt(move _2) -> [0: bb3, otherwise: bb2];"),
   (["_7 = copy (_1.1: usize);", "_6 = Eq(move _7, const 0_usize);"], "switchInt(move _6) -> [0: bb5, otherwise: bb4];"),
   (["_5 = ConfigError::InvalidExitCode;", "_0 = Result::<Config, ConfigError>::Err(move _5);"], "goto -> bb10;"),
   (["_8 = ConfigError::InvalidStateLimit;", "_0 = Result::<Config, ConfigError>::Err(move _8);"], "goto -> bb10;"),
   (["_10 = copy (_1.3: usize);", "_9 = Eq(move _10, const 0_usize);"], "switchInt(move _9) -> [0: bb7, otherwise: bb6];"),
   (["_11 = ConfigError::InvalidRepeatLimit;", "_0 = Result::<Config, ConfigError>::Err(move _11);"], "goto -> bb10;"),
   (["_13 = copy (_1.2: u64);", "_12 = Eq(move _13, const 0_u64);"], "switchInt(move _12) -> [0: bb9, otherwise: bb8];"),
   (["_14 = ConfigError::InvalidTimeout;", "_0 = Result::<Config, ConfigError>::Err(move _14);"], "goto -> bb10;"),
   (["_0 = Result::<Config, ConfigError>::Ok(copy _1);"], "goto -> bb10;"),
   ([], "return;")]⟩
def rangeCapture : Capture := ⟨36280,36284,
  "const config::<impl at src/config.rs:84:1: 84:12>::validate::promoted[0]: &std::ops::RangeInclusive<i32> = {",
  [([], "_1 = std::ops::RangeInclusive::<i32>::new(const 1_i32, const 255_i32) -> [return: bb1, unwind unreachable];"),
   (["_0 = &_1;"], "return;")]⟩
def abstractCapture : Capture := ⟨4705,4709,
  "fn abstraction::<impl at src/abstraction.rs:703:1: 703:47>::with_inner(_1: B) -> AbstractionBackend<B> {",
  [(["_0 = AbstractionBackend::<B> { inner: copy _1, max_abstractions: const 8_usize };"], "return;")]⟩
def promotedCapture : Capture := ⟨17871,17875,
  "const run::promoted[8]: &AutomataBackend = {",
  [(["_1 = AutomataBackend;", "_0 = &_1;"], "return;")]⟩

end RegexRel.OneReader.RelationCliStartup
