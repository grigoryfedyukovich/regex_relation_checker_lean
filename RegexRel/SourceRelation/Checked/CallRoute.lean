module
public import RegexRel.SourceMatch.Fix04.Route

public import RegexRel.SourceRelation.Checked.CommandTrace

/-! Canonical calls from the CLI and the direct library wrappers.
The receiver projection runs through OrientedBackend, the default trait
method and the concrete Automata method. Argument slots denote original
text, borrowed trees and graph identities. A callee consumes its own
arguments and has one return destination. Normal cleanup and the error
continuation have distinct ownership traces. The projection uses the
existing parser, builder, owned workers and validator. It leaves dynamic
dispatch layout, library operations, storage, error formatting and the
clock to their respective contracts. Unsupported branches are not taken
on a successful analysis. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.CallRoute

open SourceMatch
open RelationModel (Request)
open RustSearchMachine (ProductQuery)
open RegexAbsenceCertificate (Prepared)
open RegexScalarCodec (QueryInput)
open MatchRelG3RawNfa (NativeConfig)
open RustNfaBackend (BackendReport)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- Each § in the selected operand grammar consumes a canonical decimal
slot. Static call targets, ownership modes and other fields must match. -/
def scan : List Char → List Char → Option (List Nat)
  | [], [] => some []
  | [], _ => none
  | '§' :: rest, actual => do
    let digits := String.ofList (actual.takeWhile Char.isDigit)
    let number ← digits.toNat?
    if digits != toString number then none else
      return number :: (← scan rest (actual.dropWhile Char.isDigit))
  | _ :: _, [] => none
  | a :: rest, b :: more => if a == b then scan rest more else none

def lines (image : Array String) (spec : List (Nat × String)) : Option (List Nat) :=
  (spec.mapM fun (slot : Nat × String) => do
    let (line,pattern) := slot
    let row ← image[line-1]?
    scan pattern.toList row.toList).map List.flatten

structure Program where
  switches : List Nat
  convert : List Nat
  unary : List Nat
  both : List Nat
  left : List Nat
  diff : List Nat
  resume : List Nat
  ctor : List Nat
  wrapB : List Nat
  wrapU : List Nat
  entryB : List Nat
  entryU : List Nat
  outerB : List Nat
  outerU : List Nat
  forwardB : List Nat
  forwardU : List Nat
  defaultB : List Nat
  defaultU : List Nat
  workerB : List Nat
  workerU : List Nat
  resultB : List Nat
  resultU : List Nat
  okB : List Nat
  errB : List Nat
  okU : List Nat
  errU : List Nat
  statusB : List Nat
  statusU : List Nat
  deriving DecidableEq, Repr

def expected : Program where
  switches := [11, 13, 64, 63, 62, 61, 60, 50, 59, 58, 57, 5, 80, 65, 74, 12, 96, 66, 73, 95, 67, 94, 98, 73, 72, 71, 70, 69, 68, 68, 5]
  convert := [4, 3, 2, 1, 5]
  unary := [0, 104, 74, 105, 106, 97, 83]
  both := [0, 1, 112, 77, 113, 78, 114, 115, 116, 117, 97, 83]
  left := [0, 1, 118, 79, 119, 80, 120, 121, 122, 123, 97, 83]
  diff := [0, 1, 124, 81, 125, 82, 126, 127, 128, 129, 97, 83]
  resume := [102, 84, 101, 85, 86, 87, 5, 133, 109, 88, 132, 134]
  ctor := [4, 1, 2, 3]
  wrapB := [6, 1, 2, 3, 4, 5, 1]
  wrapU := [4, 1, 2, 3, 1]
  entryB := [2, 2, 2, 1, 4, 9, 2, 4, 14, 13, 12, 3, 4, 17, 16, 23, 22, 12, 26, 25, 75, 77]
  entryU := [1, 2, 5, 4, 3, 8, 7, 37]
  outerB := [5, 1, 90, 91, 92, 93, 94, 47]
  outerU := [3, 51, 52, 53, 24]
  forwardB := [1, 4, 3, 2, 1, 0, 9, 2, 3, 4, 5, 6, 7, 5]
  forwardU := [1, 1, 3, 2, 1, 5, 6, 5, 4, 0, 18, 2, 3, 4, 15]
  defaultB := [1, 2, 5, 6, 7, 1]
  defaultU := [1, 3, 4, 1]
  workerB := [2, 3, 4, 5, 1]
  workerU := [2, 3, 1]
  resultB := [1, 96, 97, 89, 4, 49, 78, 5, 48, 100, 1, 101, 102, 49, 99, 50, 51, 52, 12]
  resultU := [55, 50, 2, 21, 38, 3, 25, 58, 59, 26, 57, 27, 28, 29, 3]
  okB := [95, 105, 76, 54, 74, 55, 34, 56, 19, 61]
  errB := [104, 95, 57, 76, 58, 74, 59, 34, 60, 19, 61]
  okU := [54, 62, 36, 31, 5, 34]
  errU := [61, 54, 32, 36, 33, 5, 34]
  statusB := [6, 5, 4, 3, 2, 1, 19, 22, 21, 20, 19, 1, 11, 14, 13, 12, 11, 1]
  statusU := [6, 5, 4, 3, 2, 1]

/-- One-based locations in the admitted MIR pair. The selected sites
cover the Fix 04 construction guards, both wrappers and receiver paths, and the post-call
branch including error cleanup. -/
def candidate (m c : Array String) : Option Program := do
  let library := m.toList
  guard (Pin.analysisBodies.all (·.check library))
  let switches ← lines c [
    (17871,r###"const run::promoted[8]: &AutomataBackend = {"###),
    (17872,r###"    let mut _0: &regexrel::AutomataBackend;"###),
    (17873,r###"    let mut _1: regexrel::AutomataBackend;"###),
    (17875,r###"    bb0: {"###),
    (17876,r###"        _1 = AutomataBackend;"###),
    (17877,r###"        _0 = &_1;"###),
    (17878,r###"        return;"###),
    (17879,r###"    }"###),
    (17880,r###"}"###),
    (26689,r###"    bb49: {"###),
    (26690,r###"        _76 = copy (_1.§: BackendArg);"###),
    (26691,r###"        _77 = copy (_1.§: AbstractionInnerArg);"###),
    (26692,r###"        _75 = (move _76, move _77);"###),
    (26693,r###"        _79 = discriminant((_75.0: BackendArg));"###),
    (26694,r###"        switchInt(move _79) -> [0: bb§, 1: bb§, 2: bb§, 3: bb§, 4: bb§, 5: bb§, 6: bb§, 7: bb§, 8: bb§, otherwise: bb§];"###),
    (26780,r###"    bb64: {"###),
    (26781,r###"        _80 = const run::promoted[8];"###),
    (26782,r###"        _74 = copy _§ as &dyn regexrel::RelationBackend (PointerCoercion(Unsize, Implicit));"###),
    (26783,r###"        goto -> bb§;"###),
    (26786,r###"    bb65: {"###),
    (26787,r###"        _73 = copy _§;"###),
    (26788,r###"        _96 = copy (_1.§: OrientationArg);"###),
    (26789,r###"        _95 = <OrientationArg as Into<Orientation>>::into(move _§) -> [return: bb§, unwind unreachable];"###),
    (26792,r###"    bb66: {"###),
    (26793,r###"        _94 = OrientedBackend::<'_>::new(copy _§, move _§) -> [return: bb§, unwind unreachable];"###),
    (26796,r###"    bb67: {"###),
    (26797,r###"        _98 = &_§;"###),
    (26798,r###"        _97 = copy _§ as &dyn regexrel::RelationBackend (PointerCoercion(Unsize, Implicit));"###),
    (26799,r###"        _103 = discriminant((*_47));"###),
    (26800,r###"        switchInt(move _103) -> [0: bb§, 1: bb§, 2: bb§, 3: bb§, 4: bb§, 5: bb§, 6: bb§, otherwise: bb§];"###)]
  let convert ← lines c [
    (7230,r###"fn <impl at src/main.rs:144:1: 144:42>::from(_1: OrientationArg) -> Orientation {"###),
    (7235,r###"    bb0: {"###),
    (7236,r###"        _2 = discriminant(_1);"###),
    (7237,r###"        switchInt(move _2) -> [0: bb§, 1: bb§, 2: bb§, otherwise: bb§];"###),
    (7240,r###"    bb1: {"###),
    (7241,r###"        unreachable;"###),
    (7244,r###"    bb2: {"###),
    (7245,r###"        _0 = regexrel::Orientation::Auto;"###),
    (7246,r###"        goto -> bb5;"###),
    (7249,r###"    bb3: {"###),
    (7250,r###"        _0 = Reversed;"###),
    (7251,r###"        goto -> bb5;"###),
    (7254,r###"    bb4: {"###),
    (7255,r###"        _0 = Forward;"###),
    (7256,r###"        goto -> bb§;"###),
    (7259,r###"    bb5: {"###),
    (7260,r###"        return;"###),
    (17871,r###"const run::promoted[8]: &AutomataBackend = {"###),
    (17872,r###"    let mut _0: &regexrel::AutomataBackend;"###),
    (17873,r###"    let mut _1: regexrel::AutomataBackend;"###),
    (17875,r###"    bb0: {"###),
    (17876,r###"        _1 = AutomataBackend;"###),
    (17877,r###"        _0 = &_1;"###),
    (17878,r###"        return;"###)]
  let unary ← lines c [
    (26834,r###"    bb73: {"###),
    (26835,r###"        _104 = &(((*_47) as Empty).§: std::string::String);"###),
    (26836,r###"        _105 = <std::string::String as Deref>::deref(copy _§) -> [return: bb§, unwind unreachable];"###),
    (26839,r###"    bb74: {"###),
    (26840,r###"        _106 = &_2;"###),
    (26841,r###"        _102 = analyze_empty_with_backend(copy _§, copy _§, copy _§) -> [return: bb§, unwind unreachable];"###)]
  let both ← lines c [
    (26821,r###"    bb71: {"###),
    (26822,r###"        _112 = &(((*_47) as Overlap).§: std::string::String);"###),
    (26823,r###"        _113 = &(((*_47) as Overlap).§: std::string::String);"###),
    (26824,r###"        _114 = Overlap;"###),
    (26825,r###"        _115 = <std::string::String as Deref>::deref(copy _§) -> [return: bb§, unwind unreachable];"###),
    (26853,r###"    bb77: {"###),
    (26854,r###"        _116 = <std::string::String as Deref>::deref(copy _§) -> [return: bb§, unwind unreachable];"###),
    (26857,r###"    bb78: {"###),
    (26858,r###"        _117 = &_2;"###),
    (26859,r###"        _102 = analyze_binary_with_backend(move _§, copy _§, copy _§, copy _§, copy _§) -> [return: bb§, unwind unreachable];"###)]
  let left ← lines c [
    (26814,r###"    bb70: {"###),
    (26815,r###"        _118 = &(((*_47) as Includes).§: std::string::String);"###),
    (26816,r###"        _119 = &(((*_47) as Includes).§: std::string::String);"###),
    (26817,r###"        _120 = Includes;"###),
    (26818,r###"        _121 = <std::string::String as Deref>::deref(copy _§) -> [return: bb§, unwind unreachable];"###),
    (26862,r###"    bb79: {"###),
    (26863,r###"        _122 = <std::string::String as Deref>::deref(copy _§) -> [return: bb§, unwind unreachable];"###),
    (26866,r###"    bb80: {"###),
    (26867,r###"        _123 = &_2;"###),
    (26868,r###"        _102 = analyze_binary_with_backend(move _§, copy _§, copy _§, copy _§, copy _§) -> [return: bb§, unwind unreachable];"###)]
  let diff ← lines c [
    (26807,r###"    bb69: {"###),
    (26808,r###"        _124 = &(((*_47) as Equivalent).§: std::string::String);"###),
    (26809,r###"        _125 = &(((*_47) as Equivalent).§: std::string::String);"###),
    (26810,r###"        _126 = Equivalent;"###),
    (26811,r###"        _127 = <std::string::String as Deref>::deref(copy _§) -> [return: bb§, unwind unreachable];"###),
    (26871,r###"    bb81: {"###),
    (26872,r###"        _128 = <std::string::String as Deref>::deref(copy _§) -> [return: bb§, unwind unreachable];"###),
    (26875,r###"    bb82: {"###),
    (26876,r###"        _129 = &_2;"###),
    (26877,r###"        _102 = analyze_binary_with_backend(move _§, copy _§, copy _§, copy _§, copy _§) -> [return: bb§, unwind unreachable];"###)]
  let resume ← lines c [
    (26880,r###"    bb83: {"###),
    (26881,r###"        _101 = Result::<regexrel::Report, AnalyzeError>::map_err::<(u8, std::string::String), fn(AnalyzeError) -> (u8, std::string::String) {render_analysis_error}>(move _§, render_analysis_error) -> [return: bb§, unwind unreachable];"###),
    (26884,r###"    bb84: {"###),
    (26885,r###"        _100 = <Result<regexrel::Report, (u8, std::string::String)> as Try>::branch(move _§) -> [return: bb§, unwind unreachable];"###),
    (26888,r###"    bb85: {"###),
    (26889,r###"        _131 = discriminant(_100);"###),
    (26890,r###"        switchInt(move _131) -> [0: bb§, 1: bb§, otherwise: bb§];"###),
    (26893,r###"    bb86: {"###),
    (26894,r###"        _133 = move ((_100 as Continue).0: regexrel::Report);"###),
    (26895,r###"        _99 = move _§;"###),
    (26896,r###"        _134 = copy (_1.6: bool);"###),
    (26897,r###"        switchInt(move _134) -> [0: bb§, otherwise: bb§];"###),
    (26900,r###"    bb87: {"###),
    (26901,r###"        _132 = move ((_100 as Break).0: std::result::Result<!, (u8, std::string::String)>);"###),
    (26902,r###"        _0 = <Result<u8, (u8, std::string::String)> as FromResidual<Result<!, (u8, std::string::String)>>>::from_residual(copy _§) -> [return: bb§, unwind unreachable];"###)]
  let ctor ← lines m [
    (7247,r###"fn analysis::<impl at src/analysis.rs:398:1: 398:29>::new(_1: &dyn RelationBackend, _2: Orientation) -> OrientedBackend<'_> {"###),
    (7254,r###"    bb0: {"###),
    (7255,r###"        _4 = std::option::Option::<OrientationSelection>::None;"###),
    (7256,r###"        _3 = RefCell::<std::option::Option<OrientationSelection>>::new(move _§) -> [return: bb1, unwind unreachable];"###),
    (7259,r###"    bb1: {"###),
    (7260,r###"        _0 = OrientedBackend::<'_> { inner: copy _§, orientation: copy _§, selection: move _§ };"###),
    (7261,r###"        return;"###)]
  let wrapB ← lines m [
    (10687,r###"fn analyze_binary(_1: Query, _2: &str, _3: &str, _4: &Config) -> Result<report::Report, AnalyzeError> {"###),
    (10696,r###"    bb0: {"###),
    (10697,r###"        _6 = const analysis::analyze_binary::promoted[0];"###),
    (10698,r###"        _5 = copy _§ as &dyn analysis::RelationBackend (PointerCoercion(Unsize, Implicit));"###),
    (10699,r###"        _0 = analyze_binary_with_backend(copy _§, copy _§, copy _§, copy _§, move _§) -> [return: bb§, unwind unreachable];"###),
    (10702,r###"    bb1: {"###),
    (10703,r###"        return;"###),
    (10707,r###"const analyze_binary::promoted[0]: &AutomataBackend = {"###),
    (10708,r###"    let mut _0: &analysis::AutomataBackend;"###),
    (10709,r###"    let mut _1: analysis::AutomataBackend;"###),
    (10711,r###"    bb0: {"###),
    (10712,r###"        _1 = AutomataBackend;"###),
    (10713,r###"        _0 = &_1;"###),
    (10714,r###"        return;"###)]
  let wrapU ← lines m [
    (11157,r###"fn analyze_empty(_1: &str, _2: &Config) -> Result<report::Report, AnalyzeError> {"###),
    (11164,r###"    bb0: {"###),
    (11165,r###"        _4 = const analysis::analyze_empty::promoted[0];"###),
    (11166,r###"        _3 = copy _§ as &dyn analysis::RelationBackend (PointerCoercion(Unsize, Implicit));"###),
    (11167,r###"        _0 = analyze_empty_with_backend(copy _§, copy _§, move _§) -> [return: bb§, unwind unreachable];"###),
    (11170,r###"    bb1: {"###),
    (11171,r###"        return;"###),
    (11175,r###"const analyze_empty::promoted[0]: &AutomataBackend = {"###),
    (11176,r###"    let mut _0: &analysis::AutomataBackend;"###),
    (11177,r###"    let mut _1: analysis::AutomataBackend;"###),
    (11179,r###"    bb0: {"###),
    (11180,r###"        _1 = AutomataBackend;"###),
    (11181,r###"        _0 = &_1;"###),
    (11182,r###"        return;"###)]
  let entryB ← lines m [
    (11146,r###"const analyze_binary_with_backend::promoted[1]: &FrontendErrorKind = {"###),
    (11147,r###"    let mut _0: &parser::FrontendErrorKind;"###),
    (11148,r###"    let mut _1: parser::FrontendErrorKind;"###),
    (11150,r###"    bb0: {"###),
    (11151,r###"        _1 = FrontendErrorKind::Unsupported;"###),
    (11152,r###"        _0 = &_1;"###),
    (11153,r###"        return;"###),
    (11154,r###"    }"###),
    (11155,r###"}"###),
    (11135,r###"const analyze_binary_with_backend::promoted[0]: &FrontendErrorKind = {"###),
    (11136,r###"    let mut _0: &parser::FrontendErrorKind;"###),
    (11137,r###"    let mut _1: parser::FrontendErrorKind;"###),
    (11139,r###"    bb0: {"###),
    (11140,r###"        _1 = FrontendErrorKind::Unsupported;"###),
    (11141,r###"        _0 = &_1;"###),
    (11142,r###"        return;"###),
    (11143,r###"    }"###),
    (11144,r###"}"###),
    (73830,r###"fn analyze_binary_with_backend(_1: Query, _2: &str, _3: &str, _4: &Config, _5: &dyn RelationBackend) -> Result<report::Report, AnalyzeError> {"###),
    (74028,r###"    bb0: {"###),
    (74029,r###"        _7 = discriminant(_1);"###),
    (74030,r###"        switchInt(move _7) -> [1: bb§, 2: bb§, 3: bb§, otherwise: bb§];"###),
    (74033,r###"    bb1: {"###),
    (74034,r###"        _6 = const false;"###),
    (74035,r###"        goto -> bb3;"###),
    (74038,r###"    bb2: {"###),
    (74039,r###"        _6 = const true;"###),
    (74040,r###"        goto -> bb3;"###),
    (74043,r###"    bb3: {"###),
    (74044,r###"        switchInt(move _6) -> [0: bb§, otherwise: bb§];"###),
    (74075,r###"    bb9: {"###),
    (74076,r###"        _18 = Instant::now() -> [return: bb10, unwind unreachable];"###),
    (74079,r###"    bb10: {"###),
    (74080,r###"        _20 = parse(copy _§, copy _§) -> [return: bb11, unwind unreachable];"###),
    (74083,r###"    bb11: {"###),
    (74084,r###"        _21 = discriminant(_20);"###),
    (74085,r###"        switchInt(move _21) -> [0: bb§, 1: bb§, otherwise: bb§];"###),
    (74088,r###"    bb12: {"###),
    (74089,r###"        unreachable;"###),
    (74092,r###"    bb13: {"###),
    (74093,r###"        _24 = &((_20 as Err).0: parser::FrontendError);"###),
    (74094,r###"        _26 = &((*_24).0: parser::FrontendErrorKind);"###),
    (74095,r###"        _27 = const analysis::analyze_binary_with_backend::promoted[0];"###),
    (74096,r###"        _25 = <FrontendErrorKind as PartialEq>::eq(move _26, move _27) -> [return: bb15, unwind unreachable];"###),
    (74099,r###"    bb14: {"###),
    (74100,r###"        _22 = move ((_20 as Ok).0: ast::Expr);"###),
    (74101,r###"        _19 = move _22;"###),
    (74102,r###"        _35 = parse(copy _§, copy _§) -> [return: bb21, unwind unreachable];"###),
    (74105,r###"    bb15: {"###),
    (74106,r###"        switchInt(move _25) -> [0: bb§, otherwise: bb§];"###),
    (74109,r###"    bb16: {"###),
    (74110,r###"        _23 = move ((_20 as Err).0: parser::FrontendError);"###),
    (74111,r###"        _29 = const "left";"###),
    (74112,r###"        _31 = &_18;"###),
    (74113,r###"        _30 = Instant::elapsed(move _31) -> [return: bb18, unwind unreachable];"###),
    (74116,r###"    bb17: {"###),
    (74117,r###"        _32 = move ((_20 as Err).0: parser::FrontendError);"###),
    (74118,r###"        _33 = <FrontendError as Into<AnalyzeError>>::into(copy _32) -> [return: bb20, unwind unreachable];"###),
    (74121,r###"    bb18: {"###),
    (74122,r###"        _28 = unsupported_report(copy _1, move _29, copy _23, copy _4, move _30, copy _5) -> [return: bb19, unwind unreachable];"###),
    (74125,r###"    bb19: {"###),
    (74126,r###"        _0 = Result::<report::Report, AnalyzeError>::Ok(move _28);"###),
    (74127,r###"        goto -> bb61;"###),
    (74130,r###"    bb20: {"###),
    (74131,r###"        _0 = Result::<report::Report, AnalyzeError>::Err(move _33);"###),
    (74132,r###"        goto -> bb61;"###),
    (74135,r###"    bb21: {"###),
    (74136,r###"        _36 = discriminant(_35);"###),
    (74137,r###"        switchInt(move _36) -> [0: bb§, 1: bb§, otherwise: bb§];"###),
    (74140,r###"    bb22: {"###),
    (74141,r###"        _39 = &((_35 as Err).0: parser::FrontendError);"###),
    (74142,r###"        _41 = &((*_39).0: parser::FrontendErrorKind);"###),
    (74143,r###"        _42 = const analysis::analyze_binary_with_backend::promoted[1];"###),
    (74144,r###"        _40 = <FrontendErrorKind as PartialEq>::eq(move _41, move _42) -> [return: bb24, unwind unreachable];"###),
    (74147,r###"    bb23: {"###),
    (74148,r###"        _37 = move ((_35 as Ok).0: ast::Expr);"###),
    (74149,r###"        _34 = move _37;"###),
    (74150,r###"        _50 = &_18;"###),
    (74151,r###"        _49 = Instant::elapsed(move _50) -> [return: bb30, unwind unreachable];"###),
    (74154,r###"    bb24: {"###),
    (74155,r###"        switchInt(move _40) -> [0: bb§, otherwise: bb§];"###),
    (74158,r###"    bb25: {"###),
    (74159,r###"        _38 = move ((_35 as Err).0: parser::FrontendError);"###),
    (74160,r###"        _44 = const "right";"###),
    (74161,r###"        _46 = &_18;"###),
    (74162,r###"        _45 = Instant::elapsed(move _46) -> [return: bb27, unwind unreachable];"###),
    (74165,r###"    bb26: {"###),
    (74166,r###"        _47 = move ((_35 as Err).0: parser::FrontendError);"###),
    (74167,r###"        _48 = <FrontendError as Into<AnalyzeError>>::into(copy _47) -> [return: bb29, unwind unreachable];"###),
    (74170,r###"    bb27: {"###),
    (74171,r###"        _43 = unsupported_report(copy _1, move _44, copy _38, copy _4, move _45, copy _5) -> [return: bb28, unwind unreachable];"###),
    (74174,r###"    bb28: {"###),
    (74175,r###"        _0 = Result::<report::Report, AnalyzeError>::Ok(move _43);"###),
    (74176,r###"        goto -> bb60;"###),
    (74179,r###"    bb29: {"###),
    (74180,r###"        _0 = Result::<report::Report, AnalyzeError>::Err(move _48);"###),
    (74181,r###"        goto -> bb60;"###),
    (74230,r###"    bb37: {"###),
    (74232,r###"        _73 = Instant::now() -> [return: bb39, unwind unreachable];"###),
    (74240,r###"    bb39: {"###),
    (74241,r###"        _75 = &_19;"###),
    (74242,r###"        _74 = Nfa::from_expr(copy _§) -> [return: bb40, unwind unreachable];"###),
    (74245,r###"    bb40: {"###),
    (74246,r###"        _77 = &_34;"###),
    (74247,r###"        _76 = Nfa::from_expr(copy _§) -> [return: bb41, unwind unreachable];"###),
    (74250,r###"    bb41: {"###),
    (74251,r###"        _79 = &_73;"###),
    (74252,r###"        _78 = Instant::elapsed(move _79) -> [return: bb42, unwind unreachable];"###)]
  let entryU ← lines m [
    (11410,r###"const analyze_empty_with_backend::promoted[0]: &FrontendErrorKind = {"###),
    (11411,r###"    let mut _0: &parser::FrontendErrorKind;"###),
    (11412,r###"    let mut _1: parser::FrontendErrorKind;"###),
    (11414,r###"    bb0: {"###),
    (11415,r###"        _1 = FrontendErrorKind::Unsupported;"###),
    (11416,r###"        _0 = &_1;"###),
    (11417,r###"        return;"###),
    (11418,r###"    }"###),
    (11419,r###"}"###),
    (74374,r###"fn analyze_empty_with_backend(_1: &str, _2: &Config, _3: &dyn RelationBackend) -> Result<report::Report, AnalyzeError> {"###),
    (74495,r###"    bb0: {"###),
    (74496,r###"        _4 = Instant::now() -> [return: bb1, unwind unreachable];"###),
    (74499,r###"    bb1: {"###),
    (74500,r###"        _6 = parse(copy _§, copy _§) -> [return: bb2, unwind unreachable];"###),
    (74503,r###"    bb2: {"###),
    (74504,r###"        _7 = discriminant(_6);"###),
    (74505,r###"        switchInt(move _7) -> [0: bb§, 1: bb§, otherwise: bb§];"###),
    (74508,r###"    bb3: {"###),
    (74509,r###"        unreachable;"###),
    (74512,r###"    bb4: {"###),
    (74513,r###"        _10 = &((_6 as Err).0: parser::FrontendError);"###),
    (74514,r###"        _12 = &((*_10).0: parser::FrontendErrorKind);"###),
    (74515,r###"        _13 = const analysis::analyze_empty_with_backend::promoted[0];"###),
    (74516,r###"        _11 = <FrontendErrorKind as PartialEq>::eq(move _12, move _13) -> [return: bb6, unwind unreachable];"###),
    (74519,r###"    bb5: {"###),
    (74520,r###"        _8 = move ((_6 as Ok).0: ast::Expr);"###),
    (74521,r###"        _5 = move _8;"###),
    (74522,r###"        _22 = &_4;"###),
    (74523,r###"        _21 = Instant::elapsed(move _22) -> [return: bb12, unwind unreachable];"###),
    (74526,r###"    bb6: {"###),
    (74527,r###"        switchInt(move _11) -> [0: bb§, otherwise: bb§];"###),
    (74530,r###"    bb7: {"###),
    (74531,r###"        _9 = move ((_6 as Err).0: parser::FrontendError);"###),
    (74532,r###"        _15 = Query::Empty;"###),
    (74533,r###"        _16 = const "regex";"###),
    (74534,r###"        _18 = &_4;"###),
    (74535,r###"        _17 = Instant::elapsed(move _18) -> [return: bb9, unwind unreachable];"###),
    (74538,r###"    bb8: {"###),
    (74539,r###"        _19 = move ((_6 as Err).0: parser::FrontendError);"###),
    (74540,r###"        _20 = <FrontendError as Into<AnalyzeError>>::into(copy _19) -> [return: bb11, unwind unreachable];"###),
    (74543,r###"    bb9: {"###),
    (74544,r###"        _14 = unsupported_report(move _15, move _16, copy _9, copy _2, move _17, copy _3) -> [return: bb10, unwind unreachable];"###),
    (74547,r###"    bb10: {"###),
    (74548,r###"        _0 = Result::<report::Report, AnalyzeError>::Ok(move _14);"###),
    (74549,r###"        goto -> bb34;"###),
    (74552,r###"    bb11: {"###),
    (74553,r###"        _0 = Result::<report::Report, AnalyzeError>::Err(move _20);"###),
    (74554,r###"        goto -> bb34;"###),
    (74578,r###"    bb15: {"###),
    (74580,r###"        _35 = Instant::now() -> [return: bb17, unwind unreachable];"###),
    (74588,r###"    bb17: {"###),
    (74589,r###"        _37 = &_5;"###),
    (74590,r###"        _36 = Nfa::from_expr(copy _§) -> [return: bb18, unwind unreachable];"###),
    (74593,r###"    bb18: {"###),
    (74594,r###"        _39 = &_35;"###),
    (74595,r###"        _38 = Instant::elapsed(move _39) -> [return: bb19, unwind unreachable];"###)]
  let outerB ← lines m [
    (74269,r###"    bb45: {"###),
    (74272,r###"        _91 = &_34;"###),
    (74273,r###"        _92 = &_74;"###),
    (74274,r###"        _93 = &_76;"###),
    (74275,r###"        _94 = &_86;"###),
    (74276,r###"        _89 = <dyn RelationBackend as RelationBackend>::analyze_binary_expr(copy _§, copy _§, copy _§, copy _§, copy _§, copy _§, copy _§) -> [return: bb§, unwind unreachable];"###)]
  let outerU ← lines m [
    (74612,r###"    bb22: {"###),
    (74615,r###"        _52 = &_36;"###),
    (74616,r###"        _53 = &_47;"###),
    (74617,r###"        _50 = <dyn RelationBackend as RelationBackend>::analyze_empty_expr(copy _§, copy _§, copy _§, copy _§) -> [return: bb§, unwind unreachable];"###)]
  let forwardB ← lines m [
    (8897,r###"fn analysis::<impl at src/analysis.rs:661:1: 661:45>::analyze_binary_expr(_1: &OrientedBackend<'_>, _2: Query, _3: &Expr, _4: &Expr, _5: &Nfa, _6: &Nfa, _7: &Config) -> BackendResult {"###),
    (8909,r###"    bb0: {"###),
    (8910,r###"        _8 = discriminant(((*_1).§: analysis::Orientation));"###),
    (8911,r###"        switchInt(move _8) -> [0: bb§, 1: bb§, 2: bb§, otherwise: bb§];"###),
    (8926,r###"    bb4: {"###),
    (8927,r###"        _9 = no_retag copy ((*_1).§: &dyn analysis::RelationBackend);"###),
    (8928,r###"        _0 = <dyn RelationBackend as RelationBackend>::analyze_binary_expr(copy _§, copy _§, copy _§, copy _§, copy _§, copy _§, copy _§) -> [return: bb§, unwind unreachable];"###),
    (8931,r###"    bb5: {"###),
    (8932,r###"        return;"###)]
  let forwardU ← lines m [
    (73643,r###"fn analysis::<impl at src/analysis.rs:661:1: 661:45>::analyze_empty_expr(_1: &OrientedBackend<'_>, _2: &Expr, _3: &Nfa, _4: &Config) -> BackendResult {"###),
    (73675,r###"    bb0: {"###),
    (73676,r###"        _6 = &((*_1).§: analysis::Orientation);"###),
    (73677,r###"        _7 = const <analysis::OrientedBackend<'_> as analysis::RelationBackend>::analyze_empty_expr::promoted[0];"###),
    (73678,r###"        _5 = <Orientation as PartialEq>::eq(move _6, move _7) -> [return: bb§, unwind unreachable];"###),
    (73681,r###"    bb1: {"###),
    (73682,r###"        switchInt(move _5) -> [0: bb§, otherwise: bb§];"###),
    (73689,r###"    bb3: {"###),
    (73690,r###"        _9 = discriminant(((*_1).§: analysis::Orientation));"###),
    (73691,r###"        switchInt(move _9) -> [0: bb§, 1: bb§, 2: bb§, otherwise: bb§];"###),
    (73698,r###"    bb5: {"###),
    (73699,r###"        _18 = no_retag copy ((*_1).§: &dyn analysis::RelationBackend);"###),
    (73700,r###"        _0 = <dyn RelationBackend as RelationBackend>::analyze_empty_expr(copy _§, copy _§, copy _§, copy _§) -> [return: bb§, unwind unreachable];"###),
    (73746,r###"    bb15: {"###),
    (73747,r###"        return;"###),
    (9021,r###"const analysis::<impl at src/analysis.rs:661:1: 661:45>::analyze_empty_expr::promoted[0]: &Orientation = {"###),
    (9022,r###"    let mut _0: &analysis::Orientation;"###),
    (9023,r###"    let mut _1: analysis::Orientation;"###),
    (9025,r###"    bb0: {"###),
    (9026,r###"        _1 = Orientation::Auto;"###),
    (9027,r###"        _0 = &_1;"###),
    (9028,r###"        return;"###)]
  let defaultB ← lines m [
    (6557,r###"fn RelationBackend::analyze_binary_expr(_1: &Self, _2: Query, _3: &Expr, _4: &Expr, _5: &Nfa, _6: &Nfa, _7: &Config) -> BackendResult {"###),
    (6567,r###"    bb0: {"###),
    (6568,r###"        _0 = <Self as RelationBackend>::analyze_binary(copy _§, copy _§, copy _§, copy _§, copy _§) -> [return: bb§, unwind unreachable];"###),
    (6571,r###"    bb1: {"###),
    (6572,r###"        return;"###)]
  let defaultU ← lines m [
    (6576,r###"fn RelationBackend::analyze_empty_expr(_1: &Self, _2: &Expr, _3: &Nfa, _4: &Config) -> BackendResult {"###),
    (6583,r###"    bb0: {"###),
    (6584,r###"        _0 = <Self as RelationBackend>::analyze_empty(copy _§, copy _§, copy _§) -> [return: bb§, unwind unreachable];"###),
    (6587,r###"    bb1: {"###),
    (6588,r###"        return;"###)]
  let workerB ← lines m [
    (7044,r###"fn analysis::<impl at src/analysis.rs:308:1: 308:41>::analyze_binary(_1: &AutomataBackend, _2: Query, _3: &Nfa, _4: &Nfa, _5: &Config) -> BackendResult {"###),
    (7052,r###"    bb0: {"###),
    (7053,r###"        _0 = analysis::search_product(copy _§, copy _§, copy _§, copy _§) -> [return: bb§, unwind unreachable];"###),
    (7056,r###"    bb1: {"###),
    (7057,r###"        return;"###)]
  let workerU ← lines m [
    (7093,r###"fn analysis::<impl at src/analysis.rs:308:1: 308:41>::analyze_empty(_1: &AutomataBackend, _2: &Nfa, _3: &Config) -> BackendResult {"###),
    (7099,r###"    bb0: {"###),
    (7100,r###"        _0 = analysis::search_single(copy _§, copy _§) -> [return: bb§, unwind unreachable];"###),
    (7103,r###"    bb1: {"###),
    (7104,r###"        return;"###)]
  let resultB ← lines m [
    (74288,r###"    bb47: {"###),
    (74289,r###"        _96 = &_74;"###),
    (74290,r###"        _97 = &_76;"###),
    (74291,r###"        _95 = report_from_binary_outcome(copy _§, copy _§, copy _§, copy _§, copy _§, copy _§, copy _§, copy _§) -> [return: bb§, unwind unreachable];"###),
    (74294,r###"    bb48: {"###),
    (74295,r###"        _100 = &mut _95;"###),
    (74296,r###"        _101 = &_74;"###),
    (74297,r###"        _102 = &_76;"###),
    (74298,r###"        _99 = validate_binary_witness(copy _§, copy _§, copy _§, copy _§) -> [return: bb§, unwind unreachable];"###),
    (74301,r###"    bb49: {"###),
    (74302,r###"        _98 = <Result<(), AnalyzeError> as Try>::branch(move _§) -> [return: bb§, unwind unreachable];"###),
    (74305,r###"    bb50: {"###),
    (74306,r###"        _103 = discriminant(_98);"###),
    (74307,r###"        switchInt(move _103) -> [0: bb§, 1: bb§, otherwise: bb§];"###)]
  let resultU ← lines m [
    (74630,r###"    bb24: {"###),
    (74631,r###"        _55 = &_36;"###),
    (74632,r###"        _54 = report_from_empty_outcome(copy _§, copy _§, copy _§, copy _§, copy _§, copy _§) -> [return: bb§, unwind unreachable];"###),
    (74635,r###"    bb25: {"###),
    (74636,r###"        _58 = &mut _54;"###),
    (74637,r###"        _59 = &_36;"###),
    (74638,r###"        _57 = validate_empty_witness(copy _§, copy _§) -> [return: bb§, unwind unreachable];"###),
    (74641,r###"    bb26: {"###),
    (74642,r###"        _56 = <Result<(), AnalyzeError> as Try>::branch(move _§) -> [return: bb§, unwind unreachable];"###),
    (74645,r###"    bb27: {"###),
    (74646,r###"        _60 = discriminant(_56);"###),
    (74647,r###"        switchInt(move _60) -> [0: bb§, 1: bb§, otherwise: bb§];"###)]
  let okB ← lines m [
    (74310,r###"    bb51: {"###),
    (74311,r###"        _105 = move _§;"###),
    (74312,r###"        _0 = Result::<report::Report, AnalyzeError>::Ok(move _§);"###),
    (74313,r###"        drop(_§) -> [return: bb§, unwind unreachable];"###),
    (74325,r###"    bb54: {"###),
    (74326,r###"        drop(_§) -> [return: bb§, unwind unreachable];"###),
    (74329,r###"    bb55: {"###),
    (74330,r###"        drop(_§) -> [return: bb§, unwind unreachable];"###),
    (74333,r###"    bb56: {"###),
    (74334,r###"        drop(_§) -> [return: bb§, unwind unreachable];"###),
    (74353,r###"    bb61: {"###),
    (74354,r###"        return;"###)]
  let errB ← lines m [
    (74316,r###"    bb52: {"###),
    (74317,r###"        _104 = move ((_98 as Break).0: std::result::Result<!, analysis::AnalyzeError>);"###),
    (74318,r###"        _0 = <Result<report::Report, AnalyzeError> as FromResidual<Result<!, AnalyzeError>>>::from_residual(copy _§) -> [return: bb53, unwind unreachable];"###),
    (74321,r###"    bb53: {"###),
    (74322,r###"        drop(_§) -> [return: bb§, unwind unreachable];"###),
    (74337,r###"    bb57: {"###),
    (74338,r###"        drop(_§) -> [return: bb§, unwind unreachable];"###),
    (74341,r###"    bb58: {"###),
    (74342,r###"        drop(_§) -> [return: bb§, unwind unreachable];"###),
    (74345,r###"    bb59: {"###),
    (74346,r###"        drop(_§) -> [return: bb§, unwind unreachable];"###),
    (74349,r###"    bb60: {"###),
    (74350,r###"        drop(_§) -> [return: bb§, unwind unreachable];"###)]
  let okU ← lines m [
    (74650,r###"    bb28: {"###),
    (74651,r###"        _62 = move _§;"###),
    (74652,r###"        _0 = Result::<report::Report, AnalyzeError>::Ok(move _§);"###),
    (74653,r###"        drop(_§) -> [return: bb§, unwind unreachable];"###),
    (74665,r###"    bb31: {"###),
    (74666,r###"        drop(_§) -> [return: bb§, unwind unreachable];"###),
    (74677,r###"    bb34: {"###),
    (74678,r###"        return;"###)]
  let errU ← lines m [
    (74656,r###"    bb29: {"###),
    (74657,r###"        _61 = move ((_56 as Break).0: std::result::Result<!, analysis::AnalyzeError>);"###),
    (74658,r###"        _0 = <Result<report::Report, AnalyzeError> as FromResidual<Result<!, AnalyzeError>>>::from_residual(copy _§) -> [return: bb30, unwind unreachable];"###),
    (74661,r###"    bb30: {"###),
    (74662,r###"        drop(_§) -> [return: bb§, unwind unreachable];"###),
    (74669,r###"    bb32: {"###),
    (74670,r###"        drop(_§) -> [return: bb§, unwind unreachable];"###),
    (74673,r###"    bb33: {"###),
    (74674,r###"        drop(_§) -> [return: bb§, unwind unreachable];"###)]
  let statusB ← lines m [
    (15378,r###"fn report_from_binary_outcome(_1: Query, _2: &Nfa, _3: &Nfa, _4: BackendResult, _5: &Config, _6: Duration, _7: Duration, _8: &dyn RelationBackend) -> report::Report {"###),
    (15446,r###"    bb0: {"###),
    (15447,r###"        _14 = discriminant((_4.0: analysis::BackendStatus));"###),
    (15448,r###"        switchInt(move _14) -> [0: bb§, 1: bb§, 2: bb§, 3: bb§, 4: bb§, otherwise: bb§];"###),
    (15451,r###"    bb1: {"###),
    (15452,r###"        unreachable;"###),
    (15455,r###"    bb2: {"###),
    (15456,r###"        _47 = Verdict::Unknown;"###),
    (15457,r###"        _48 = std::option::Option::<Witness>::None;"###),
    (15458,r###"        _13 = (move _47, const "RR_UNSUPPORTED", const "this backend does not implement this entry point directly (internal error)", move _48);"###),
    (15459,r###"        goto -> bb24;"###),
    (15462,r###"    bb3: {"###),
    (15463,r###"        _45 = Verdict::Unknown;"###),
    (15464,r###"        _46 = std::option::Option::<Witness>::None;"###),
    (15465,r###"        _13 = (move _45, const "RR_TIMEOUT", const "analysis reached the configured timeout", move _46);"###),
    (15466,r###"        goto -> bb24;"###),
    (15469,r###"    bb4: {"###),
    (15470,r###"        _43 = Verdict::Unknown;"###),
    (15471,r###"        _44 = std::option::Option::<Witness>::None;"###),
    (15472,r###"        _13 = (move _43, const "RR_STATE_LIMIT", const "analysis reached the configured product-state limit", move _44);"###),
    (15473,r###"        goto -> bb24;"###),
    (15476,r###"    bb5: {"###),
    (15477,r###"        _34 = discriminant(_1);"###),
    (15478,r###"        switchInt(move _34) -> [0: bb§, 1: bb§, 2: bb§, 3: bb§, 4: bb§, otherwise: bb§];"###),
    (15481,r###"    bb6: {"###),
    (15482,r###"        _17 = &(_4.2: std::option::Option<std::string::String>);"###),
    (15483,r###"        _16 = std::option::Option::<std::string::String>::as_deref(move _17) -> [return: bb7, unwind unreachable];"###),
    (15486,r###"    bb7: {"###),
    (15487,r###"        _18 = const "counterexample";"###),
    (15488,r###"        _15 = std::option::Option::<&str>::unwrap_or(move _16, move _18) -> [return: bb8, unwind unreachable];"###),
    (15491,r###"    bb8: {"###),
    (15492,r###"        _21 = &(_4.1: std::option::Option<std::string::String>);"###),
    (15493,r###"        _20 = <std::option::Option<std::string::String> as Clone>::clone(move _21) -> [return: bb9, unwind unreachable];"###),
    (15496,r###"    bb9: {"###),
    (15497,r###"        _19 = std::option::Option::<std::string::String>::unwrap_or_default(move _20) -> [return: bb10, unwind unreachable];"###),
    (15500,r###"    bb10: {"###),
    (15501,r###"        _22 = discriminant(_1);"###),
    (15502,r###"        switchInt(move _22) -> [0: bb§, 1: bb§, 2: bb§, 3: bb§, 4: bb§, otherwise: bb§];"###),
    (15505,r###"    bb11: {"###),
    (15506,r###"        _33 = Arguments::<'_>::from_str_nonconst(const "internal error: entered unreachable code: binary outcome with non-binary query") -> [return: bb18, unwind unreachable];"###),
    (15509,r###"    bb12: {"###),
    (15510,r###"        _29 = Verdict::No;"###),
    (15511,r###"        _31 = Witness::new::<&str>(copy _19, copy _15) -> [return: bb17, unwind unreachable];"###),
    (15514,r###"    bb13: {"###),
    (15515,r###"        _26 = Verdict::No;"###),
    (15516,r###"        _28 = Witness::new::<&str>(copy _19, copy _15) -> [return: bb16, unwind unreachable];"###),
    (15519,r###"    bb14: {"###),
    (15520,r###"        _23 = Verdict::Yes;"###),
    (15521,r###"        _25 = Witness::new::<&str>(copy _19, copy _15) -> [return: bb15, unwind unreachable];"###),
    (15524,r###"    bb15: {"###),
    (15525,r###"        _24 = std::option::Option::<Witness>::Some(move _25);"###),
    (15526,r###"        _13 = (move _23, const "RR_OVERLAP_NONEMPTY", const "the two languages overlap", move _24);"###),
    (15527,r###"        goto -> bb24;"###),
    (15530,r###"    bb16: {"###),
    (15531,r###"        _27 = std::option::Option::<Witness>::Some(move _28);"###),
    (15532,r###"        _13 = (move _26, const "RR_INCLUDE_COUNTEREXAMPLE", const "the left language is not included in the right language", move _27);"###),
    (15533,r###"        goto -> bb24;"###),
    (15536,r###"    bb17: {"###),
    (15537,r###"        _30 = std::option::Option::<Witness>::Some(move _31);"###),
    (15538,r###"        _13 = (move _29, const "RR_EQUIV_COUNTEREXAMPLE", const "the two languages are not equivalent", move _30);"###),
    (15539,r###"        goto -> bb24;"###),
    (15542,r###"    bb18: {"###),
    (15543,r###"        _32 = panic_fmt(move _33) -> unwind unreachable;"###),
    (15546,r###"    bb19: {"###),
    (15547,r###"        _42 = Arguments::<'_>::from_str_nonconst(const "internal error: entered unreachable code: binary outcome with non-binary query") -> [return: bb23, unwind unreachable];"###),
    (15550,r###"    bb20: {"###),
    (15551,r###"        _39 = Verdict::Yes;"###),
    (15552,r###"        _40 = std::option::Option::<Witness>::None;"###),
    (15553,r###"        _13 = (move _39, const "RR_EQUIVALENT", const "the two languages are equivalent", move _40);"###),
    (15554,r###"        goto -> bb24;"###),
    (15557,r###"    bb21: {"###),
    (15558,r###"        _37 = Verdict::Yes;"###),
    (15559,r###"        _38 = std::option::Option::<Witness>::None;"###),
    (15560,r###"        _13 = (move _37, const "RR_INCLUDED", const "the left language is included in the right language", move _38);"###),
    (15561,r###"        goto -> bb24;"###),
    (15564,r###"    bb22: {"###),
    (15565,r###"        _35 = Verdict::No;"###),
    (15566,r###"        _36 = std::option::Option::<Witness>::None;"###),
    (15567,r###"        _13 = (move _35, const "RR_OVERLAP_EMPTY", const "the two languages are disjoint", move _36);"###),
    (15568,r###"        goto -> bb24;"###),
    (15571,r###"    bb23: {"###),
    (15572,r###"        _41 = panic_fmt(move _42) -> unwind unreachable;"###),
    (15575,r###"    bb24: {"###),
    (15576,r###"        _9 = copy (_13.0: report::Verdict);"###),
    (15577,r###"        _10 = copy (_13.1: &str);"###),
    (15578,r###"        _11 = copy (_13.2: &str);"###),
    (15579,r###"        _12 = move (_13.3: std::option::Option<report::Witness>);"###),
    (15580,r###"        _50 = &((*_2).0: std::vec::Vec<nfa::State>);"###),
    (15581,r###"        _49 = Vec::<State>::len(move _50) -> [return: bb25, unwind unreachable];"###),
    (15584,r###"    bb25: {"###),
    (15585,r###"        _53 = &((*_3).0: std::vec::Vec<nfa::State>);"###),
    (15586,r###"        _52 = Vec::<State>::len(move _53) -> [return: bb26, unwind unreachable];"###),
    (15589,r###"    bb26: {"###),
    (15590,r###"        _51 = std::option::Option::<usize>::Some(move _52);"###),
    (15591,r###"        _0 = base_report(copy _1, copy _9, copy _12, copy _10, copy _11, move _49, move _51, copy _4, copy _5, copy _6, copy _7, copy _8) -> [return: bb27, unwind unreachable];"###),
    (15594,r###"    bb27: {"###),
    (15595,r###"        return;"###)]
  let statusU ← lines m [
    (15706,r###"fn report_from_empty_outcome(_1: &Nfa, _2: BackendResult, _3: &Config, _4: Duration, _5: Duration, _6: &dyn RelationBackend) -> report::Report {"###),
    (15745,r###"    bb0: {"###),
    (15746,r###"        _12 = discriminant((_2.0: analysis::BackendStatus));"###),
    (15747,r###"        switchInt(move _12) -> [0: bb§, 1: bb§, 2: bb§, 3: bb§, 4: bb§, otherwise: bb§];"###),
    (15750,r###"    bb1: {"###),
    (15751,r###"        unreachable;"###),
    (15754,r###"    bb2: {"###),
    (15755,r###"        _25 = Verdict::Unknown;"###),
    (15756,r###"        _26 = std::option::Option::<Witness>::None;"###),
    (15757,r###"        _11 = (move _25, const "RR_UNSUPPORTED", const "this backend does not implement this entry point directly (internal error)", move _26);"###),
    (15758,r###"        goto -> bb10;"###),
    (15761,r###"    bb3: {"###),
    (15762,r###"        _23 = Verdict::Unknown;"###),
    (15763,r###"        _24 = std::option::Option::<Witness>::None;"###),
    (15764,r###"        _11 = (move _23, const "RR_TIMEOUT", const "analysis reached the configured timeout", move _24);"###),
    (15765,r###"        goto -> bb10;"###),
    (15768,r###"    bb4: {"###),
    (15769,r###"        _21 = Verdict::Unknown;"###),
    (15770,r###"        _22 = std::option::Option::<Witness>::None;"###),
    (15771,r###"        _11 = (move _21, const "RR_STATE_LIMIT", const "analysis reached the configured state limit", move _22);"###),
    (15772,r###"        goto -> bb10;"###),
    (15775,r###"    bb5: {"###),
    (15776,r###"        _19 = Verdict::Yes;"###),
    (15777,r###"        _20 = std::option::Option::<Witness>::None;"###),
    (15778,r###"        _11 = (move _19, const "RR_EMPTY", const "the language is empty", move _20);"###),
    (15779,r###"        goto -> bb10;"###),
    (15782,r###"    bb6: {"###),
    (15783,r###"        _13 = Verdict::No;"###),
    (15784,r###"        _18 = &(_2.1: std::option::Option<std::string::String>);"###),
    (15785,r###"        _17 = <std::option::Option<std::string::String> as Clone>::clone(move _18) -> [return: bb7, unwind unreachable];"###),
    (15788,r###"    bb7: {"###),
    (15789,r###"        _16 = std::option::Option::<std::string::String>::unwrap_or_default(move _17) -> [return: bb8, unwind unreachable];"###),
    (15792,r###"    bb8: {"###),
    (15793,r###"        _15 = Witness::new::<&str>(move _16, const report::relation::IN_LANGUAGE) -> [return: bb9, unwind unreachable];"###),
    (15796,r###"    bb9: {"###),
    (15797,r###"        _14 = std::option::Option::<Witness>::Some(move _15);"###),
    (15798,r###"        _11 = (move _13, const "RR_EMPTY_WITNESS", const "the language is not empty", move _14);"###),
    (15799,r###"        goto -> bb10;"###),
    (15802,r###"    bb10: {"###),
    (15803,r###"        _7 = copy (_11.0: report::Verdict);"###),
    (15804,r###"        _8 = copy (_11.1: &str);"###),
    (15805,r###"        _9 = copy (_11.2: &str);"###),
    (15806,r###"        _10 = move (_11.3: std::option::Option<report::Witness>);"###),
    (15807,r###"        _27 = Query::Empty;"###),
    (15808,r###"        _29 = &((*_1).0: std::vec::Vec<nfa::State>);"###),
    (15809,r###"        _28 = Vec::<State>::len(move _29) -> [return: bb11, unwind unreachable];"###),
    (15812,r###"    bb11: {"###),
    (15813,r###"        _30 = std::option::Option::<usize>::None;"###),
    (15814,r###"        _0 = base_report(move _27, copy _7, copy _10, copy _8, copy _9, move _28, move _30, copy _2, copy _3, copy _4, copy _5, copy _6) -> [return: bb12, unwind unreachable];"###),
    (15817,r###"    bb12: {"###),
    (15818,r###"        return;"###)]
  return { switches, convert, unary, both, left, diff, resume, ctor, wrapB, wrapU, entryB, entryU, outerB, outerU, forwardB, forwardU, defaultB, defaultU, workerB, workerU, resultB, resultU, okB, errB, okU, errU, statusB, statusU }

def decode (mir cli : String) : Option Program := do
  let p ← candidate (Artifact.rows mir).toArray (Artifact.rows cli).toArray
  if p = expected then some p else none

variable {mir cli : String} {p : Program}

theorem decode_iff :
    decode mir cli = some p ↔
    candidate (Artifact.rows mir).toArray (Artifact.rows cli).toArray = some p ∧ p = expected := by
  unfold decode
  constructor
  · intro ok
    obtain ⟨q,h,k⟩ := Option.bind_eq_some_iff.mp ok
    split at k
    · cases k; exact ⟨h,by assumption⟩
    · contradiction
  · rintro ⟨h,rfl⟩
    simp only [h, Bind.bind, Option.bind_some, ↓reduceIte]

theorem unique {other : Program}
    (a : decode mir cli = some p) (b : decode mir cli = some other) : p = other :=
  Option.some.inj (a.symm.trans b)

theorem changed {other : Program}
    (a : decode mir cli = some p)
    (b : candidate (Artifact.rows mir').toArray (Artifact.rows cli').toArray = some other)
    (bad : p ≠ other) : decode mir' cli' = none := by
  have ne : other ≠ expected := fun h => bad ((decode_iff.mp a).2.trans h.symm)
  simp [decode,b,ne]

/-- A trait object carries the promoted receiver and the orientation
selected by the CLI. The unused abstraction selector is checked for
membership in the admitted route, independently of the backend switch. -/
def orientationTag : Orientation → Nat
  | .forward => 0
  | .reversed => 1
  | .auto => 2

def orient (arms : List Nat) (tag : Nat) : Option Orientation := do
  if arms[4]? != some 5 then none else
    match ← arms[tag]? with
    | 4 => some .forward
    | 3 => some .reversed
    | 2 => some .auto
    | _ => none

theorem orient_tag (dir : Orientation) :
    orient expected.convert (orientationTag dir) = some dir := by cases dir <;> rfl

def receiver (p : Program) (route : Route) : Option Orientation := do
  let code := p.switches
  if code.take 2 != [11,13] || route.inner != .automata then none else
    let selected ← code[2 + SourceBridgeSelector.Backend.tag route.backend]?
    if selected != 64 || (code.drop 12).take 11 != [80,65,74,12,96,66,73,95,67,94,98] then none else
      let dir ← orient p.convert (orientationTag route.orientation)
      if p.ctor != [4,1,2,3] || dir != .forward then none else some dir

theorem receiver_exact (ok : decode mir cli = some p) (route : Route) :
    receiver p route = if route = canonical then some .forward else none := by
  rw [(decode_iff.mp ok).2]
  obtain ⟨backend,inner,dir⟩ := route
  cases inner <;> cases backend <;> cases dir <;> rfl

def accepts (p : Program) (route : Route) (cfg : NativeConfig) : Bool :=
  (receiver p route).isSome && decide (cfg.alphabet = .ascii) && decide (0 < cfg.cap.toNat)

theorem accepts_iff (ok : decode mir cli = some p) (route : Route) (cfg : NativeConfig) :
    accepts p route cfg = true ↔ route.admitted cfg := by
  rw [accepts,receiver_exact ok]
  by_cases h : route = canonical <;> simp [Route.admitted,h]

def atText (base : Nat) (l r : String) (id : Nat) : Option String :=
  if id = base then some l else if id = base + 1 then some r else none

def binaryArm (code : List Nat) (base next : Nat) (k : ProductQuery) (l r : String) :
    Option Request := do
  let [a,b,derefA,first,derefB,second,tag,srcA,srcB,config,backend,cont] := code | none
  let firstText ← [l,r][a]?
  let secondText ← [l,r][b]?
  let u ← atText base firstText secondText derefA
  let v ← atText base firstText secondText derefB
  if first != next || second != next+1 || tag != base+2 || config != base+5 ||
      backend != 97 || cont != 83 then none else
    let x ← atText (base+3) u v srcA
    let y ← atText (base+3) u v srcB
    some (.pair k x y)

def fields (x : Request) : List String :=
  match x with
  | .empty t => [t]
  | .pair _ l r => [l,r]

/-- Run the discriminant switch and project the fields actually borrowed
by the call. Every arm has its own left/right frame and continuation. -/
def dispatch (p : Program) (x : Request) : Option Request := do
  let pc ← p.switches[23 + Dispatch.tag x]?
  match pc, fields x with
  | 73, [t] =>
    let [a,104,74,105,106,97,83] := p.unary | none
    return .empty (← [t][a]?)
  | 71, [l,r] => binaryArm p.both 112 77 .overlap l r
  | 70, [l,r] => binaryArm p.left 118 79 .inclusion l r
  | 69, [l,r] => binaryArm p.diff 124 81 .equivalence l r
  | _, _ => none

theorem dispatch_exact (ok : decode mir cli = some p) (x : Request) :
    dispatch p x = some x := by
  rw [(decode_iff.mp ok).2]
  cases x with
  | empty => rfl
  | pair k => cases k <;> rfl

/-- The direct library API promotes an Automata receiver without
constructing an oriented trait object. It has a different return PC. -/
def convenience (p : Program) : Request → Option Request
  | .empty t => do
    let [4,src,2,3,1] := p.wrapU | none
    return .empty (← [t][src-1]?)
  | .pair k l r => do
    let [6,1,a,b,4,5,1] := p.wrapB | none
    let u ← atText 2 l r a
    let v ← atText 2 l r b
    return .pair k u v

theorem convenience_exact (ok : decode mir cli = some p) (x : Request) :
    convenience p x = some x := by
  rw [(decode_iff.mp ok).2]
  cases x <;> rfl

/-- Only these three discriminants satisfy the assertion in bb3. -/
def pairTag : ProductQuery → Nat
  | .overlap => 0
  | .inclusion => 1
  | .equivalence => 2

/-- Parse locations in the callee are independent of those at the call site.
Carry the original source together with its tree for compilation. -/
def entry (p : Program) : Request → Option Request
  | .empty t => do
    let [a,2,_,_,3,_,_,_] := p.entryU | none
    return .empty (← atText 1 t t a)
  | .pair k l r => do
    let [_,_,_,1,_,yes,a,4,_,_,12,b,4,_,_,_,_,12,_,_,_,_] := p.entryB | none
    let branch ← p.entryB[pairTag k]?
    if branch != 2 || yes != 9 then none else
      return .pair k (← atText 2 l r a) (← atText 2 l r b)

theorem entry_exact (ok : decode mir cli = some p) (x : Request) :
    entry p x = some x := by
  rw [(decode_iff.mp ok).2]
  cases x with
  | empty => rfl
  | pair k => cases k <;> rfl

/-- Interpret a parser Result switch. The second switch uses the
Unsupported discriminant, with separate input-error continuations. -/
def parsePC (p : Program) (side : Side) (failed unsupported : Bool) : Option Nat := do
  let (program,base,err,other) := match side with
    | .regex => (p.entryU,2,4,5)
    | .left => (p.entryB,8,13,13)
    | .right => (p.entryB,15,22,18)
  let pc ← program[base + failed.toNat]?
  if pc = err then program[other + unsupported.toNat]? else some pc

def parseAt {m : String} (p : Program) (img : Trust.ClassEscape.Image m)
    (cfg : NativeConfig) (side : Side) (t : String) :
    Option (Except MatchRelA4Unsupported.FrontendError RustParserRecursive.Parsed) := do
  let r ← Trust.ClassEscape.parse img cfg t
  let allowed := match r with
    | .ok _ => parsePC p side false false == some (match side with
      | .regex => 5 | .left => 14 | .right => 23)
    | .error e =>
      let uns := decide (e.kind = MatchRelA4Unsupported.ErrorKind.unsupported)
      parsePC p side true uns == some (match side with
        | .regex => if uns then 7 else 8
        | .left => if uns then 16 else 17
        | .right => if uns then 25 else 26)
  if allowed then some r else none

theorem parseAt_exact (ok : decode mir cli = some p) (img : Trust.ClassEscape.Image mir)
    (cfg : NativeConfig) (side : Side) (t : String) :
    parseAt p img cfg side t = Trust.ClassEscape.parse img cfg t := by
  rw [(decode_iff.mp ok).2]
  unfold parseAt
  cases h : Trust.ClassEscape.parse img cfg t with
  | none => rfl
  | some res =>
    cases res with
    | ok => cases side <;> rfl
    | error e =>
      simp only [Bind.bind,Option.bind_some]
      obtain ⟨kind,_,_,_⟩ := e
      cases kind <;> cases side <;> rfl

def read (p : Program) (img : Trust.ClassEscape.Image mir) (cfg : NativeConfig) :
    Request → Option (Except FrontendFailure QueryInput)
  | .empty t => do
    match ← parseAt p img cfg .regex t with
    | .error e => return .error (frontendFailure .regex e)
    | .ok a => return .ok (.single (.source t a.expr))
  | .pair k l r => do
    match ← parseAt p img cfg .left l with
    | .error e => return .error (frontendFailure .left e)
    | .ok a =>
      match ← parseAt p img cfg .right r with
      | .error e => return .error (frontendFailure .right e)
      | .ok b => return .ok (.paired k (.source l a.expr) (.source r b.expr))

theorem read_exact (ok : decode mir cli = some p) (img : Trust.ClassEscape.Image mir)
    (cfg : NativeConfig) (x : Request) :
    read p img cfg x = Trust.ClassEscape.read img cfg x := by
  cases x <;> simp only [read,parseAt_exact ok,Trust.ClassEscape.read] <;> rfl

/-- Graph identities are distinct even on equal strings. Projection to
a callee renumbers actuals to its formal parameters starting at one. -/
inductive Ref where
  | oriented | inner | query | lhs | rhs | left | right | cfg | found | parseTime | buildTime | report
  deriving DecidableEq, Repr

abbrev Frame := List (Nat × Ref)

def project (locals : Frame) (code : List Nat) : Option (List Ref) :=
  code.mapM fun n => (locals.find? (fun item => item.1 == n)).map Prod.snd

def formals (args : List Ref) : Frame :=
  args.zipIdx 1 |>.map Prod.swap

/-- The worker's config role is supplied by the accepted remaining-budget branch.
The report reads the original request config through its own projection. -/
def outer (p : Program) (viaCLI : Bool) (x : Request) : Option (List Ref) := do
  let obj : Ref := if viaCLI then .oriented else .inner
  match x with
  | .empty _ =>
    if p.outerU.drop 4 != [24] then none else
    project [(3,obj),(51,.lhs),(52,.left),(53,.cfg)] (p.outerU.take 4)
  | .pair .. =>
    if p.outerB.drop 7 != [47] then none else
    project [(5,obj),(1,.query),(90,.lhs),(91,.rhs),(92,.left),(93,.right),(94,.cfg)]
      (p.outerB.take 7)

def forward (p : Program) (x : Request) (dir : Orientation) (args : List Ref) :
    Option (List Ref) := do
  if args.head? != some .oriented then none else
  match x with
  | .empty _ =>
    let code := p.forwardU
    let pc ← code[2 + (decide (dir = .auto)).toNat]?
    let dest ← code[5 + orientationTag dir]?
    if pc != 3 || dest != 5 || code.take 2 != [1,1] || code[4]? != some 1 ||
        code[9]? != some 0 || code.drop 14 != [15] then none else
    project ((18,.inner) :: formals args) ((code.drop 10).take 4)
  | .pair .. =>
    let code := p.forwardB
    let dest ← code[1 + orientationTag dir]?
    if dest != 4 || code[0]? != some 1 || code[5]? != some 0 || code.drop 13 != [5] then none else
    project ((9,.inner) :: formals args) ((code.drop 6).take 7)

def invoke (args : List Ref) (code : List Nat) : Option (List Ref) := do
  if args.head? != some .inner || code.getLast? != some 1 then none else
  project (formals args) code.dropLast

def workerSlots (p : Program) (viaCLI : Bool) (x : Request) : Option (List Ref) := do
  let actual ← outer p viaCLI x
  let inner ← if viaCLI then forward p x .forward actual else some actual
  match x with
  | .empty _ => invoke (← invoke inner p.defaultU) p.workerU
  | .pair .. => invoke (← invoke inner p.defaultB) p.workerB

def operands : Request → List Ref
  | .empty _ => [.left,.cfg]
  | .pair .. => [.query,.left,.right,.cfg]

theorem workerSlots_exact (ok : decode mir cli = some p) (viaCLI : Bool) (x : Request) :
    workerSlots p viaCLI x = some (operands x) := by
  rw [(decode_iff.mp ok).2]
  cases viaCLI <;> cases x <;> rfl

def build (p : Program) (front : Trust.Frontend.Image mir) (rs : RustNfaArena.Resources) :
    QueryInput → Option Prepared
  | .single a => do
    let idx ← p.entryU[7]?
    if idx != 37 then none else
    let graph ← Trust.Frontend.operand front rs a.ast
    pure ⟨.single graph.nfa,graph.side⟩
  | .paired k l r => do
    let op := fun idx : Nat =>
      if idx = 75 then some l else if idx = 77 then some r else none
    let a ← op (← p.entryB[20]?)
    let b ← op (← p.entryB[21]?)
    let g ← Trust.Frontend.operand front rs a.ast
    let h ← Trust.Frontend.operand front rs b.ast
    pure ⟨.product k g.nfa h.nfa,(g.side,h.side)⟩

theorem build_exact (ok : decode mir cli = some p) (front : Trust.Frontend.Image mir)
    (rs : RustNfaArena.Resources) (q : QueryInput) :
    build p front rs q = Trust.Frontend.build front rs q := by
  rw [(decode_iff.mp ok).2]
  cases q <;> rfl

def reportSlots (p : Program) : Request → Option (List Ref)
  | .empty _ => do
    if p.resultU[6]? != some 25 then none else
    project [(55,.left),(50,.found),(2,.cfg),(21,.parseTime),(38,.buildTime),(3,.inner)]
      (p.resultU.take 6)
  | .pair .. => do
    if p.resultB[8]? != some 48 then none else
    project [(1,.query),(96,.left),(97,.right),(89,.found),(4,.cfg),
      (49,.parseTime),(78,.buildTime),(5,.inner)] (p.resultB.take 8)

def validatorSlots (p : Program) : Request → Option (List Ref)
  | .empty _ => do
    if (p.resultU.drop 9).take 3 != [26,57,27] then none else
    project [(58,.report),(59,.left)] ((p.resultU.drop 7).take 2)
  | .pair .. => do
    if (p.resultB.drop 13).take 3 != [49,99,50] then none else
    project [(100,.report),(1,.query),(101,.left),(102,.right)] ((p.resultB.drop 9).take 4)

def reportArgs : Request → List Ref
  | .empty _ => [.left,.found,.cfg,.parseTime,.buildTime,.inner]
  | .pair .. => [.query,.left,.right,.found,.cfg,.parseTime,.buildTime,.inner]

def validatorArgs : Request → List Ref
  | .empty _ => [.report,.left]
  | .pair .. => [.report,.query,.left,.right]

theorem reportSlots_exact (ok : decode mir cli = some p) (x : Request) :
    reportSlots p x = some (reportArgs x) := by
  rw [(decode_iff.mp ok).2]
  cases x <;> rfl

theorem validatorSlots_exact (ok : decode mir cli = some p) (x : Request) :
    validatorSlots p x = some (validatorArgs x) := by
  rw [(decode_iff.mp ok).2]
  cases x <;> rfl

/-- Only the owner at the top of the remaining live stack may be dropped.
The report is retained on Continue. Break drops it before the graphs. -/
def release : List Nat → List Nat → List Nat → Bool
  | [], [], [] => true
  | obj :: os, next :: ns, id :: pc :: code =>
      id == obj && pc == next && release os ns code
  | _, _, _ => false

theorem release_stack (owners targets code : List Nat) (runs : release owners targets code = true) :
    owners.length = targets.length ∧ code = (owners.zip targets).flatMap (fun i => [i.1,i.2]) := by
  induction owners generalizing targets code with
  | nil => cases targets <;> cases code <;> simp_all [release]
  | cons o os ih =>
    cases targets with
    | nil => simp [release] at runs
    | cons n ns =>
      rcases code with _|⟨a,(_|⟨b,tail⟩)⟩
      · simp [release] at runs
      · simp [release] at runs
      simp only [release,Bool.and_eq_true,beq_iff_eq] at runs
      obtain ⟨⟨rfl,rfl⟩,t⟩ := runs
      obtain ⟨h,rfl⟩ := ih ns tail t
      simp [h]

def returnPC (p : Program) (x : Request) (failed : Bool) : Option Nat :=
  match x with
  | .empty _ => p.resultU[12 + failed.toNat]?
  | .pair .. => p.resultB[16 + failed.toNat]?

def unwind (p : Program) (x : Request) : Except String BackendReport → Option AnalysisReturn
  | .ok report => do
    match ← returnPC p x false with
    | 28 =>
      let 54 :: 62 :: code := p.okU | none
      if release [36,5] [31,34] code then some (.success report) else none
    | 51 =>
      let 95 :: 105 :: code := p.okB | none
      if release [76,74,34,19] [54,55,56,61] code then some (.success report) else none
    | _ => none
  | .error text => do
    match ← returnPC p x true with
    | 29 =>
      let 61 :: code := p.errU | none
      if release [54,36,5] [32,33,34] code then some (.invalidWitness text) else none
    | 52 =>
      let 104 :: code := p.errB | none
      if release [95,76,74,34,19] [57,58,59,60,61] code then some (.invalidWitness text) else none
    | _ => none

theorem unwind_exact (ok : decode mir cli = some p) (x : Request)
    (result : Except String BackendReport) :
    unwind p x result = some (match result with
      | .ok report => .success report
      | .error text => .invalidWitness text) := by
  rw [(decode_iff.mp ok).2]
  cases x <;> cases result <;> rfl

def failed : AnalysisReturn → Bool
  | .success _ | .frontend (.unsupported ..) => false
  | .frontend (.input ..) | .invalidWitness _ => true

def resume (p : Program) (v : AnalysisReturn) : Option AnalysisReturn := do
  if p.resume.take 4 != [102,84,101,85] then none else
  let pc ← p.resume[4 + (failed v).toNat]?
  match pc with
  | 86 => if (p.resume.drop 7).take 3 == [133,109,88] then some v else none
  | 87 => if p.resume.drop 10 == [132,134] then some v else none
  | _ => none

theorem resume_exact (ok : decode mir cli = some p) (v : AnalysisReturn) :
    resume p v = some v := by
  rw [(decode_iff.mp ok).2]
  cases v with
  | frontend e => cases e <;> rfl
  | invalidWitness | success => rfl


open RustSearchMachine (Query)
open RustSearchDriver (Stop Report)

/-- BackendStatus::Found, Exhausted, StateLimit and Timeout respectively.
Both timeout locations have the same outer status and separate driver traces. -/
def stopTag : Stop → Nat
  | .found _ => 0
  | .exhausted => 1
  | .stateLimit .. => 2
  | .timeoutHead _ | .timeoutExpansion .. => 3

def decidePC (p : Program) (q : Query) (stop : Stop) : Option Nat := do
  match q with
  | .single _ => p.statusU[stopTag stop]?
  | .product kind .. =>
    let pc ← p.statusB[stopTag stop]?
    match pc with
    | 6 => p.statusB[13 + pairTag kind]?
    | 5 => p.statusB[7 + pairTag kind]?
    | _ => some pc

/-- The projected BackendReport retains the word but leaves its relation
field untrusted until validation on the original machine(s). -/
def draft (p : Program) {q : Query} (limit : Nat) (worker : Report q) : Option BackendReport := do
  let nodes := worker.after.store.nodes.length
  let steps := worker.after.generated
  let found := fun verdict => do
    let .found word := worker.reason | none
    let text ← WitnessReplay.materialize limit word
    some (⟨.decided,some verdict,some text,none,nodes,steps⟩ : BackendReport)
  match ← decidePC p q worker.reason with
  | 6 | 12 | 13 => found false
  | 14 => found true
  | 5 | 20 | 21 => some ⟨.decided,some true,none,none,nodes,steps⟩
  | 22 => some ⟨.decided,some false,none,none,nodes,steps⟩
  | 3 => some ⟨.timeout,none,none,none,nodes,steps⟩
  | 4 => some ⟨.stateLimit,none,none,none,nodes,steps⟩
  | _ => none

theorem draft_exact (ok : decode mir cli = some p) {q : Query} (limit : Nat)
    (worker : Report q) : draft p limit worker = WitnessReplay.draft limit worker := by
  rw [(decode_iff.mp ok).2]
  cases q with
  | single =>
    obtain ⟨reason,_⟩ := worker
    cases reason <;> rfl
  | product k =>
    obtain ⟨reason,_⟩ := worker
    cases k <;> cases reason <;> rfl

/-- The call chain has no result parameter. The worker produces the
state from which the draft is materialized. The validator consumes
that draft and the graph pair in original order. -/
def finish (ctx : Canonical.Context) (pg : CommandTrace.Program ctx.pin)
    (p : Program) (viaCLI : Bool) (x : Request) (b : Prepared) : Option AnalysisReturn := do
  if workerSlots p viaCLI x ≠ some (operands x) then none else
  let found ← Pipeline.workers pg.pipeline b.query b.profile ctx.cfg.cap.toNat
    ctx.cfg.deadline.toNat ctx.clock
  if reportSlots p x ≠ some (reportArgs x) then none else
  let draft ← draft p (WitnessReplay.allowance ctx.cfg.cap.toNat) found
  if validatorSlots p x ≠ some (validatorArgs x) then none else
  let result ← WitnessReplay.validatePrepared pg.pipeline.validator b draft
  unwind p x result

theorem finish_exact (ctx : Canonical.Context) (pg : CommandTrace.Program ctx.pin)
    (ok : decode ctx.pin.mir pg.cli = some p) (viaCLI : Bool) (x : Request) (b : Prepared) :
    finish ctx pg p viaCLI x b = Pipeline.finish ctx pg.pipeline b := by
  simp only [finish,draft_exact ok,workerSlots_exact ok,reportSlots_exact ok,validatorSlots_exact ok,
    unwind_exact ok,ne_eq,not_true_eq_false,↓reduceIte,Pipeline.finish,WitnessReplay.validateRun,
    bind_assoc]
  rfl

def runBody (ctx : Canonical.Context) (pg : CommandTrace.Program ctx.pin)
    (p : Program) (viaCLI : Bool) (x : Request) : Option AnalysisReturn := do
  let request ← entry p x
  match ← read p pg.pipeline.parser ctx.cfg request with
  | .error error => return .frontend error
  | .ok query =>
    let b ← build p pg.pipeline.base.frontend ctx.first query
    if Resource.prepareCheck ctx.cfg.cap.toNat b then finish ctx pg p viaCLI request b else none

theorem runBody_exact (ctx : Canonical.Context) (pg : CommandTrace.Program ctx.pin)
    (ok : decode ctx.pin.mir pg.cli = some p) (viaCLI : Bool) (x : Request) :
    runBody ctx pg p viaCLI x = Pipeline.analyze ctx pg.pipeline x := by
  have h := (SourceBridgeSelector.selector_resolves ctx.route).mpr ctx.accepted.1
  simp only [runBody,entry_exact ok,read_exact ok,build_exact ok,finish_exact ctx pg ok,
    Pipeline.analyze,SourceBridgeSelector.checked_selector,Bind.bind,Option.bind_some,h,
    ne_eq,not_true_eq_false,↓reduceIte,Pipeline.guarded]
  rfl

def analyze (ctx : Canonical.Context) (pg : CommandTrace.Program ctx.pin)
    (p : Program) (x : Request) : Option AnalysisReturn := do
  if accepts p ctx.route ctx.cfg then
    let input ← dispatch p x
    let result ← runBody ctx pg p true input
    resume p result
  else none

def direct (ctx : Canonical.Context) (pg : CommandTrace.Program ctx.pin)
    (p : Program) (x : Request) : Option AnalysisReturn := do
  let input ← convenience p x
  runBody ctx pg p false input

theorem analyze_exact (ctx : Canonical.Context) (pg : CommandTrace.Program ctx.pin)
    (ok : decode ctx.pin.mir pg.cli = some p) (x : Request) :
    analyze ctx pg p x = Pipeline.analyze ctx pg.pipeline x := by
  have accepted := (accepts_iff ok ctx.route ctx.cfg).mpr ctx.accepted
  simp only [analyze,accepted,↓reduceIte,dispatch_exact ok,Bind.bind,Option.bind_some,
    runBody_exact ctx pg ok,resume_exact ok]
  cases Pipeline.analyze ctx pg.pipeline x <;> rfl

theorem direct_exact (ctx : Canonical.Context) (pg : CommandTrace.Program ctx.pin)
    (ok : decode ctx.pin.mir pg.cli = some p) (x : Request) :
    direct ctx pg p x = analyze ctx pg p x := by
  simp only [direct,convenience_exact ok,Bind.bind,Option.bind_some,runBody_exact ctx pg ok,
    analyze_exact ctx pg ok]

variable {ctx : Canonical.Context} {pg : CommandTrace.Program ctx.pin} {x : Request}
  {query : QueryInput} {b : Prepared}

theorem from_text (ok : decode ctx.pin.mir pg.cli = some p)
    (width : Observed.InRange x) (same : ctx.second = ctx.first)
    (accepted : Trust.Frontend.checked pg.pipeline.base.frontend ctx.cfg ctx.first x = some (query,b)) :
    ∃ report, analyze ctx pg p x = some (.success report) ∧
      AnalysisResult (Process.workers pg.pipeline.base.image) ctx x query b report := by
  rw [analyze_exact ctx pg ok]
  exact Pipeline.from_text width same accepted

theorem success_iff (ok : decode ctx.pin.mir pg.cli = some p)
    (width : Observed.InRange x) (same : ctx.second = ctx.first) (report : BackendReport) :
    analyze ctx pg p x = some (.success report) ↔
      ∃ query b, Trust.Frontend.checked pg.pipeline.base.frontend ctx.cfg ctx.first x = some (query,b) ∧
        AnalysisResult (Process.workers pg.pipeline.base.image) ctx x query b report := by
  rw [analyze_exact ctx pg ok]
  exact Pipeline.success_iff width same report

theorem left_error (ok : decode ctx.pin.mir pg.cli = some p)
    (k : ProductQuery) (l r : String) (width : l.utf8ByteSize < 2^64) {error}
    (failed : Parse.run ctx.cfg l = .error error) :
    analyze ctx pg p (.pair k l r) = some (.frontend (frontendFailure .left error)) := by
  rw [analyze_exact ctx pg ok,Pipeline.analyze_exact]
  apply SourceProcess.frontend_error
  rw [← Trust.ClassEscape.read_exact _ _ _ _ pg.pipeline.same]
  exact Trust.ClassEscape.left_failure _ _ _ _ _ width failed

theorem right_error (ok : decode ctx.pin.mir pg.cli = some p)
    (k : ProductQuery) (l r : String) (width : l.utf8ByteSize < 2^64)
    (size : r.utf8ByteSize < 2^64) {tree error}
    (read : Parse.run ctx.cfg l = .ok tree) (failed : Parse.run ctx.cfg r = .error error) :
    analyze ctx pg p (.pair k l r) = some (.frontend (frontendFailure .right error)) := by
  rw [analyze_exact ctx pg ok,Pipeline.analyze_exact]
  apply SourceProcess.frontend_error
  rw [← Trust.ClassEscape.read_exact _ _ _ _ pg.pipeline.same]
  exact Trust.ClassEscape.right_failure _ _ _ _ _ width size read failed

open RegexSourceLanguage (PatternLanguage)

/-- A single witness of execution ties both callers to the actual owned
state, the first timeout if any, the selected verdict and the final,
replayed report. The validation consumes the draft of that same state. -/
structure Qualified (ctx : Canonical.Context) (pg : CommandTrace.Program ctx.pin)
    (p : Program) (x : Request) (q : QueryInput) (built : Prepared)
    (report : BackendReport) (meaning : Prop) : Prop where
  source : Trust.Frontend.checked pg.pipeline.base.frontend ctx.cfg ctx.first x = some (q,built)
  cliCall : analyze ctx pg p x = some (.success report)
  directCall : direct ctx pg p x = some (.success report)
  model : AnalysisResult (Process.workers pg.pipeline.base.image) ctx x q built report
  definitive : report.verdict.isSome = true ↔
    RelationModel.Fit built.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.clock
  yes : report.verdict = some true ↔
    RelationModel.Fit built.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.clock ∧ meaning
  no : report.verdict = some false ↔
    RelationModel.Fit built.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.clock ∧ ¬ meaning
  unknown : report.verdict = none ↔
    ¬ RelationModel.Fit built.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.clock
  owned : ∃ actual initial,
    Pipeline.workers pg.pipeline built.query built.profile ctx.cfg.cap.toNat
      ctx.cfg.deadline.toNat ctx.clock = some actual ∧
    RustSearchDriver.DriverTrace built.profile ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.clock
      initial 0 actual ∧
    PollPrefix ctx.clock ctx.cfg.deadline.toNat 0 actual.after.observations (Stop.timedOut actual.reason) ∧
    draft p (WitnessReplay.allowance ctx.cfg.cap.toNat) actual = some (beforeValidation actual) ∧
    WitnessReplay.validatePrepared pg.pipeline.validator built (beforeValidation actual) = some (.ok report)

theorem qualified (ok : decode ctx.pin.mir pg.cli = some p)
    (width : Observed.InRange x) (same : ctx.second = ctx.first)
    (accepted : Trust.Frontend.checked pg.pipeline.base.frontend ctx.cfg ctx.first x = some (query,b)) :
    ∃ report, Qualified ctx pg p x query b report (Request.holds ctx.cfg.policy x) := by
  obtain ⟨report,returned,model⟩ := from_text ok width same accepted
  have room := ((Trust.Frontend.checked_iff _ _ _ _ _ _ width).mp accepted).2.2
  obtain ⟨actual,initial,ran,trace,polls,replayed⟩ := model.execution
  refine ⟨report,accepted,returned,(direct_exact ctx pg ok x).trans returned,model,
    model.complete.definitive,model.complete.yes,model.complete.no,model.complete.unknown,
    actual,initial,?_,trace,polls,?_,?_⟩
  · rw [Pipeline.workers_agree pg.pipeline b _ _ _ room]
    exact ran
  · rw [draft_exact ok]
    exact WitnessReplay.draft_exact trace
  · rw [WitnessReplay.pinned_exact pg.pipeline.validator (SourceMatch.Fix04.ProcessPin.nfa_bound ctx.pin.loaded)]
    exact replayed

theorem includes (ok : decode ctx.pin.mir pg.cli = some p) (l r : String)
    (width : Observed.InRange (.pair .inclusion l r)) (same : ctx.second = ctx.first)
    (accepted : Trust.Frontend.checked pg.pipeline.base.frontend ctx.cfg ctx.first
      (.pair .inclusion l r) = some (query,b)) :
    ∃ report, Qualified ctx pg p (.pair .inclusion l r) query b report
      (Set.Subset (α := List Scalar) (PatternLanguage ctx.cfg.policy l.toList)
        (PatternLanguage ctx.cfg.policy r.toList)) :=
  qualified ok width same accepted

theorem overlaps (ok : decode ctx.pin.mir pg.cli = some p) (l r : String)
    (width : Observed.InRange (.pair .overlap l r)) (same : ctx.second = ctx.first)
    (accepted : Trust.Frontend.checked pg.pipeline.base.frontend ctx.cfg ctx.first
      (.pair .overlap l r) = some (query,b)) :
    ∃ report, Qualified ctx pg p (.pair .overlap l r) query b report
      (∃ word, word ∈ PatternLanguage ctx.cfg.policy l.toList ∧
        word ∈ PatternLanguage ctx.cfg.policy r.toList) :=
  qualified ok width same accepted

theorem equivalent (ok : decode ctx.pin.mir pg.cli = some p) (l r : String)
    (width : Observed.InRange (.pair .equivalence l r)) (same : ctx.second = ctx.first)
    (accepted : Trust.Frontend.checked pg.pipeline.base.frontend ctx.cfg ctx.first
      (.pair .equivalence l r) = some (query,b)) :
    ∃ report, Qualified ctx pg p (.pair .equivalence l r) query b report
      (PatternLanguage ctx.cfg.policy l.toList = PatternLanguage ctx.cfg.policy r.toList) :=
  qualified ok width same accepted

theorem empty (ok : decode ctx.pin.mir pg.cli = some p) (t : String)
    (width : Observed.InRange (.empty t)) (same : ctx.second = ctx.first)
    (accepted : Trust.Frontend.checked pg.pipeline.base.frontend ctx.cfg ctx.first
      (.empty t) = some (query,b)) :
    ∃ report, Qualified ctx pg p (.empty t) query b report
      (PatternLanguage ctx.cfg.policy t.toList = (∅ : Set (List Scalar))) :=
  qualified ok width same accepted

theorem all_commands (ok : decode ctx.pin.mir pg.cli = some p)
    (width : Observed.InRange x) (same : ctx.second = ctx.first)
    (accepted : Trust.Frontend.checked pg.pipeline.base.frontend ctx.cfg ctx.first x = some (query,b)) :
    ∃ report, Qualified ctx pg p x query b report (Request.holds ctx.cfg.policy x) := by
  cases x with
  | empty t => exact empty ok t width same accepted
  | pair k l r =>
    cases k with
    | overlap => exact overlaps ok l r width same accepted
    | inclusion => exact includes ok l r width same accepted
    | equivalence => exact equivalent ok l r width same accepted

/-- The scanner admits selected sites only. The command loader also
requires the exact CLI bytes paired with the loaded library bytes. -/
theorem paired (ok : decode ctx.pin.mir pg.cli = some p) :
    ctx.pin.files.builtin.publicFiles.nfa.mir = ctx.pin.mir.toUTF8 ∧
    ctx.pin.files.builtin.publicFiles.cli = pg.cli.toUTF8 ∧
    candidate (Artifact.rows ctx.pin.mir).toArray (Artifact.rows pg.cli).toArray = some p :=
  ⟨ctx.pin.same,pg.identical,(decode_iff.mp ok).1⟩

theorem reject_foreign_cli (pin : Canonical.Capture)
    (different : pin.files.builtin.publicFiles.cli ≠ cli.toUTF8) :
    CommandTrace.load pin cli = none := by
  unfold CommandTrace.load
  rw [dite_eq_right different]

theorem invalid_continuation (ok : decode mir cli = some p)
    (x : Request) (text : String) :
    (unwind p x (.error text)).bind (resume p) = some (.invalidWitness text) := by
  rw [unwind_exact ok]
  exact resume_exact ok (.invalidWitness text)

/-- With a compiled pair (or singleton), a rejected draft cannot escape
as a successful report even when the worker itself returned normally. -/
theorem invalid_draft (ok : decode ctx.pin.mir pg.cli = some p)
    (x : Request) (viaCLI : Bool) (b : Prepared) (actual : Report b.query)
    (raw : BackendReport) (text : String)
    (ran : Pipeline.workers pg.pipeline b.query b.profile ctx.cfg.cap.toNat
      ctx.cfg.deadline.toNat ctx.clock = some actual)
    (made : draft p (WitnessReplay.allowance ctx.cfg.cap.toNat) actual = some raw)
    (rejected : WitnessReplay.validatePrepared pg.pipeline.validator b raw = some (.error text)) :
    finish ctx pg p viaCLI x b = some (.invalidWitness text) := by
  simp only [finish,workerSlots_exact ok,reportSlots_exact ok,validatorSlots_exact ok,
    ne_eq,not_true_eq_false,↓reduceIte,ran,Bind.bind,Option.bind_some,made,rejected,
    unwind_exact ok]

end RegexRel.SourceRelation.Checked.CallRoute
