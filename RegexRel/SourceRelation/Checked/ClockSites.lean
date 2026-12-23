module

public import RegexRel.SourceRelation.Checked.Observed

/-! The clock projection on successful analysis and rendering branches.
Read the captured origin registers, elapsed borrows, comparison operators
and clock writes. Checks at the surrounding fixed statements identify
the producing and consuming blocks. Unwinding, foreign code and the
actual readings of Instant remain external. The sorted event stream
uses absolute nanoseconds, including all interval origins. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.ClockSites

open SourceMatch
open RelationModel (Request)
open Clock (Trace GuardSite Event Site Poll)

structure Link where
  saved : Nat
  loaded : Nat
  deriving DecidableEq, Repr

structure Guard where
  loaded : Nat
  strict : Bool
  deriving DecidableEq, Repr

structure Path where
  parse : Link
  build : Link
  search : Nat
  head : Guard
  edge : Guard
  found : Nat
  stops : List Nat
  extract : Link
  validate : Link
  write : Nat
  deriving DecidableEq, Repr

structure Render where
  timer : Link
  write : Nat
  deriving DecidableEq, Repr

structure Program where
  one : Path
  two : Path
  stopped : Nat
  text : Render
  json : Render
  timing : Trust.TimingProgram
  deriving DecidableEq, Repr

def canonical : Program :=
  ⟨⟨⟨4,4⟩,⟨35,35⟩,3,⟨3,false⟩,⟨3,false⟩,3,[3,3,3,3],⟨42,42⟩,⟨7,7⟩,4⟩,
   ⟨⟨18,18⟩,⟨73,73⟩,5,⟨5,false⟩,⟨5,false⟩,5,[5,5,5,5],⟨53,53⟩,⟨9,9⟩,4⟩,
   4,⟨⟨174,174⟩,5⟩,⟨⟨137,137⟩,5⟩,Trust.pinnedTimingProgram⟩

/-- A one-based site in the printed MIR. The literal fragments must match
the complete line outside the decoded value, including continuation labels. -/
structure Probe where
  line : Nat
  before : String
  after : String
  deriving Repr

def Probe.read (s : Probe) (ls : Array String) : Option String := do
  Trust.between s.before s.after (← ls[s.line - 1]?)

def reg (ls : Array String) (s : Probe) : Option Nat := do
  let t ← s.read ls
  let n ← t.toNat?
  guard (toString n == t)
  return n

def comparison (ls : Array String) (s : Probe) : Option Bool := do
  match ← s.read ls with
  | "ge" => some false
  | "gt" => some true
  | _ => none

theorem reg_exact {ls : Array String} {s : Probe} {n : Nat} (ok : reg ls s = some n) :
    ∃ row, ls[s.line - 1]? = some row ∧ Trust.between s.before s.after row = some (toString n) := by
  obtain ⟨txt,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨line,atLine,parsed⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨a,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,valid,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  have same : toString n = txt := by
    simp [guard] at valid
    exact valid
  exact ⟨line,atLine,by rw [same]; exact parsed⟩

def fixed (ls : Array String) (anchors : List (Nat × String)) : Bool :=
  anchors.all fun (line,expected) => ls[line - 1]? == some expected

theorem fixed_exact {ls : Array String} {anchors : List (Nat × String)}
    (ok : fixed ls anchors = true) {i : Nat} {line : String} (mem : (i,line) ∈ anchors) :
    ls[i-1]? = some line :=
  beq_iff_eq.mp (List.all_eq_true.mp ok (i,line) mem)

def librarySites : List (Nat × String) := [
  ⟨73830, "fn analyze_binary_with_backend(_1: Query, _2: &str, _3: &str, _4: &Config, _5: &dyn RelationBackend) -> Result<report::Report, AnalyzeError> {"⟩,
  ⟨74151, "        _49 = Instant::elapsed(move _50) -> [return: bb30, unwind unreachable];"⟩,
  ⟨74252, "        _78 = Instant::elapsed(move _79) -> [return: bb42, unwind unreachable];"⟩,
  ⟨74291, "        _95 = report_from_binary_outcome(copy _1, copy _96, copy _97, copy _89, copy _4, copy _49, copy _78, copy _5) -> [return: bb48, unwind unreachable];"⟩,
  ⟨74298, "        _99 = validate_binary_witness(copy _100, copy _1, copy _101, copy _102) -> [return: bb49, unwind unreachable];"⟩,
  ⟨74374, "fn analyze_empty_with_backend(_1: &str, _2: &Config, _3: &dyn RelationBackend) -> Result<report::Report, AnalyzeError> {"⟩,
  ⟨74523, "        _21 = Instant::elapsed(move _22) -> [return: bb12, unwind unreachable];"⟩,
  ⟨74595, "        _38 = Instant::elapsed(move _39) -> [return: bb19, unwind unreachable];"⟩,
  ⟨74632, "        _54 = report_from_empty_outcome(copy _55, copy _50, copy _2, copy _21, copy _38, copy _3) -> [return: bb25, unwind unreachable];"⟩,
  ⟨74638, "        _57 = validate_empty_witness(copy _58, copy _59) -> [return: bb26, unwind unreachable];"⟩,
  ⟨13240, "fn analysis::search_product(_1: Query, _2: &Nfa, _3: &Nfa, _4: &Config) -> BackendResult {"⟩,
  ⟨13458, "        _7 = copy ((*_4).2: u64);"⟩,
  ⟨13459, "        _6 = Duration::from_millis(move _7) -> [return: bb2, unwind unreachable];"⟩,
  ⟨13524, "        _29 = Instant::elapsed(move _30) -> [return: bb14, unwind unreachable];"⟩,
  ⟨13528, "        _28 = &_29;"⟩,
  ⟨13529, "        _31 = &_6;"⟩,
  ⟨13534, "        switchInt(move _27) -> [0: bb18, otherwise: bb16];"⟩,
  ⟨13538, "        _32 = BackendStatus::Timeout;"⟩,
  ⟨13588, "        _51 = Instant::elapsed(move _52) -> [return: bb27, unwind unreachable];"⟩,
  ⟨13592, "        _50 = &_51;"⟩,
  ⟨13593, "        _49 = Duration::as_millis(move _50) -> [return: bb28, unwind unreachable];"⟩,
  ⟨13611, "        _59 = Instant::elapsed(move _60) -> [return: bb32, unwind unreachable];"⟩,
  ⟨13615, "        _58 = &_59;"⟩,
  ⟨13616, "        _57 = Duration::as_millis(move _58) -> [return: bb33, unwind unreachable];"⟩,
  ⟨13633, "        _0 = BackendResult { status: move _61, witness: move _62, relation: move _63, visited_states: move _65, generated_transitions: move _67, analysis_ms: copy _49, witness_extraction_ms: copy _57 };"⟩,
  ⟨13708, "        _91 = Instant::elapsed(move _92) -> [return: bb53, unwind unreachable];"⟩,
  ⟨13716, "        _90 = &_91;"⟩,
  ⟨13717, "        _93 = &_6;"⟩,
  ⟨13722, "        switchInt(move _89) -> [0: bb57, otherwise: bb55];"⟩,
  ⟨13726, "        _94 = BackendStatus::Timeout;"⟩,
  ⟨13901, "fn analysis::search_single(_1: &Nfa, _2: &Config) -> BackendResult {"⟩,
  ⟨14089, "        _5 = copy ((*_2).2: u64);"⟩,
  ⟨14090, "        _4 = Duration::from_millis(move _5) -> [return: bb2, unwind unreachable];"⟩,
  ⟨14151, "        _26 = Instant::elapsed(move _27) -> [return: bb13, unwind unreachable];"⟩,
  ⟨14155, "        _25 = &_26;"⟩,
  ⟨14156, "        _28 = &_4;"⟩,
  ⟨14161, "        switchInt(move _24) -> [0: bb17, otherwise: bb15];"⟩,
  ⟨14165, "        _29 = BackendStatus::Timeout;"⟩,
  ⟨14195, "        _40 = Instant::elapsed(move _41) -> [return: bb22, unwind unreachable];"⟩,
  ⟨14199, "        _39 = &_40;"⟩,
  ⟨14200, "        _38 = Duration::as_millis(move _39) -> [return: bb23, unwind unreachable];"⟩,
  ⟨14218, "        _48 = Instant::elapsed(move _49) -> [return: bb27, unwind unreachable];"⟩,
  ⟨14222, "        _47 = &_48;"⟩,
  ⟨14223, "        _46 = Duration::as_millis(move _47) -> [return: bb28, unwind unreachable];"⟩,
  ⟨14241, "        _0 = BackendResult { status: move _50, witness: move _51, relation: move _52, visited_states: move _55, generated_transitions: move _57, analysis_ms: copy _38, witness_extraction_ms: copy _46 };"⟩,
  ⟨14298, "        _75 = Instant::elapsed(move _76) -> [return: bb44, unwind unreachable];"⟩,
  ⟨14306, "        _74 = &_75;"⟩,
  ⟨14307, "        _77 = &_4;"⟩,
  ⟨14312, "        switchInt(move _73) -> [0: bb48, otherwise: bb46];"⟩,
  ⟨14316, "        _78 = BackendStatus::Timeout;"⟩,
  ⟨14477, "fn analysis::stopped_result(_1: BackendStatus, _2: usize, _3: usize, _4: Instant) -> BackendResult {"⟩,
  ⟨14494, "        _9 = Instant::elapsed(move _10) -> [return: bb1, unwind unreachable];"⟩,
  ⟨14498, "        _8 = &_9;"⟩,
  ⟨14499, "        _7 = Duration::as_millis(move _8) -> [return: bb2, unwind unreachable];"⟩,
  ⟨14503, "        _0 = BackendResult { status: copy _1, witness: move _5, relation: move _6, visited_states: copy _2, generated_transitions: copy _3, analysis_ms: move _7, witness_extraction_ms: const 0_u128 };"⟩,
  ⟨15378, "fn report_from_binary_outcome(_1: Query, _2: &Nfa, _3: &Nfa, _4: BackendResult, _5: &Config, _6: Duration, _7: Duration, _8: &dyn RelationBackend) -> report::Report {"⟩,
  ⟨15591, "        _0 = base_report(copy _1, copy _9, copy _12, copy _10, copy _11, move _49, move _51, copy _4, copy _5, copy _6, copy _7, copy _8) -> [return: bb27, unwind unreachable];"⟩,
  ⟨15706, "fn report_from_empty_outcome(_1: &Nfa, _2: BackendResult, _3: &Config, _4: Duration, _5: Duration, _6: &dyn RelationBackend) -> report::Report {"⟩,
  ⟨15814, "        _0 = base_report(move _27, copy _7, copy _10, copy _8, copy _9, move _28, move _30, copy _2, copy _3, copy _4, copy _5, copy _6) -> [return: bb12, unwind unreachable];"⟩,
  ⟨15872, "fn base_report(_1: Query, _2: Verdict, _3: std::option::Option<Witness>, _4: &str, _5: &str, _6: usize, _7: std::option::Option<usize>, _8: BackendResult, _9: &Config, _10: Duration, _11: Duration, _12: &dyn RelationBackend) -> report::Report {"⟩,
  ⟨15923, "        _15 = &_10;"⟩,
  ⟨15924, "        _14 = Duration::as_millis(move _15) -> [return: bb1, unwind unreachable];"⟩,
  ⟨15928, "        _17 = &_11;"⟩,
  ⟨15929, "        _16 = Duration::as_millis(move _17) -> [return: bb2, unwind unreachable];"⟩,
  ⟨15933, "        _18 = copy (_8.5: u128);"⟩,
  ⟨15934, "        _19 = copy (_8.6: u128);"⟩,
  ⟨15935, "        _20 = <Timings as Default>::default() -> [return: bb3, unwind unreachable];"⟩,
  ⟨15939, "        _13 = Timings { parsing_ms: move _14, automata_build_ms: move _16, backend_ms: move _18, witness_extraction_ms: move _19, witness_validation_ms: copy (_20.4: u128), rendering_ms: copy (_20.5: u128), total_ms: copy (_20.6: u128) };"⟩,
  ⟨15940, "        _22 = &mut _13;"⟩,
  ⟨15941, "        _21 = Timings::refresh_total(move _22) -> [return: bb4, unwind unreachable];"⟩,
  ⟨16474, "fn validate_binary_witness(_1: &mut report::Report, _2: Query, _3: &Nfa, _4: &Nfa) -> Result<(), AnalyzeError> {"⟩,
  ⟨16554, "        _5 = move ((_6 as Some).0: &mut report::Witness);"⟩,
  ⟨16642, "        _36 = Instant::elapsed(move _37) -> [return: bb20, unwind unreachable];"⟩,
  ⟨16646, "        _35 = &_36;"⟩,
  ⟨16647, "        _34 = Duration::as_millis(move _35) -> [return: bb21, unwind unreachable];"⟩,
  ⟨16652, "        _39 = &mut (((*_1).7: report::Statistics).7: report::Timings);"⟩,
  ⟨16653, "        _38 = Timings::refresh_total(move _39) -> [return: bb22, unwind unreachable];"⟩,
  ⟨16676, "fn validate_empty_witness(_1: &mut report::Report, _2: &Nfa) -> Result<(), AnalyzeError> {"⟩,
  ⟨16731, "        _3 = move ((_4 as Some).0: &mut report::Witness);"⟩,
  ⟨16793, "        _25 = Instant::elapsed(move _26) -> [return: bb15, unwind unreachable];"⟩,
  ⟨16797, "        _24 = &_25;"⟩,
  ⟨16798, "        _23 = Duration::as_millis(move _24) -> [return: bb16, unwind unreachable];"⟩,
  ⟨16803, "        _28 = &mut (((*_1).7: report::Statistics).7: report::Timings);"⟩,
  ⟨16804, "        _27 = Timings::refresh_total(move _28) -> [return: bb17, unwind unreachable];"⟩]

def cliSites : List (Nat × String) := [
  ⟨26049, "fn run(_1: Cli) -> Result<u8, (u8, std::string::String)> {"⟩,
  ⟨26906, "        _135 = copy (((_99.7: regexrel::report::Statistics).7: regexrel::report::Timings).5: u128);"⟩,
  ⟨26907, "        _136 = copy (((_99.7: regexrel::report::Statistics).7: regexrel::report::Timings).6: u128);"⟩,
  ⟨26933, "        _148 = Instant::elapsed(move _149) -> [return: bb95, unwind unreachable];"⟩,
  ⟨26942, "        _147 = &_148;"⟩,
  ⟨26943, "        _146 = Duration::as_millis(move _147) -> [return: bb96, unwind unreachable];"⟩,
  ⟨26948, "        _151 = &mut ((_99.7: regexrel::report::Statistics).7: regexrel::report::Timings);"⟩,
  ⟨26949, "        _150 = Timings::refresh_total(move _151) -> [return: bb97, unwind unreachable];"⟩,
  ⟨26954, "        _155 = const \"rendering_ms\";"⟩,
  ⟨26955, "        _156 = copy (((_99.7: regexrel::report::Statistics).7: regexrel::report::Timings).5: u128);"⟩,
  ⟨26956, "        _153 = patch_json_number(copy _154, move _155, copy _135, move _156) -> [return: bb98, unwind unreachable];"⟩,
  ⟨26970, "        _162 = const \"total_ms\";"⟩,
  ⟨26971, "        _163 = copy (((_99.7: regexrel::report::Statistics).7: regexrel::report::Timings).6: u128);"⟩,
  ⟨26972, "        _160 = patch_json_number(copy _161, move _162, copy _136, move _163) -> [return: bb102, unwind unreachable];"⟩,
  ⟨27028, "        _180 = Instant::elapsed(move _181) -> [return: bb112, unwind unreachable];"⟩,
  ⟨27032, "        _179 = &_180;"⟩,
  ⟨27033, "        _178 = Duration::as_millis(move _179) -> [return: bb113, unwind unreachable];"⟩,
  ⟨27038, "        _183 = &mut ((_99.7: regexrel::report::Statistics).7: regexrel::report::Timings);"⟩,
  ⟨27039, "        _182 = Timings::refresh_total(move _183) -> [return: bb114, unwind unreachable];"⟩,
  ⟨27054, "        _192 = &((_99.7: regexrel::report::Statistics).7: regexrel::report::Timings);"⟩,
  ⟨27055, "        _191 = render_timing_line(copy _192) -> [return: bb117, unwind unreachable];"⟩]

def onePath (ls : Array String) : Option Path := do
  let r11273 ← reg ls ⟨74496, "        _", " = Instant::now() -> [return: bb1, unwind unreachable];"⟩
  let r11299 ← reg ls ⟨74522, "        _22 = &_", ";"⟩
  let r11335 ← reg ls ⟨74580, "        _", " = Instant::now() -> [return: bb17, unwind unreachable];"⟩
  let r11344 ← reg ls ⟨74594, "        _39 = &_", ";"⟩
  let r14085 ← reg ls ⟨14085, "        _", " = Instant::now() -> [return: bb1, unwind unreachable];"⟩
  let r14150 ← reg ls ⟨14150, "        _27 = &_", ";"⟩
  let r14157 ← comparison ls ⟨14157, "        _24 = <Duration as PartialOrd>::", "(move _25, move _28) -> [return: bb14, unwind unreachable];"⟩
  let r14297 ← reg ls ⟨14297, "        _76 = &_", ";"⟩
  let r14308 ← comparison ls ⟨14308, "        _73 = <Duration as PartialOrd>::", "(move _74, move _77) -> [return: bb45, unwind unreachable];"⟩
  let r14194 ← reg ls ⟨14194, "        _41 = &_", ";"⟩
  let r14172 ← reg ls ⟨14172, "        _0 = analysis::stopped_result(move _29, move _30, move _32, copy _", ") -> [return: bb72, unwind unreachable];"⟩
  let r14323 ← reg ls ⟨14323, "        _0 = analysis::stopped_result(move _78, move _79, move _81, copy _", ") -> [return: bb70, unwind unreachable];"⟩
  let r14384 ← reg ls ⟨14384, "        _0 = analysis::stopped_result(move _97, move _98, move _100, copy _", ") -> [return: bb60, unwind unreachable];"⟩
  let r14422 ← reg ls ⟨14422, "        _0 = analysis::stopped_result(move _111, move _112, move _114, copy _", ") -> [return: bb67, unwind unreachable];"⟩
  let r14204 ← reg ls ⟨14204, "        _", " = Instant::now() -> [return: bb24, unwind unreachable];"⟩
  let r14217 ← reg ls ⟨14217, "        _49 = &_", ";"⟩
  let r16732 ← reg ls ⟨16732, "        _", " = Instant::now() -> [return: bb4, unwind unreachable];"⟩
  let r16792 ← reg ls ⟨16792, "        _26 = &_", ";"⟩
  let r16802 ← reg ls ⟨16802, "        ((((*_1).7: report::Statistics).7: report::Timings).", ": u128) = move _23;"⟩
  return ⟨⟨r11273,r11299⟩,⟨r11335,r11344⟩,r14085,⟨r14150,r14157⟩,⟨r14297,r14308⟩,r14194,
    [r14172,r14323,r14384,r14422],⟨r14204,r14217⟩,⟨r16732,r16792⟩,r16802⟩

def twoPath (ls : Array String) : Option Path := do
  let r10911 ← reg ls ⟨74076, "        _", " = Instant::now() -> [return: bb10, unwind unreachable];"⟩
  let r10985 ← reg ls ⟨74150, "        _50 = &_", ";"⟩
  let r11020 ← reg ls ⟨74232, "        _", " = Instant::now() -> [return: bb39, unwind unreachable];"⟩
  let r11034 ← reg ls ⟨74251, "        _79 = &_", ";"⟩
  let r13454 ← reg ls ⟨13454, "        _", " = Instant::now() -> [return: bb1, unwind unreachable];"⟩
  let r13523 ← reg ls ⟨13523, "        _30 = &_", ";"⟩
  let r13530 ← comparison ls ⟨13530, "        _27 = <Duration as PartialOrd>::", "(move _28, move _31) -> [return: bb15, unwind unreachable];"⟩
  let r13707 ← reg ls ⟨13707, "        _92 = &_", ";"⟩
  let r13718 ← comparison ls ⟨13718, "        _89 = <Duration as PartialOrd>::", "(move _90, move _93) -> [return: bb54, unwind unreachable];"⟩
  let r13587 ← reg ls ⟨13587, "        _52 = &_", ";"⟩
  let r13545 ← reg ls ⟨13545, "        _0 = analysis::stopped_result(move _32, move _33, move _35, copy _", ") -> [return: bb84, unwind unreachable];"⟩
  let r13733 ← reg ls ⟨13733, "        _0 = analysis::stopped_result(move _94, move _95, move _97, copy _", ") -> [return: bb82, unwind unreachable];"⟩
  let r13808 ← reg ls ⟨13808, "        _0 = analysis::stopped_result(move _118, move _119, move _121, copy _", ") -> [return: bb72, unwind unreachable];"⟩
  let r13846 ← reg ls ⟨13846, "        _0 = analysis::stopped_result(move _132, move _133, move _135, copy _", ") -> [return: bb79, unwind unreachable];"⟩
  let r13597 ← reg ls ⟨13597, "        _", " = Instant::now() -> [return: bb29, unwind unreachable];"⟩
  let r13610 ← reg ls ⟨13610, "        _60 = &_", ";"⟩
  let r16555 ← reg ls ⟨16555, "        _", " = Instant::now() -> [return: bb4, unwind unreachable];"⟩
  let r16641 ← reg ls ⟨16641, "        _37 = &_", ";"⟩
  let r16651 ← reg ls ⟨16651, "        ((((*_1).7: report::Statistics).7: report::Timings).", ": u128) = move _34;"⟩
  return ⟨⟨r10911,r10985⟩,⟨r11020,r11034⟩,r13454,⟨r13523,r13530⟩,⟨r13707,r13718⟩,r13587,
    [r13545,r13733,r13808,r13846],⟨r13597,r13610⟩,⟨r16555,r16641⟩,r16651⟩

def extract (lib cli : Array String) (timing : Trust.TimingProgram) : Option Program := do
  let one ← onePath lib
  let two ← twoPath lib
  let stopped ← reg lib ⟨14493, "        _10 = &_", ";"⟩
  let r17490 ← reg cli ⟨26908, "        _", " = Instant::now() -> [return: bb89, unwind unreachable];"⟩
  let r17514 ← reg cli ⟨26932, "        _149 = &_", ";"⟩
  let r17529 ← reg cli ⟨26947, "        (((_99.7: regexrel::report::Statistics).7: regexrel::report::Timings).", ": u128) = move _146;"⟩
  let r17599 ← reg cli ⟨27017, "        _", " = Instant::now() -> [return: bb110, unwind unreachable];"⟩
  let r17609 ← reg cli ⟨27027, "        _181 = &_", ";"⟩
  let r17619 ← reg cli ⟨27037, "        (((_99.7: regexrel::report::Statistics).7: regexrel::report::Timings).", ": u128) = move _178;"⟩
  return ⟨one,two,stopped,⟨⟨r17599,r17609⟩,r17619⟩,⟨⟨r17490,r17514⟩,r17529⟩,timing⟩

def candidate (library cli : String) : Option Program := do
  let body := Artifact.rows library
  let a := body.toArray
  let b := (Artifact.rows cli).toArray
  guard (fixed a librarySites && fixed b cliSites)
  let cert ← Trust.certifyTimings body
  extract a b cert.program

def decode (library cli : String) : Option Program := do
  let p ← candidate library cli
  if p = canonical then some p else none

variable {lib cli : String} {p : Program}

theorem decode_iff : decode lib cli = some p ↔ candidate lib cli = some p ∧ p = canonical := by
  unfold decode
  cases c : candidate lib cli with
  | none => simp
  | some q =>
    by_cases e : q = canonical
    · simp [e,eq_comm]
    · simp [e]
      grind

theorem reached (ok : decode lib cli = some p) :
    fixed (Artifact.rows lib).toArray librarySites = true ∧
    fixed (Artifact.rows cli).toArray cliSites = true ∧
    ∃ cert, Trust.certifyTimings (Artifact.rows lib) = some cert ∧
      extract (Artifact.rows lib).toArray (Artifact.rows cli).toArray cert.program = some p := by
  have facts := (decode_iff.mp ok).1
  unfold candidate at facts
  obtain ⟨_,both,body⟩ := Option.bind_eq_some_iff.mp facts
  have guardPassed : fixed (Artifact.rows lib).toArray librarySites &&
      fixed (Artifact.rows cli).toArray cliSites := by
    by_contra miss
    simp [guard,miss] at both
  exact ⟨(Bool.and_eq_true_iff.mp guardPassed).1,(Bool.and_eq_true_iff.mp guardPassed).2,
    Option.bind_eq_some_iff.mp body⟩

def path (p : Program) : Request → Path
  | .empty _ => p.one
  | .pair .. => p.two

def renderer (p : Program) (json : Bool) := if json then p.json else p.text

structure Origins where
  parsing : Nat
  building : Nat
  head : Nat
  edge : Nat
  backend : Nat
  extract : Nat
  validate : Nat
  render : Nat
  deriving DecidableEq, Repr

def expected (t : Trace) : Origins :=
  ⟨t.frontend.parsing.origin,t.frontend.building.origin,t.frontend.searchOrigin,
   t.frontend.searchOrigin,t.frontend.searchOrigin,
   (t.terminal.witness.map (·.extract.origin)).getD 0,
   (t.terminal.witness.map (·.validate.origin)).getD 0,t.terminal.render.origin⟩

/-- Look up a borrowed instant in the local frame. For the build
phase the earlier parse origin is still in scope. The validation timer
belongs to the callee. A missing instant has no clock value. -/
def load (slot : Nat) (frame : List (Nat × Nat)) : Option Nat :=
  match frame with
  | [] => none
  | (key,v) :: rest => if key = slot then some v else load slot rest

theorem lookup_saved (slot value : Nat) (rest : List (Nat × Nat)) :
    load slot ((slot,value) :: rest) = some value := by simp [load]

theorem lookup_earlier (slot other a b : Nat) (diff : slot ≠ other) :
    load slot [(other,b),(slot,a)] = some a := by simp [load,Ne.symm diff]

theorem missing_slot (slot : Nat) (frame : List (Nat × Nat)) :
    load slot frame = none ↔ slot ∉ frame.map Prod.fst := by
  induction frame with
  | nil => simp [load]
  | cons pair rest ih =>
    obtain ⟨key,v⟩ := pair
    by_cases e : key = slot
    · subst key; simp [load]
    · simp [load,e,Ne.symm e,ih]

def resolve (p : Program) (x : Request) (json : Bool) (t : Trace) : Option Origins := do
  let a := path p x
  let z := renderer p json
  let e := expected t
  let parseFrame := [(a.parse.saved,e.parsing)]
  let searchFrame := [(a.search,t.frontend.searchOrigin)]
  let parsing ← load a.parse.loaded parseFrame
  let building ← load a.build.loaded ((a.build.saved,e.building) :: parseFrame)
  let head ← load a.head.loaded searchFrame
  let edge ← load a.edge.loaded searchFrame
  let backend ← if t.terminal.witness.isSome then load a.found searchFrame
    else do
      guard (a.stops == [a.search,a.search,a.search,a.search])
      load p.stopped [(4,t.frontend.searchOrigin)]
  let extract ← load a.extract.loaded ((a.extract.saved,e.extract) :: searchFrame)
  let validate ← load a.validate.loaded [(a.validate.saved,e.validate)]
  let render ← load z.timer.loaded [(z.timer.saved,e.render)]
  return ⟨parsing,building,head,edge,backend,extract,validate,render⟩

theorem resolve_exact (ok : decode lib cli = some p) (x : Request) (json : Bool) (t : Trace) :
    resolve p x json t = some (expected t) := by
  obtain rfl := (decode_iff.mp ok).2
  cases x <;> cases json <;> cases h : t.terminal.witness.isSome <;>
    simp only [resolve,h,Bool.false_eq_true,↓reduceIte] <;> rfl

def siteOrigin (o : Origins) : Site → Option Nat
  | .parseEnd => some o.parsing
  | .buildEnd => some o.building
  | .poll .head => some o.head
  | .poll .edge => some o.edge
  | .foundEnd | .stoppedEnd => some o.backend
  | .extractEnd => some o.extract
  | .validateEnd => some o.validate
  | .renderEnd => some o.render
  | _ => none

/-- The third TSV field is checked before erasing it. -/
structure Reading where
  site : Site
  ticks : Nat
  origin : Option Nat
  deriving DecidableEq, Repr

def Reading.event (r : Reading) : Event := ⟨r.site,r.ticks⟩

def enrich (o : Origins) (e : Event) : Reading := ⟨e.site,e.ticks,siteOrigin o e.site⟩

def readings (t : Trace) : List Reading := t.events.map (enrich (expected t))

theorem erase (t : Trace) : (readings t).map Reading.event = t.events := by
  simp only [readings,List.map_map]
  exact List.map_id _

def terminalKind : List Event → Option Bool
  | ⟨.foundEnd,_⟩ :: _ => some true
  | ⟨.stoppedEnd,_⟩ :: _ => some false
  | _ => none

def splitEvents (ev : List Event) : Option (Trace × List Event) := do
  let (front,rest) ← Clock.readPrefix ev
  let (polls,last) := Clock.readPolls rest
  let found ← terminalKind last
  let (terminal,tail) ← Clock.readTerminal found last
  return (⟨front,polls,terminal⟩,tail)

theorem split_events (t : Trace) (rest : List Event) :
    splitEvents (t.events ++ rest) = some (t,rest) := by
  have ready : Clock.readPolls (t.polls.map Poll.event ++ (t.terminal.events ++ rest)) =
      (t.polls,t.terminal.events ++ rest) := by
    rw [← List.append_assoc,Clock.readPolls_events]
  have terminal := Clock.readTerminal_events t.terminal rest
  unfold splitEvents
  simp only [Clock.Trace.events,List.append_assoc,Clock.readPrefix_events,Bind.bind,
    Option.bind_some,ready]
  have which : terminalKind (t.terminal.events ++ rest) = some t.terminal.witness.isSome := by
    unfold Clock.Terminal.events
    cases t.terminal.witness <;> rfl
  rw [which]
  simp only [Option.bind_some,terminal]
  rfl

def parseEvents (ev : List Event) : Option Trace := do
  let (t,tail) ← splitEvents ev
  guard tail.isEmpty
  return t

theorem parse_events (t : Trace) : parseEvents t.events = some t := by
  have h : splitEvents t.events = some (t,[]) := by simpa using split_events t []
  rw [parseEvents,h]
  rfl

theorem events_injective {t u : Trace} (same : t.events = u.events) : t = u := by
  exact Option.some.inj ((parse_events t).symm.trans ((congrArg parseEvents same).trans (parse_events u)))

def checkReadings (p : Program) (x : Request) (json : Bool) (raw : List Reading) :
    Option Trace := do
  let t ← parseEvents (raw.map Reading.event)
  let o ← resolve p x json t
  if t.valid && decide (raw = t.events.map (enrich o)) then some t else none

theorem check_iff (ok : decode lib cli = some p) (x : Request) (json : Bool)
    (raw : List Reading) (t : Trace) :
    checkReadings p x json raw = some t ↔ t.valid = true ∧ raw = readings t := by
  constructor
  · intro h
    obtain ⟨u,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o,loaded,h⟩ := Option.bind_eq_some_iff.mp h
    cases (resolve_exact ok _ _ _).symm.trans loaded
    split at h
    · rename_i passed
      cases h
      exact ⟨(Bool.and_eq_true_iff.mp passed).1,of_decide_eq_true (Bool.and_eq_true_iff.mp passed).2⟩
    · contradiction
  · rintro ⟨valid,rfl⟩
    rw [checkReadings,erase,parse_events]
    simp [resolve_exact ok,valid,readings]

def decodeEvents (p : Program) (x : Request) (json : Bool) (raw : List Reading) :
    Option (List Event) :=
  (checkReadings p x json raw).map Clock.Trace.events

theorem decodeEvents_iff (ok : decode lib cli = some p) (x : Request) (json : Bool)
    (raw : List Reading) (events : List Event) :
    decodeEvents p x json raw = some events ↔
      ∃ t : Trace, t.valid = true ∧ raw = readings t ∧ events = t.events := by
  simp only [decodeEvents,Option.map_eq_some_iff,check_iff ok,and_assoc]
  exact exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => eq_comm

theorem decodeEvents_trace (ok : decode lib cli = some p) (x : Request) (json : Bool)
    (raw : List Reading) (t : Trace) (valid : t.valid = true) :
    decodeEvents p x json raw = some t.events ↔ raw = readings t := by
  rw [decodeEvents_iff ok]
  constructor
  · rintro ⟨u,_,eq,same⟩
    cases events_injective same
    exact eq
  · exact fun eq => ⟨t,valid,eq,rfl⟩

theorem changed_origin_rejected (ok : decode lib cli = some p) (x : Request) (json : Bool)
    (raw : List Reading) (t : Trace) (shape : raw.map Reading.event = t.events)
    (diff : raw ≠ readings t) :
    decodeEvents p x json raw = none := by
  cases h : decodeEvents p x json raw with
  | none => rfl
  | some events =>
    obtain ⟨u,_,eq,_⟩ := (decodeEvents_iff ok _ _ _ _).mp h
    rw [eq,erase] at shape
    cases events_injective shape
    exact (diff eq).elim

def elapsed (o : Origins) (t : Trace) : MatchJSON.Phases where
  parse := Clock.millis o.parsing t.frontend.parsing.read
  build := Clock.millis o.building t.frontend.building.read
  backend := Clock.millis o.backend t.terminal.backendRead
  extract := (t.terminal.witness.map fun w => Clock.millis o.extract w.extract.read).getD 0
  validate := (t.terminal.witness.map fun w => Clock.millis o.validate w.validate.read).getD 0

def supply (o : Origins) (polls : List Poll) : RustSearchExpand.ObservationSupply := fun i =>
  match polls[i]? with
  | none => 0
  | some poll => Clock.millis (if poll.site = .head then o.head else o.edge) poll.ticks

theorem supply_exact (t : Trace) : supply (expected t) t.polls = t.clock := by
  funext i
  simp only [supply,expected,Clock.Trace.clock,Clock.supply,ite_self]
  cases t.polls[i]? <;> rfl

theorem elapsed_exact (t : Trace) : elapsed (expected t) t = t.phases := by
  unfold elapsed expected Clock.Trace.phases
  cases t.terminal.witness <;> rfl

def expire (p : Program) (x : Request) (t : Trace) (i deadline : Nat) : Option Bool := do
  let a := path p x
  let poll ← t.polls[i]?
  let key := if poll.site = .head then a.head else a.edge
  let origin ← load key.loaded [(a.search,t.frontend.searchOrigin)]
  let nanos := poll.ticks - origin
  return if key.strict then decide (deadline * 1000000 < nanos)
    else decide (deadline * 1000000 ≤ nanos)

theorem expire_exact (ok : decode lib cli = some p) (x : Request) (t : Trace) (i deadline : Nat)
    {poll : Poll} (atPoll : t.polls[i]? = some poll) :
    expire p x t i deadline = some (decide (deadline ≤ t.clock i)) := by
  rw [Clock.poll_observation _ _ _ atPoll]
  simp only [Clock.deadline_iff_ticks]
  obtain rfl := (decode_iff.mp ok).2
  unfold expire
  rw [atPoll]
  cases x <;> cases poll with
  | mk k n => cases k <;> rfl

theorem expire_equality (ok : decode lib cli = some p) (x : Request) (t : Trace) (i deadline : Nat)
    {poll : Poll} (atPoll : t.polls[i]? = some poll)
    (equal : poll.ticks - t.frontend.searchOrigin = deadline * 1000000) :
    expire p x t i deadline = some true := by
  rw [expire_exact ok _ _ _ _ atPoll,decide_eq_true (Clock.poll_at_deadline _ _ _ _ atPoll equal)]

theorem absent_poll (p : Program) (x : Request) (t : Trace) (i deadline : Nat)
    (absent : t.polls.length ≤ i) : expire p x t i deadline = none := by
  simp [expire,List.getElem?_eq_none absent]

/-- Compare the reached guard with the unrounded clock difference. The last
read may be arbitrarily late. Only earlier guards need to be strictly timely. -/
theorem first_expiration (ok : decode lib cli = some p) (x : Request) (t : Trace)
    (i deadline : Nat) (reached : i < t.polls.length) :
    ((∀ j, j < i → expire p x t j deadline = some false) ∧ expire p x t i deadline = some true) ↔
    ((∀ j, j < i → t.clock j < deadline) ∧ deadline ≤ t.clock i) := by
  have eval (k : Nat) (h : k < t.polls.length) :
      expire p x t k deadline = some (decide (deadline ≤ t.clock k)) :=
    expire_exact ok x t k deadline (List.getElem?_eq_getElem h)
  rw [eval i reached]
  simp only [Option.some.injEq,decide_eq_true_eq]
  refine and_congr_left fun _ => ?_
  exact forall_congr' fun j => forall_congr' fun h => by
    simp [eval j (Nat.lt_trans h reached)]

/-- Execute the five checked additions from the admitted library body at
each actually reached total refresh, ignoring the previous total. -/
def refresh (p : Program) (phases : MatchJSON.Phases) (render previous : Nat) : Option Nat :=
  (p.timing.refresh (Trust.timingValues phases render previous)).map (· 6)

theorem refresh_exact (ok : decode lib cli = some p) (phases : MatchJSON.Phases)
    (render previous : Nat) :
    refresh p phases render previous =
      if MatchJSON.sum phases render < 2^128 then some (MatchJSON.sum phases render) else none := by
  obtain ⟨_,_,cert,_,_⟩ := reached ok
  have same : p.timing = cert.program := by
    obtain rfl := (decode_iff.mp ok).2
    exact Option.some.inj (Trust.decoded_timings.symm.trans cert.decoded)
  rw [refresh,same]
  change Trust.refreshFromTimings cert phases render previous = _
  rw [Trust.certified_refresh_service,MatchRelA4ReportLeaves.refresh_total_exact]

def initial (phases : MatchJSON.Phases) : MatchJSON.Phases := {phases with validate := 0}

structure Stages where
  report : Nat
  validated : Nat
  rendered : Nat
  deriving DecidableEq, Repr

def stageTotals (t : Trace) : Stages :=
  ⟨MatchJSON.sum (initial t.phases) 0,MatchJSON.sum t.phases 0,t.total⟩

def refreshAll (p : Program) (x : Request) (json found : Bool) (phases : MatchJSON.Phases)
    (render : Nat) : Option Stages := do
  let base ← refresh p (initial phases) 0 0
  let validated ← if found then do
      guard ((path p x).write == 4)
      refresh p phases 0 base
    else some base
  guard ((renderer p json).write == 5)
  let rendered ← refresh p phases render validated
  return ⟨base,validated,rendered⟩

theorem stage_order (t : Trace) :
    (stageTotals t).report ≤ (stageTotals t).validated ∧
    (stageTotals t).validated ≤ (stageTotals t).rendered := by
  simp [stageTotals,Clock.Trace.total,initial,MatchJSON.sum]

theorem field_widths (t : Trace) (valid : t.valid = true) :
    t.phases.parse < 2^128 ∧ t.phases.build < 2^128 ∧ t.phases.backend < 2^128 ∧
    t.phases.extract < 2^128 ∧ t.phases.validate < 2^128 ∧ t.rendering < 2^128 := by
  have fit := (Clock.valid_clock t valid).2
  unfold MatchJSON.Fits128 MatchJSON.sum at fit
  omega

theorem stages_exact (ok : decode lib cli = some p) (x : Request) (json : Bool) (t : Trace)
    (valid : t.valid = true) :
    refreshAll p x json t.terminal.witness.isSome t.phases t.rendering = some (stageTotals t) := by
  have fit : MatchJSON.sum t.phases t.rendering < 2^128 := (Clock.valid_clock t valid).2
  obtain ⟨a,b⟩ := stage_order t
  have val : MatchJSON.sum t.phases 0 < 2^128 := b.trans_lt fit
  have first : MatchJSON.sum (initial t.phases) 0 < 2^128 := a.trans_lt val
  have checkValidate : (path p x).write = 4 := by
    obtain rfl := (decode_iff.mp ok).2
    cases x <;> rfl
  have checkRender : (renderer p json).write = 5 := by
    obtain rfl := (decode_iff.mp ok).2
    cases json <;> rfl
  simp only [Nat.reducePow] at fit val first
  cases h : t.terminal.witness with
  | none =>
    have eq : initial t.phases = t.phases := by
      unfold initial Clock.Trace.phases
      rw [h]
      rfl
    simp [refreshAll,refresh_exact ok,checkRender,stageTotals,eq,fit,val,Clock.Trace.total]
  | some w =>
    simp [refreshAll,refresh_exact ok,checkRender,checkValidate,stageTotals,fit,val,first,
      Clock.Trace.total]

structure Result where
  phases : MatchJSON.Phases
  rendering : Nat
  totals : Stages
  clock : RustSearchExpand.ObservationSupply

def execute (p : Program) (x : Request) (json : Bool) (t : Trace) : Option Result := do
  let os ← resolve p x json t
  let fields := elapsed os t
  let render := Clock.millis os.render t.terminal.render.read
  let totals ← refreshAll p x json t.terminal.witness.isSome fields render
  return ⟨fields,render,totals,supply os t.polls⟩

theorem execute_exact (ok : decode lib cli = some p) (x : Request) (json : Bool) (t : Trace)
    (valid : t.valid = true) :
    execute p x json t = some ⟨t.phases,t.rendering,stageTotals t,t.clock⟩ := by
  have rendering : Clock.millis (expected t).render t.terminal.render.read = t.rendering := rfl
  simp [execute,resolve_exact ok,elapsed_exact,rendering,stages_exact ok x json t valid,supply_exact]

def configure (p : Program) (ctx : Canonical.Context) (x : Request) (trace : Trace) :
    Option Canonical.Context := do
  let r ← execute p x ctx.options.json trace
  return {ctx with clock := r.clock, options :=
    {ctx.options with phases := r.phases, rendering := r.rendering}}

theorem configure_exact (ok : decode lib cli = some p) (ctx : Canonical.Context) (x : Request)
    (trace : Trace) (valid : trace.valid = true) :
    configure p ctx x trace = some (Observed.configure ctx trace) := by
  rw [configure,execute_exact ok _ _ _ valid]
  rfl

/-- Decode a record prefix for a consumer which owns several consecutive
requests. Only the reached record must be monotonic and correctly tagged. -/
def takeRecord (p : Program) (x : Request) (json : Bool) (input : List Reading) :
    Option (Trace × List Reading) := do
  let (t,_) ← splitEvents (input.map Reading.event)
  let n := t.events.length
  let o ← resolve p x json t
  if t.valid && decide (input.take n = t.events.map (enrich o)) then
    some (t,input.drop n)
  else none

theorem take_iff (ok : decode lib cli = some p) (x : Request) (json : Bool)
    (input : List Reading) (t : Trace) (tail : List Reading) :
    takeRecord p x json input = some (t,tail) ↔ t.valid = true ∧ input = readings t ++ tail := by
  constructor
  · intro h
    obtain ⟨⟨u,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o,got,h⟩ := Option.bind_eq_some_iff.mp h
    cases (resolve_exact ok _ _ _).symm.trans got
    split at h
    · rename_i passed
      obtain ⟨valid,same⟩ := Bool.and_eq_true_iff.mp passed
      have body : input.take u.events.length = readings u := of_decide_eq_true same
      cases h
      exact ⟨valid,by rw [← body,List.take_append_drop]⟩
    · contradiction
  · rintro ⟨valid,rfl⟩
    have sz : t.events.length = (readings t).length := by simp [readings]
    rw [takeRecord,List.map_append,erase,split_events]
    simp only [Bind.bind,Option.bind_some,resolve_exact ok,sz,List.take_left,List.drop_left]
    simp [readings,valid]

theorem raw_prefix_free (a b : Trace) (left right : List Reading)
    (eq : readings a ++ left = readings b ++ right) :
    a = b ∧ left = right := by
  have h := congrArg (List.map Reading.event) eq
  simp only [List.map_append,erase] at h
  have same := congrArg splitEvents h
  rw [split_events,split_events] at same
  obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj same)
  exact ⟨rfl,List.append_inj_right eq rfl⟩

theorem suffix_irrelevant (ok : decode lib cli = some p) (x : Request) (json : Bool)
    (input tail : List Reading) (t : Trace)
    (read : takeRecord p x json input = some (t,tail)) (extra : List Reading) :
    takeRecord p x json (input ++ extra) = some (t,tail ++ extra) := by
  obtain ⟨valid,rfl⟩ := (take_iff ok _ _ _ _ _).mp read
  exact (take_iff ok _ _ _ _ _).mpr ⟨valid,List.append_assoc ..⟩

theorem complete_record (ok : decode lib cli = some p) (x : Request) (json : Bool)
    (input : List Reading) (t : Trace) :
    takeRecord p x json input = some (t,[]) ↔ checkReadings p x json input = some t := by
  rw [take_iff ok,check_iff ok,List.append_nil]

theorem unread_trailing_rejected (ok : decode lib cli = some p) (x : Request) (json : Bool)
    (input tail : List Reading) (t : Trace)
    (read : takeRecord p x json input = some (t,tail)) (trailing : tail ≠ []) :
    decodeEvents p x json input = none := by
  obtain ⟨_,eq⟩ := (take_iff ok _ _ _ _ _).mp read
  cases h : decodeEvents p x json input with
  | none => rfl
  | some events =>
    obtain ⟨u,_,same,_⟩ := (decodeEvents_iff ok _ _ _ _).mp h
    have e : readings t ++ tail = readings u ++ [] := by rw [List.append_nil,← same,eq]
    exact (trailing (raw_prefix_free _ _ _ _ e).2).elim

/-- A reached poll lies inside the backend interval, independently of
whether the next guard expires. -/
theorem poll_range (t : Trace) (valid : t.valid = true)
    {i : Nat} {poll : Poll} (atPoll : t.polls[i]? = some poll) :
    t.frontend.searchOrigin ≤ poll.ticks ∧ poll.ticks ≤ t.terminal.backendRead ∧
      t.clock i ≤ t.phases.backend := by
  have sorted := (Clock.valid_clock t valid).1
  simp only [Clock.Trace.events,List.map_append,List.pairwise_append] at sorted
  have present : poll.ticks ∈ (t.polls.map Poll.event).map Event.ticks :=
    List.mem_map_of_mem (List.mem_map_of_mem (List.mem_of_getElem? atPoll))
  have above := sorted.1.2.2 t.frontend.searchOrigin (by simp [Clock.Prefix.events]) _ present
  have below := sorted.2.2 poll.ticks (List.mem_append_right _ present)
    t.terminal.backendRead (by simp [Clock.Terminal.events])
  refine ⟨above,below,?_⟩
  rw [Clock.poll_observation _ _ _ atPoll]
  exact Nat.div_le_div_right (Nat.sub_le_sub_right below _)

theorem polls_ordered (t : Trace) (valid : t.valid = true)
    {i j : Nat} (earlier : i ≤ j) (seen : j < t.polls.length) : t.clock i ≤ t.clock j := by
  have sorted := (Clock.valid_clock t valid).1
  simp only [Clock.Trace.events,List.map_append,List.pairwise_append] at sorted
  rcases earlier.eq_or_lt with rfl | lt
  · rfl
  have hi := lt.trans seen
  have order := List.pairwise_iff_getElem.mp sorted.1.2.1 i j
    (by simpa using hi) (by simpa using seen) lt
  simp only [List.getElem_map,Poll.event] at order
  rw [Clock.poll_observation _ _ _ (List.getElem?_eq_getElem hi),
    Clock.poll_observation _ _ _ (List.getElem?_eq_getElem seen)]
  exact Nat.div_le_div_right (Nat.sub_le_sub_right order _)

theorem no_return_to_timely (ok : decode lib cli = some p) (x : Request)
    (t : Trace) (valid : t.valid = true) {i j deadline : Nat} (earlier : i ≤ j)
    (seen : j < t.polls.length) (late : expire p x t i deadline = some true) :
    expire p x t j deadline = some true := by
  rw [expire_exact ok x t _ _ (List.getElem?_eq_getElem (earlier.trans_lt seen)),
    Option.some.injEq,decide_eq_true_eq] at late
  rw [expire_exact ok x t _ _ (List.getElem?_eq_getElem seen),
    decide_eq_true (late.trans (polls_ordered t valid earlier seen))]

/-- Rounded, non-overlapping intervals cannot charge more than the
whole interval. Gaps and per-field rounding need not vanish. -/
theorem total_le_wall (t : Trace) (ordered : (t.events.map Event.ticks).Pairwise (· ≤ ·)) :
    t.total ≤ Clock.millis t.frontend.parsing.origin t.terminal.render.read := by
  simp only [Clock.Trace.events,List.map_append,List.pairwise_append] at ordered
  have middle := ordered.2.2 t.frontend.searchOrigin
    (List.mem_append_left _ (by simp [Clock.Prefix.events]))
    t.terminal.backendRead (by simp [Clock.Terminal.events])
  have front := ordered.1.1
  have last := ordered.2.1
  simp [Clock.Prefix.events,List.pairwise_cons] at front
  cases h : t.terminal.witness <;>
    simp [Clock.Terminal.events,h,Clock.witnessEvents,List.pairwise_cons] at last <;>
    simp [Clock.Trace.total,MatchJSON.sum,Clock.Trace.phases,Clock.Trace.rendering,
      Clock.Span.millis,Clock.millis,h] <;> omega

theorem valid_of_duration (t : Trace) (ordered : (t.events.map Event.ticks).Pairwise (· ≤ ·))
    (width : t.terminal.render.read - t.frontend.parsing.origin < 2^128 * 1000000) :
    t.valid = true := by
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ordered,decide_eq_true ?_⟩
  exact (total_le_wall t ordered).trans_lt
    (Nat.lt_of_not_ge (fun h => (Nat.not_le.mpr width) ((Clock.deadline_iff_ticks ..).mp h)))

/-- Consume exactly one stream. The returned context uses the observation
supply, fields and rendering duration from that same stream. -/
def replay (p : Program) (ctx : Canonical.Context) (x : Request) (raw : List Reading) :
    Option (Trace × Canonical.Context) := do
  let t ← checkReadings p x ctx.options.json raw
  let env ← configure p ctx x t
  return (t,env)

theorem replay_iff (ok : decode lib cli = some p) (ctx : Canonical.Context) (x : Request)
    (raw : List Reading) (t : Trace) (env : Canonical.Context) :
    replay p ctx x raw = some (t,env) ↔
      t.valid = true ∧ raw = readings t ∧ env = Observed.configure ctx t := by
  constructor
  · intro h
    obtain ⟨u,read,later⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨valid,same⟩ := (check_iff ok _ _ _ _).mp read
    rw [configure_exact ok _ _ _ valid] at later
    cases later
    exact ⟨valid,same,rfl⟩
  · rintro ⟨valid,rfl,rfl⟩
    have read := (check_iff ok x ctx.options.json (readings t) t).mpr ⟨valid,rfl⟩
    rw [replay,read]
    simp [configure_exact ok _ _ _ valid]

theorem replay_publication (ok : decode lib cli = some p) (ctx : Canonical.Context) (x : Request)
    (raw : List Reading) (t : Trace) (env : Canonical.Context)
    (run : replay p ctx x raw = some (t,env))
    (settings : MatchJSON.Settings) (prepared : RegexAbsenceCertificate.Prepared)
    (report : RustNfaBackend.BackendReport) :
    MatchJSON.Fits128 env.options.phases env.options.rendering ∧
    refresh p env.options.phases env.options.rendering (stageTotals t).validated = some t.total ∧
    MatchJSON.finalize env.options.phases 0 env.options.rendering
      (Rendering.prettyJSON x settings prepared report env.options.phases 0) =
      some (Rendering.prettyJSON x settings prepared report t.phases t.rendering) := by
  obtain ⟨valid,_,rfl⟩ := (replay_iff ok _ _ _ _ _).mp run
  have fit := (Clock.valid_clock t valid).2
  exact ⟨fit,(refresh_exact ok _ _ _).trans (ite_eq_left fit),Clock.rendering_refresh ..⟩

theorem event_prefix_free (a b : Trace) (left right : List Event)
    (eq : a.events ++ left = b.events ++ right) :
    a = b ∧ left = right := by
  have same := congrArg splitEvents eq
  rw [split_events,split_events] at same
  exact Prod.mk.inj (Option.some.inj same)

variable {image : Image} {b : RegexAbsenceCertificate.Prepared} {cap deadline : Nat}
  {seen : Observed.Run b}

/-- A successful row replay consumes all of the checked record, with the
terminal branch determined by the worker. There is no second trace to
choose independently when installing the configured clock. -/
theorem observed_trace (ok : decode lib cli = some p) (x : Request) (json : Bool)
    (raw : List Reading) (events : List Event)
    (decoded : decodeEvents p x json raw = some events)
    (observed : Observed.inspect image b cap deadline events = some seen) :
    raw = readings seen.timed.trace ∧ events = seen.timed.trace.events ∧
    seen.timed.remaining = [] ∧ seen.timed.trace.valid = true ∧
    Clock.Stop.hasWitness seen.timed.worker.reason = seen.timed.trace.terminal.witness.isSome := by
  obtain ⟨u,valid,rfl,rfl⟩ := (decodeEvents_iff ok _ _ _ _).mp decoded
  unfold Observed.inspect at observed
  obtain ⟨timed,ran,next⟩ := Option.bind_eq_some_iff.mp observed
  obtain ⟨rows,_,next⟩ := Option.bind_eq_some_iff.mp next
  split at next
  · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq
    obtain ⟨consumed,_,_,branch,_⟩ := Clock.run_exact ran
    have same : u.events ++ [] = timed.trace.events ++ timed.remaining := by
      rw [List.append_nil,consumed]
    obtain ⟨h,empty⟩ := event_prefix_free u timed.trace [] timed.remaining same
    subst u
    exact ⟨rfl,rfl,empty.symm,valid,branch⟩
  · contradiction

/-- Agreement combines the checked register and arithmetic projection
with the search runner, the FIFO row checker, and publication. -/
theorem observed_publication {ctx : Canonical.Context} (ok : decode ctx.pin.mir cli = some p)
    (admitted : Checked.decode ctx.pin.mir = some image) (x : Request)
    (raw : List Reading) (events : List Event)
    (decoded : decodeEvents p x ctx.options.json raw = some events)
    (observed : Observed.inspect image b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat events = some seen) :
    ∃ env, replay p ctx x raw = some (seen.timed.trace,env) ∧
      seen.timed.remaining = [] ∧
      seen.rows.filterMap Observed.pollOf = Observed.pollsOf seen.timed.trace ∧
      RelationEvidence.check (RelationEvidence.inputFor b ctx.cfg.cap.toNat
        ctx.cfg.deadline.toNat env.clock) seen.rows = some seen.timed.worker ∧
      MatchJSON.Fits128 env.options.phases env.options.rendering ∧
      Observed.publish ctx x b seen = some (Command.recorded env x b) := by
  obtain ⟨eq,_,empty,valid,_⟩ := observed_trace ok _ _ _ _ decoded observed
  obtain ⟨_,_,_,polls,_,checked⟩ := Observed.inspect_exact admitted observed
  exact ⟨Observed.configure ctx seen.timed.trace,(replay_iff ok _ _ _ _ _).mpr ⟨valid,eq,rfl⟩,
    empty,polls,checked,(Clock.valid_clock _ valid).2,Observed.publish_exact admitted observed⟩

/-- The start instruction needed by an elapsed borrow. -/
def startFor : Site → Site
  | .parseEnd => .parseStart
  | .buildEnd => .buildStart
  | .poll _ | .stoppedEnd | .foundEnd => .searchStart
  | .extractEnd => .extractStart
  | .validateEnd => .validateStart
  | .renderEnd => .renderStart
  | s => s

def Backed (prior : List Reading) : List Reading → Prop
  | [] => True
  | r :: rest =>
    (∀ n, r.origin = some n → ⟨startFor r.site,n,none⟩ ∈ prior) ∧ Backed (r :: prior) rest

theorem backend_backed (t : Trace) (polls : List Poll) (prior : List Reading)
    (present : ⟨.searchStart,t.frontend.searchOrigin,none⟩ ∈ prior) :
    Backed prior ((polls.map Poll.event ++ t.terminal.events).map (enrich (expected t))) := by
  induction polls generalizing prior with
  | nil =>
    cases h : t.terminal.witness <;>
      simp [Backed,Clock.Terminal.events,Clock.witnessEvents,h,
        enrich,expected,siteOrigin,startFor,present]
  | cons poll ps ih =>
    simp only [List.map_cons,List.cons_append,Backed]
    refine ⟨?_,ih _ (List.mem_cons_of_mem _ present)⟩
    cases poll with
    | mk site n => cases site <;> simp [startFor,Clock.Poll.event,siteOrigin,enrich,expected,present]

theorem backed (t : Trace) : Backed [] (readings t) := by
  rw [readings,Clock.Trace.events,List.append_assoc,List.map_append]
  simp only [Clock.Prefix.events,List.map_cons,List.map_nil,List.cons_append,List.nil_append,Backed]
  refine ⟨?_,?_,?_,?_,?_,backend_backed t t.polls _ ?_⟩ <;> simp [enrich,siteOrigin,expected,startFor]

theorem earlier_origin (ok : decode lib cli = some p) (x : Request) (json : Bool)
    (raw : List Reading) (t : Trace) (read : checkReadings p x json raw = some t)
    (before after : List Reading) (r : Reading) (atRead : raw = before ++ r :: after)
    (n : Nat) (ref : r.origin = some n) :
    ⟨startFor r.site,n,none⟩ ∈ before := by
  have h := backed t
  rw [← ((check_iff ok _ _ _ _).mp read).2,atRead] at h
  suffices aux : ∀ prev prior, Backed prior (prev ++ r :: after) →
      (⟨startFor r.site,n,none⟩ : Reading) ∈ prev ++ prior by simpa using aux before [] h
  intro prev
  induction prev with
  | nil => exact fun _ checked => checked.1 n ref
  | cons a rest ih =>
    intro prior checked
    have mem := ih (a :: prior) checked.2
    simp only [List.mem_append,List.mem_cons] at mem ⊢
    exact mem.elim (fun present => .inl (.inr present))
      (fun choice => choice.elim (fun e => .inl (.inl e)) Or.inr)

end RegexRel.SourceRelation.Checked.ClockSites
