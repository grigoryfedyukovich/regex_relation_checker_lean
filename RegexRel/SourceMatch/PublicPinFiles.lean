module

public import RegexRel.SourceMatch.PublicPinSpec

/-! Exact Rust declaration and configuration spans and build input identities. -/

@[expose] public section
namespace RegexRel.SourceMatch.PublicPin

set_option maxRecDepth 4096

def abstractionFile : File :=
  ⟨"rust/src/abstraction.rs", fun f => f.abstraction, 67352,
   #[0xac323cc1, 0x8f6eb1b7, 0x69b2f807, 0x5336be78, 0xd68df73e, 0x5bfdbbb8, 0xde3e38c0, 0x8980cf7c],
   [⟨684, 1, r###"pub struct AbstractionBackend<B: RelationBackend> {
"###⟩,
   ⟨690, 1, r###"impl AbstractionBackend<crate::analysis::AutomataBackend> {
"###⟩,
   ⟨692, 1, r###"    pub fn new() -> Self {
"###⟩,
   ⟨697, 2, r###"impl Default for AbstractionBackend<crate::analysis::AutomataBackend> {
    fn default() -> Self {
"###⟩,
   ⟨703, 1, r###"impl<B: RelationBackend> AbstractionBackend<B> {
"###⟩,
   ⟨706, 1, r###"    pub fn with_inner(inner: B) -> Self {
"###⟩,
   ⟨714, 1, r###"    pub fn with_inner_and_budget(inner: B, max_abstractions: usize) -> Self {
"###⟩]⟩

def analysisFile : File :=
  ⟨"rust/src/analysis.rs", fun f => f.nfa.analysis, 108974,
   #[0x2734c7f1, 0x269c33c2, 0xd42162a7, 0xacf42b43, 0xc7c004fa, 0x4d3e00e1, 0x4e227143, 0xf0b543ce],
   [⟨15, 3, r###"#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Query {
"###⟩,
   ⟨23, 1, r###"    Match,
"###⟩,
   ⟨31, 3, r###"#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Orientation {
"###⟩,
   ⟨36, 1, r###"    Forward,
"###⟩,
   ⟨38, 1, r###"    Reversed,
"###⟩,
   ⟨40, 1, r###"    Auto,
"###⟩,
   ⟨43, 2, r###"impl Orientation {
    pub fn as_str(self) -> &'static str {
"###⟩,
   ⟨53, 2, r###"#[derive(Debug, Error)]
pub enum AnalyzeError {
"###⟩,
   ⟨61, 2, r###"#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct ProductKey {
"###⟩,
   ⟨67, 2, r###"#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct SubsetKey(Vec<usize>);
"###⟩,
   ⟨70, 2, r###"#[derive(Clone, Debug)]
struct SearchNode<K> {
"###⟩,
   ⟨76, 2, r###"#[derive(Clone, Debug)]
pub struct BackendResult {
"###⟩,
   ⟨87, 6, r###"#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BackendStatus {
    Found,
    Exhausted,
    StateLimit,
    Timeout,
"###⟩,
   ⟨108, 1, r###"    Unsupported,
"###⟩,
   ⟨111, 2, r###"pub trait RelationBackend {
    fn name(&self) -> &'static str;
"###⟩,
   ⟨114, 1, r###"    fn version(&self) -> &'static str;
"###⟩,
   ⟨118, 1, r###"    fn orientation(&self) -> &'static str {
"###⟩,
   ⟨123, 1, r###"    fn orientation_selection(&self) -> Option<OrientationSelection> {
"###⟩,
   ⟨128, 1, r###"    fn witness_order(&self) -> &'static str {
"###⟩,
   ⟨136, 1, r###"    fn reversed_witness_order(&self) -> &'static str {
"###⟩,
   ⟨154, 7, r###"    fn analyze_binary(
        &self,
        query: Query,
        left: &Nfa,
        right: &Nfa,
        config: &Config,
    ) -> BackendResult;
"###⟩,
   ⟨166, 7, r###"    fn analyze_binary_reversed_nfa(
        &self,
        _query: Query,
        _left: &Nfa,
        _right: &Nfa,
        _config: &Config,
    ) -> Option<BackendResult> {
"###⟩,
   ⟨183, 1, r###"    fn analyze_empty(&self, nfa: &Nfa, config: &Config) -> BackendResult;
"###⟩,
   ⟨193, 9, r###"    fn analyze_binary_expr(
        &self,
        query: Query,
        _left_expr: &crate::ast::Expr,
        _right_expr: &crate::ast::Expr,
        left: &Nfa,
        right: &Nfa,
        config: &Config,
    ) -> BackendResult {
"###⟩,
   ⟨206, 6, r###"    fn analyze_empty_expr(
        &self,
        _expr: &crate::ast::Expr,
        nfa: &Nfa,
        config: &Config,
    ) -> BackendResult {
"###⟩,
   ⟨220, 7, r###"    fn match_input(
        &self,
        _expr: &crate::ast::Expr,
        nfa: &Nfa,
        input: &str,
        config: &Config,
    ) -> BackendResult {
"###⟩,
   ⟨233, 1, r###"fn nfa_match_input(nfa: &Nfa, input: &str, config: &Config) -> BackendResult {
"###⟩,
   ⟨305, 2, r###"#[derive(Clone, Copy, Debug, Default)]
pub struct AutomataBackend;
"###⟩,
   ⟨308, 2, r###"impl RelationBackend for AutomataBackend {
    fn name(&self) -> &'static str {
"###⟩,
   ⟨313, 1, r###"    fn version(&self) -> &'static str {
"###⟩,
   ⟨317, 7, r###"    fn analyze_binary(
        &self,
        query: Query,
        left: &Nfa,
        right: &Nfa,
        config: &Config,
    ) -> BackendResult {
"###⟩,
   ⟨327, 7, r###"    fn analyze_binary_reversed_nfa(
        &self,
        query: Query,
        left: &Nfa,
        right: &Nfa,
        config: &Config,
    ) -> Option<BackendResult> {
"###⟩,
   ⟨337, 1, r###"    fn reversed_witness_order(&self) -> &'static str {
"###⟩,
   ⟨391, 2, r###"#[derive(Clone)]
pub struct OrientedBackend<'a> {
"###⟩,
   ⟨398, 2, r###"impl<'a> OrientedBackend<'a> {
    pub fn new(inner: &'a dyn RelationBackend, orientation: Orientation) -> Self {
"###⟩,
   ⟨407, 1, r###"    pub fn inner(&self) -> &'a dyn RelationBackend {
"###⟩,
   ⟨411, 1, r###"    pub fn selected_orientation(&self) -> Orientation {
"###⟩,
   ⟨415, 1, r###"    fn clear_selection(&self) {
"###⟩,
   ⟨419, 7, r###"    fn record_selection(
        &self,
        selected: &str,
        reason: &str,
        forward: OrientationProbeStatistics,
        reversed: Option<OrientationProbeStatistics>,
    ) {
"###⟩,
   ⟨661, 2, r###"impl RelationBackend for OrientedBackend<'_> {
    fn name(&self) -> &'static str {
"###⟩,
   ⟨666, 1, r###"    fn version(&self) -> &'static str {
"###⟩,
   ⟨670, 1, r###"    fn orientation(&self) -> &'static str {
"###⟩,
   ⟨678, 1, r###"    fn orientation_selection(&self) -> Option<OrientationSelection> {
"###⟩,
   ⟨682, 1, r###"    fn witness_order(&self) -> &'static str {
"###⟩,
   ⟨695, 7, r###"    fn analyze_binary(
        &self,
        query: Query,
        left: &Nfa,
        right: &Nfa,
        config: &Config,
    ) -> BackendResult {
"###⟩,
   ⟨709, 1, r###"    fn analyze_empty(&self, nfa: &Nfa, config: &Config) -> BackendResult {
"###⟩,
   ⟨722, 9, r###"    fn analyze_binary_expr(
        &self,
        query: Query,
        left_expr: &crate::ast::Expr,
        right_expr: &crate::ast::Expr,
        left: &Nfa,
        right: &Nfa,
        config: &Config,
    ) -> BackendResult {
"###⟩,
   ⟨744, 6, r###"    fn analyze_empty_expr(
        &self,
        expr: &crate::ast::Expr,
        nfa: &Nfa,
        config: &Config,
    ) -> BackendResult {
"###⟩,
   ⟨769, 7, r###"    fn match_input(
        &self,
        expr: &crate::ast::Expr,
        nfa: &Nfa,
        input: &str,
        config: &Config,
    ) -> BackendResult {
"###⟩,
   ⟨798, 10, r###"impl OrientedBackend<'_> {
    fn analyze_binary_reversed_expr(
        &self,
        query: Query,
        left_expr: &crate::ast::Expr,
        right_expr: &crate::ast::Expr,
        left: &Nfa,
        right: &Nfa,
        config: &Config,
    ) -> BackendResult {
"###⟩,
   ⟨1771, 1, r###"fn validate_match_witness(report: &mut Report, nfa: &Nfa, input: &str) -> Result<(), AnalyzeError> {
"###⟩,
   ⟨1792, 1, r###"pub fn analyze_match(pattern: &str, input: &str, config: &Config) -> Result<Report, AnalyzeError> {
"###⟩,
   ⟨1796, 6, r###"pub fn analyze_match_with_backend(
    pattern: &str,
    input: &str,
    config: &Config,
    backend: &dyn RelationBackend,
) -> Result<Report, AnalyzeError> {
"###⟩,
   ⟨1837, 9, r###"fn report_from_match_outcome(
    nfa: &Nfa,
    input: &str,
    outcome: BackendResult,
    config: &Config,
    parse_elapsed: Duration,
    build_elapsed: Duration,
    backend: &dyn RelationBackend,
) -> Report {
"###⟩,
   ⟨2050, 14, r###"fn base_report(
    query: Query,
    verdict: Verdict,
    witness: Option<Witness>,
    id: &str,
    message: &str,
    left_states: usize,
    right_states: Option<usize>,
    outcome: BackendResult,
    config: &Config,
    parse_elapsed: Duration,
    build_elapsed: Duration,
    backend: &dyn RelationBackend,
) -> Report {
"###⟩,
   ⟨2105, 8, r###"fn unsupported_report(
    query: Query,
    input: &str,
    error: FrontendError,
    config: &Config,
    parse_elapsed: Duration,
    backend: &dyn RelationBackend,
) -> Report {
"###⟩,
   ⟨2153, 1, r###"fn assumptions(config: &Config) -> Vec<String> {
"###⟩,
   ⟨2164, 1, r###"fn semantics(config: &Config, backend: &dyn RelationBackend) -> Semantics {
"###⟩]⟩

def astFile : File :=
  ⟨"rust/src/ast.rs", fun f => f.ast, 2698,
   #[0xead5f108, 0x032ee276, 0x61a1126e, 0x82c4c286, 0x6e9bc911, 0x26c0cebb, 0xdd899416, 0xf897bfa9],
   [⟨4, 2, r###"#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
pub struct Span {
"###⟩,
   ⟨10, 2, r###"impl Span {
    pub fn new(start: usize, end: usize) -> Self {
"###⟩,
   ⟨15, 1, r###"    pub fn join(self, other: Self) -> Self {
"###⟩,
   ⟨23, 1, r###"#[derive(Clone, Debug, PartialEq)]
"###⟩,
   ⟨29, 1, r###"pub struct Expr {
"###⟩,
   ⟨34, 1, r###"impl Expr {
"###⟩,
   ⟨40, 1, r###"    pub fn reversed(&self) -> Self {
"###⟩,
   ⟨66, 1, r###"    pub(crate) fn new(kind: ExprKind, span: Span) -> Self {
"###⟩,
   ⟨71, 1, r###"#[derive(Clone, Debug, PartialEq)]
"###⟩,
   ⟨73, 1, r###"pub enum ExprKind {
"###⟩]⟩

def charsetFile : File :=
  ⟨"rust/src/charset.rs", fun f => f.nfa.charset, 22250,
   #[0xe2b8ffb0, 0x59b59844, 0x5292fbe6, 0x004e49c6, 0xa8768fa5, 0x77b6262d, 0xd02dfa97, 0x80ac820a],
   [⟨4, 2, r###"#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Serialize)]
pub struct Interval {
"###⟩,
   ⟨10, 2, r###"impl Interval {
    pub fn new(start: u32, end: u32) -> Self {
"###⟩,
   ⟨16, 1, r###"    pub fn contains(self, value: u32) -> bool {
"###⟩,
   ⟨21, 2, r###"#[derive(Clone, Debug, Eq, PartialEq, Hash, Serialize)]
pub struct CharSet {
"###⟩,
   ⟨26, 2, r###"impl CharSet {
    pub fn empty() -> Self {
"###⟩,
   ⟨33, 1, r###"    pub fn singleton(ch: char) -> Self {
"###⟩,
   ⟨40, 1, r###"    pub fn from_interval(start: char, end: char) -> Self {
"###⟩,
   ⟨53, 1, r###"    pub(crate) fn from_u32_intervals(mut intervals: Vec<Interval>) -> Self {
"###⟩,
   ⟨68, 1, r###"    pub fn ascii_digits() -> Self {
"###⟩,
   ⟨72, 1, r###"    pub fn ascii_word() -> Self {
"###⟩,
   ⟨81, 1, r###"    pub fn ascii_space() -> Self {
"###⟩,
   ⟨88, 1, r###"    pub fn any(alphabet: Alphabet, dot_matches_newline: bool) -> Self {
"###⟩,
   ⟨96, 1, r###"    pub fn intervals(&self) -> &[Interval] {
"###⟩,
   ⟨100, 1, r###"    pub fn contains(&self, ch: char) -> bool {
"###⟩,
   ⟨108, 1, r###"    pub fn union(&self, other: &Self) -> Self {
"###⟩,
   ⟨131, 1, r###"    pub fn intersect(&self, other: &Self) -> Self {
"###⟩,
   ⟨152, 1, r###"    pub fn subtract(&self, other: &Self) -> Self {
"###⟩,
   ⟨175, 1, r###"    pub fn complement(&self, alphabet: Alphabet) -> Self {
"###⟩,
   ⟨180, 1, r###"    pub fn clipped(&self, alphabet: Alphabet) -> Self {
"###⟩,
   ⟨186, 1, r###"    fn push_merged(intervals: &mut Vec<Interval>, interval: Interval) {
"###⟩,
   ⟨196, 1, r###"    pub fn is_empty(&self) -> bool {
"###⟩,
   ⟨200, 1, r###"    pub fn as_singleton(&self) -> Option<char> {
"###⟩,
   ⟨212, 1, r###"    pub fn to_dot_label(&self, alphabet: Alphabet, dot_matches_newline: bool) -> String {
"###⟩,
   ⟨296, 1, r###"fn alphabet_boundaries<T: std::borrow::Borrow<CharSet>>(sets: &[T]) -> Vec<u32> {
"###⟩,
   ⟨312, 1, r###"pub(crate) fn representative_chars<T: std::borrow::Borrow<CharSet>>(sets: &[T]) -> Vec<char> {
"###⟩,
   ⟨328, 3, r###"pub(crate) fn alphabet_partition<T: std::borrow::Borrow<CharSet>>(
    sets: &[T],
) -> Vec<(u32, u32, char)> {
"###⟩,
   ⟨345, 1, r###"fn format_dot_char(ch: char) -> String {
"###⟩,
   ⟨357, 1, r###"fn format_class_char(ch: char) -> String {
"###⟩,
   ⟨373, 1, r###"fn format_class_body(set: &CharSet) -> String {
"###⟩]⟩

def configFile : File :=
  ⟨"rust/src/config.rs", fun f => f.nfa.config, 7783,
   #[0x649a2479, 0x1929509a, 0x37d33d66, 0xab48ff8e, 0x1fd0ff18, 0x7598b6f4, 0x2b41c797, 0xafc56c1b],
   [⟨7, 7, r###"#[derive(Clone, Copy, Debug, Default, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Alphabet {
    #[default]
    Ascii,
    Unicode,
}
"###⟩,
   ⟨15, 3, r###"impl Alphabet {
    pub fn scalar_intervals(self) -> &'static [Interval] {
        const ASCII: &[Interval] = &[Interval {
"###⟩,
   ⟨21, 1, r###"        const UNICODE: &[Interval] = &[
"###⟩,
   ⟨38, 45, r###"#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(default, deny_unknown_fields)]
pub struct Config {
    pub alphabet: Alphabet,
    pub max_product_states: usize,
    pub timeout_ms: u64,
    pub max_repeat: usize,
    pub dot_matches_newline: bool,
    pub ci_exit_code: i32,
}

impl Default for Config {
    fn default() -> Self {
        Self {
            alphabet: Alphabet::Ascii,
            max_product_states: 100_000,
            timeout_ms: 5_000,
            max_repeat: 1_000,
            dot_matches_newline: false,
            ci_exit_code: 10,
        }
    }
}

#[derive(Debug, Error)]
pub enum ConfigError {
    #[error("failed to read configuration {path}: {source}")]
    Read {
        path: String,
        source: std::io::Error,
    },
    #[error("invalid configuration {path}: {source}")]
    Parse {
        path: String,
        source: toml::de::Error,
    },
    #[error("ci_exit_code must be between 1 and 255")]
    InvalidExitCode,
    #[error("max_product_states must be greater than zero")]
    InvalidStateLimit,
    #[error("max_repeat must be greater than zero")]
    InvalidRepeatLimit,
    #[error("timeout_ms must be greater than zero")]
    InvalidTimeout,
}
"###⟩,
   ⟨84, 1, r###"impl Config {
"###⟩,
   ⟨86, 1, r###"    pub fn load(path: &Path) -> Result<Self, ConfigError> {
"###⟩,
   ⟨93, 1, r###"    pub fn load_raw(path: &Path) -> Result<Self, ConfigError> {
"###⟩,
   ⟨104, 16, r###"    pub fn validate(config: Self) -> Result<Self, ConfigError> {
        if !(1..=255).contains(&config.ci_exit_code) {
            return Err(ConfigError::InvalidExitCode);
        }
        if config.max_product_states == 0 {
            return Err(ConfigError::InvalidStateLimit);
        }
        if config.max_repeat == 0 {
            return Err(ConfigError::InvalidRepeatLimit);
        }
        if config.timeout_ms == 0 {
            return Err(ConfigError::InvalidTimeout);
        }
        Ok(config)
    }
}
"###⟩]⟩

def libFile : File :=
  ⟨"rust/src/lib.rs", fun f => f.lib, 1314,
   #[0x1cbb5636, 0x35830ec2, 0x449f2815, 0x16119bbb, 0xd2a412bd, 0x5d0726cb, 0xdf183b10, 0x4238b68e],
   [⟨8, 2, r###"pub mod abstraction;
pub mod analysis;
"###⟩,
   ⟨12, 3, r###"pub mod ast;
pub mod charset;
pub mod config;
"###⟩,
   ⟨19, 2, r###"pub mod nfa;
pub mod parser;
"###⟩,
   ⟨22, 1, r###"pub mod report;
"###⟩,
   ⟨25, 6, r###"pub use abstraction::AbstractionBackend;
pub use analysis::{
    analyze_binary, analyze_binary_with_backend, analyze_empty, analyze_empty_with_backend,
    analyze_match, analyze_match_with_backend, AnalyzeError, AutomataBackend, BackendResult,
    BackendStatus, Orientation, OrientedBackend, Query, RelationBackend, ReversalBackend,
};
"###⟩,
   ⟨33, 1, r###"pub use config::{Alphabet, Config};
"###⟩,
   ⟨38, 1, r###"pub use parser::{parse, FrontendError, FrontendErrorKind};
"###⟩,
   ⟨40, 1, r###"pub use report::{
"###⟩]⟩

def mainFile : File :=
  ⟨"rust/src/main.rs", fun f => f.main, 33008,
   #[0xc42ebf67, 0x30192287, 0x2823fdde, 0xefb3a81a, 0x86079358, 0xaf04551c, 0xe6880215, 0xde0153d5],
   [⟨17, 3, r###"const INPUT_ERROR_EXIT: u8 = 2;
const INTERNAL_ERROR_EXIT: u8 = 3;
const TIMING_PLACEHOLDER: &str = "__REGEXREL_TIMING_LINE__";
"###⟩,
   ⟨21, 1, r###"#[derive(Debug, Parser)]
"###⟩,
   ⟨44, 1, r###"struct Cli {
"###⟩,
   ⟨132, 2, r###"#[derive(Clone, Copy, Debug, Default, ValueEnum)]
enum OrientationArg {
"###⟩,
   ⟨136, 1, r###"    Forward,
"###⟩,
   ⟨138, 1, r###"    Reversed,
"###⟩,
   ⟨141, 1, r###"    Auto,
"###⟩,
   ⟨144, 2, r###"impl From<OrientationArg> for Orientation {
    fn from(value: OrientationArg) -> Self {
"###⟩,
   ⟨154, 2, r###"#[derive(Clone, Copy, Debug, Default, ValueEnum)]
enum BackendArg {
"###⟩,
   ⟨159, 1, r###"    Automata,
"###⟩,
   ⟨162, 1, r###"    Reversal,
"###⟩,
   ⟨166, 1, r###"    Minimized,
"###⟩,
   ⟨170, 1, r###"    Derivatives,
"###⟩,
   ⟨175, 1, r###"    Antimirov,
"###⟩,
   ⟨181, 1, r###"    Abstraction,
"###⟩,
   ⟨186, 1, r###"    Antichain,
"###⟩,
   ⟨193, 1, r###"    Hkc,
"###⟩,
   ⟨198, 1, r###"    Portfolio,
"###⟩,
   ⟨202, 2, r###"#[derive(Clone, Copy, Debug, Default, ValueEnum)]
enum AbstractionInnerArg {
"###⟩,
   ⟨206, 1, r###"    Automata,
"###⟩,
   ⟨208, 1, r###"    Minimized,
"###⟩,
   ⟨210, 1, r###"    Derivatives,
"###⟩,
   ⟨212, 1, r###"    Antimirov,
"###⟩,
   ⟨214, 1, r###"    Antichain,
"###⟩,
   ⟨216, 1, r###"    Hkc,
"###⟩,
   ⟨219, 4, r###"#[derive(Clone, Copy, Debug, ValueEnum)]
enum AlphabetArg {
    Ascii,
    Unicode,
"###⟩,
   ⟨225, 2, r###"#[derive(Clone, Copy, Debug, Eq, PartialEq, ValueEnum)]
enum DrawKindArg {
"###⟩,
   ⟨229, 1, r###"    Minimized,
"###⟩,
   ⟨232, 2, r###"impl From<DrawKindArg> for DrawKind {
    fn from(value: DrawKindArg) -> Self {
"###⟩,
   ⟨242, 2, r###"impl From<AlphabetArg> for Alphabet {
    fn from(value: AlphabetArg) -> Self {
"###⟩,
   ⟨251, 2, r###"#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, ValueEnum)]
enum FailOn {
"###⟩,
   ⟨260, 2, r###"#[derive(Debug, Subcommand)]
enum Command {
"###⟩,
   ⟨265, 1, r###"    Match { regex: String, input: String },
"###⟩,
   ⟨289, 1, r###"const RESERVED_SUBCOMMAND_NAMES: [&str; 7] = [
"###⟩,
   ⟨442, 1, r###"fn main() -> ExitCode {
"###⟩,
   ⟨462, 1, r###"fn run(cli: Cli) -> Result<u8, (u8, String)> {
"###⟩,
   ⟨636, 1, r###"fn load_config(explicit: Option<&Path>) -> Result<Config, regexrel::config::ConfigError> {
"###⟩,
   ⟨648, 1, r###"fn apply_overrides(cli: &Cli, config: &mut Config) {
"###⟩,
   ⟨700, 1, r###"fn render_analysis_error(error: AnalyzeError) -> (u8, String) {
"###⟩]⟩

def nfaFile : File :=
  ⟨"rust/src/nfa.rs", fun f => f.nfa.nfa, 17071,
   #[0x094d88c6, 0xf23d8335, 0x58363873, 0x667dbbdd, 0xb10daaf4, 0x39b7e626, 0xbaaf0e10, 0x4ab499d0],
   [⟨4, 2, r###"#[derive(Clone, Debug)]
pub struct Transition {
"###⟩,
   ⟨10, 2, r###"#[derive(Clone, Debug, Default)]
pub struct State {
"###⟩,
   ⟨16, 2, r###"#[derive(Clone, Debug)]
pub struct Nfa {
"###⟩,
   ⟨23, 2, r###"#[derive(Clone, Copy, Debug)]
struct Fragment {
"###⟩,
   ⟨29, 1, r###"impl Nfa {
"###⟩,
   ⟨34, 1, r###"    pub fn from_expr(expr: &Expr) -> Self {
"###⟩,
   ⟨49, 1, r###"    pub fn reversed(&self) -> Self {
"###⟩,
   ⟨69, 1, r###"    pub fn start_subset(&self) -> Vec<usize> {
"###⟩,
   ⟨73, 1, r###"    pub fn step(&self, subset: &[usize], ch: char) -> Vec<usize> {
"###⟩,
   ⟨90, 1, r###"    pub fn is_accepting(&self, subset: &[usize]) -> bool {
"###⟩,
   ⟨98, 1, r###"    pub fn outgoing_sets<'a>(&'a self, subset: &'a [usize]) -> impl Iterator<Item = &'a CharSet> {
"###⟩,
   ⟨107, 1, r###"    pub fn matches(&self, input: &str) -> bool {
"###⟩,
   ⟨118, 4, r###"    pub(crate) fn epsilon_closure<I>(&self, initial: I) -> Vec<usize>
    where
        I: IntoIterator<Item = usize>,
    {
"###⟩,
   ⟨146, 1, r###"struct Builder {
"###⟩,
   ⟨150, 2, r###"impl Builder {
    fn state(&mut self) -> usize {
"###⟩,
   ⟨157, 1, r###"    fn epsilon(&mut self, from: usize, to: usize) {
"###⟩,
   ⟨161, 1, r###"    fn transition(&mut self, from: usize, to: usize, set: CharSet) {
"###⟩,
   ⟨169, 1, r###"    fn empty(&mut self) -> Fragment {
"###⟩,
   ⟨176, 1, r###"    fn build(&mut self, expr: &Expr) -> Fragment {
"###⟩,
   ⟨235, 1, r###"    fn repeat(&mut self, expr: &Expr, min: usize, max: Option<usize>) -> Fragment {
"###⟩]⟩

def parserFile : File :=
  ⟨"rust/src/parser.rs", fun f => f.parser, 30838,
   #[0x3add25cc, 0xb59d5007, 0x2a5472b2, 0x8d127e27, 0x759e2381, 0xe19c3b5d, 0xbc288fea, 0xb78e969b],
   [⟨7, 3, r###"#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum FrontendErrorKind {
"###⟩,
   ⟨14, 1, r###"#[derive(Clone, Debug, Error, Serialize)]
"###⟩,
   ⟨16, 1, r###"pub struct FrontendError {
"###⟩,
   ⟨24, 2, r###"impl FrontendError {
    fn new(kind: FrontendErrorKind, message: impl Into<String>, span: Span) -> Self {
"###⟩,
   ⟨35, 1, r###"    fn syntax(message: impl Into<String>, span: Span) -> Self {
"###⟩,
   ⟨39, 1, r###"    fn unsupported(message: impl Into<String>, span: Span) -> Self {
"###⟩,
   ⟨43, 1, r###"    fn with_hint(mut self, hint: impl Into<String>) -> Self {
"###⟩,
   ⟨48, 1, r###"    fn with_default_hint(mut self) -> Self {
"###⟩,
   ⟨55, 1, r###"    pub fn span(&self) -> Span {
"###⟩,
   ⟨60, 1, r###"pub fn parse(pattern: &str, config: &Config) -> Result<Expr, FrontendError> {
"###⟩,
   ⟨64, 1, r###"fn parse_inner(pattern: &str, config: &Config) -> Result<Expr, FrontendError> {
"###⟩,
   ⟨77, 1, r###"struct Parser<'a> {
"###⟩,
   ⟨84, 2, r###"impl<'a> Parser<'a> {
    fn new(input: &'a str, config: &'a Config) -> Self {
"###⟩,
   ⟨94, 1, r###"    fn peek(&self) -> Option<(usize, char)> {
"###⟩,
   ⟨98, 1, r###"    fn peek_n(&self, n: usize) -> Option<(usize, char)> {
"###⟩,
   ⟨102, 1, r###"    fn bump(&mut self) -> Option<(usize, char)> {
"###⟩,
   ⟨110, 1, r###"    fn current_offset(&self) -> usize {
"###⟩,
   ⟨116, 1, r###"    fn parse_alt(&mut self) -> Result<Expr, FrontendError> {
"###⟩,
   ⟨131, 1, r###"    fn parse_concat(&mut self) -> Result<Expr, FrontendError> {
"###⟩,
   ⟨148, 1, r###"    fn parse_repeat(&mut self) -> Result<Expr, FrontendError> {
"###⟩,
   ⟨198, 1, r###"    fn parse_braced_quantifier(&mut self) -> Result<(usize, Option<usize>, usize), FrontendError> {
"###⟩,
   ⟨270, 1, r###"    fn parse_number(&mut self) -> Result<Option<usize>, FrontendError> {
"###⟩,
   ⟨294, 1, r###"    fn parse_atom(&mut self) -> Result<Expr, FrontendError> {
"###⟩,
   ⟨355, 1, r###"    fn parse_escape(&mut self, in_class: bool) -> Result<Expr, FrontendError> {
"###⟩,
   ⟨429, 1, r###"    fn literal_expr(&self, ch: char, span: Span) -> Result<Expr, FrontendError> {
"###⟩,
   ⟨440, 1, r###"    fn parse_class(&mut self, class_start: usize) -> Result<Expr, FrontendError> {
"###⟩,
   ⟨499, 5, r###"    fn parse_class_atom(
        &mut self,
        class_start: usize,
        saw_item: bool,
    ) -> Result<ClassAtom, FrontendError> {
"###⟩,
   ⟨531, 1, r###"struct ClassAtom {
"###⟩,
   ⟨537, 2, r###"impl ClassAtom {
    fn literal(ch: char, span: Span) -> Self {
"###⟩,
   ⟨547, 1, r###"fn validate_anchors(expr: &Expr) -> Result<(), FrontendError> {
"###⟩,
   ⟨576, 1, r###"fn reject_nested_anchor(expr: &Expr) -> Result<(), FrontendError> {
"###⟩,
   ⟨593, 1, r###"pub const SYNTAX_HELP: &str = r#"Supported regex subset (full-string semantics)
"###⟩]⟩

def reportFile : File :=
  ⟨"rust/src/report.rs", fun f => f.nfa.report, 4603,
   #[0x782fef1e, 0x7026740c, 0x504cec95, 0x67709c88, 0x5e84d4c4, 0x0009d664, 0x615847d6, 0x21d61974],
   [⟨7, 4, r###"    pub const IN_BOTH: &str = "in_both";
    pub const LEFT_ONLY: &str = "left_only";
    pub const RIGHT_ONLY: &str = "right_only";
    pub const IN_LANGUAGE: &str = "in_language";
"###⟩,
   ⟨13, 7, r###"#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "UPPERCASE")]
pub enum Verdict {
    Yes,
    No,
    Unknown,
    Unsupported,
"###⟩,
   ⟨22, 2, r###"impl Verdict {
    pub fn as_str(self) -> &'static str {
"###⟩,
   ⟨33, 2, r###"#[derive(Clone, Debug, Serialize)]
pub struct Witness {
"###⟩,
   ⟨40, 2, r###"impl Witness {
    pub fn new(value: String, relation: impl Into<String>) -> Self {
"###⟩,
   ⟨51, 2, r###"#[derive(Clone, Debug, Serialize)]
pub struct Diagnostic {
"###⟩,
   ⟨62, 2, r###"#[derive(Clone, Debug, Default, Serialize)]
pub struct Timings {
"###⟩,
   ⟨73, 2, r###"impl Timings {
    pub fn refresh_total(&mut self) {
"###⟩,
   ⟨84, 2, r###"#[derive(Clone, Debug, Serialize)]
pub struct Statistics {
"###⟩,
   ⟨97, 2, r###"#[derive(Clone, Debug, Serialize)]
pub struct Semantics {
"###⟩,
   ⟨106, 2, r###"#[derive(Clone, Debug, Serialize)]
pub struct OrientationProbeStatistics {
"###⟩,
   ⟨121, 2, r###"#[derive(Clone, Debug, Serialize)]
pub struct OrientationSelection {
"###⟩,
   ⟨132, 2, r###"#[derive(Clone, Debug, Serialize)]
pub struct BackendInfo {
"###⟩,
   ⟨143, 2, r###"#[derive(Clone, Debug, Serialize)]
pub struct Report {
"###⟩]⟩

def pinFile : File :=
  ⟨"pin.mir", fun f => f.nfa.mir, 2322061,
   #[0x415a276c, 0xf0046ed9, 0x9c85d227, 0xa0769843, 0x0ec788b5, 0x3f1d6e26, 0xcce1ce99, 0x31dd91be],
   [⟨64025, 1, r###"const IN_LANGUAGE: &str = const "in_language";
"###⟩]⟩

def cliFile : File :=
  ⟨"cli.mir", fun f => f.cli, 733735,
   #[0x1b5c6d18, 0x6679c8a9, 0x563f9a7a, 0xf8f09284, 0x91a70c81, 0xb6a18c04, 0xd73ff64b, 0x9bcf1e83],
   [⟨4, 1, r###"const INPUT_ERROR_EXIT: u8 = const 2_u8;
"###⟩,
   ⟨6, 1, r###"const INTERNAL_ERROR_EXIT: u8 = const 3_u8;
"###⟩]⟩

def files : List File := [abstractionFile, analysisFile, astFile, charsetFile, configFile, libFile, mainFile, nfaFile, parserFile, reportFile, pinFile, cliFile]

end RegexRel.SourceMatch.PublicPin
