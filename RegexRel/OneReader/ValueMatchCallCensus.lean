import RegexRel.OneReader.MatchRouteCode
import RegexRel.OneReader.ValueCallSites

/-! Exact syntactic names, checked against the pinned public Match route
ledger and historical E3 operation inventory. Generic callback/key
wrappers are first-party obligations, not opaque E3 results.
A drop remains an explicit typed EndTrace step with retirement. -/
namespace RegexRel.OneReader.MatchSizeBuilderCalls
open ValueMemory (callNames)
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
def matchDirectFirstNames : List String := [
  "<Alphabet as Clone>::clone",
  "<Alphabet as PartialEq>::eq",
  "<CharSet as Clone>::clone",
  "<Config as Clone>::clone",
  "<FrontendError as Into<AnalyzeError>>::into",
  "<FrontendErrorKind as PartialEq>::eq",
  "<State as Default>::default",
  "<Timings as Default>::default",
  "<Verdict as PartialEq>::eq",
  "<dyn RelationBackend as RelationBackend>::match_input",
  "<dyn RelationBackend as RelationBackend>::name",
  "<dyn RelationBackend as RelationBackend>::orientation",
  "<dyn RelationBackend as RelationBackend>::orientation_selection",
  "<dyn RelationBackend as RelationBackend>::version",
  "<dyn RelationBackend as RelationBackend>::witness_order",
  "Alphabet::scalar_intervals",
  "CharSet::any",
  "CharSet::ascii_digits",
  "CharSet::ascii_space",
  "CharSet::ascii_word",
  "CharSet::clipped",
  "CharSet::complement",
  "CharSet::contains",
  "CharSet::empty",
  "CharSet::from_interval",
  "CharSet::from_u32_intervals",
  "CharSet::intersect",
  "CharSet::is_empty",
  "CharSet::push_merged",
  "CharSet::singleton",
  "CharSet::subtract",
  "CharSet::union",
  "ClassAtom::literal",
  "Expr::new",
  "FrontendError::new::<impl Into<String>>",
  "FrontendError::syntax::<&str>",
  "FrontendError::syntax::<std::string::String>",
  "FrontendError::unsupported::<&str>",
  "FrontendError::unsupported::<std::string::String>",
  "FrontendError::with_hint::<&str>",
  "Interval::new",
  "Nfa::epsilon_closure::<Vec<usize>>",
  "Nfa::epsilon_closure::<[usize; 1]>",
  "Nfa::from_expr",
  "Nfa::is_accepting",
  "Nfa::matches",
  "Nfa::start_subset",
  "Nfa::step",
  "NfaBuildError::message",
  "Parser::<'_>::bump",
  "Parser::<'_>::current_offset",
  "Parser::<'_>::literal_expr",
  "Parser::<'_>::new",
  "Parser::<'_>::parse_alt",
  "Parser::<'_>::parse_atom",
  "Parser::<'_>::parse_braced_quantifier",
  "Parser::<'_>::parse_class",
  "Parser::<'_>::parse_class_atom",
  "Parser::<'_>::parse_concat",
  "Parser::<'_>::parse_escape",
  "Parser::<'_>::parse_number",
  "Parser::<'_>::parse_repeat",
  "Parser::<'_>::peek",
  "Parser::<'_>::peek_n",
  "Span::join",
  "Span::new",
  "Timings::refresh_total",
  "Witness::new::<&str>",
  "analyze_match_with_backend",
  "assumptions",
  "base_report",
  "build_refusal_report",
  "check_group_depth",
  "count_states",
  "nfa::Builder::build",
  "nfa::Builder::empty",
  "nfa::Builder::epsilon",
  "nfa::Builder::repeat",
  "nfa::Builder::state",
  "nfa::Builder::transition",
  "nfa_match_input",
  "parse",
  "parse_inner",
  "reject_nested_anchor",
  "remaining_budget",
  "report_from_match_outcome",
  "required_states",
  "semantics",
  "sum_states",
  "unsupported_report",
  "validate_anchors",
  "validate_match_witness"
]

def matchCallbackBearingNames : List String := [
  "<<I as IntoIterator>::IntoIter as Iterator>::next",
  "<Enumerate<std::vec::IntoIter<bool>> as Iterator>::filter_map::<usize, {closure@src/nfa.rs:141:25: 141:44}>",
  "<FilterMap<Enumerate<std::vec::IntoIter<bool>>, {closure@src/nfa.rs:141:25: 141:44}> as Iterator>::collect::<Vec<usize>>",
  "<I as IntoIterator>::into_iter",
  "<Vec<Interval> as Clone>::clone",
  "<Windows<'_, usize> as Iterator>::all::<{closure@src/nfa.rs:92:35: 92:43}>",
  "<impl Into<String> as Into<std::string::String>>::into",
  "Result::<(), FrontendError>::map_err::<FrontendError, fn(FrontendError) -> FrontendError {FrontendError::with_default_hint}>",
  "Result::<Expr, FrontendError>::map_err::<FrontendError, fn(FrontendError) -> FrontendError {FrontendError::with_default_hint}>",
  "core::fmt::rt::Argument::<'_>::new_debug::<Alphabet>",
  "core::slice::<impl [Interval]>::partition_point::<{closure@src/charset.rs:104:30: 104:40}>",
  "format",
  "std::option::Option::<&(usize, char)>::map::<usize, {closure@src/parser.rs:359:18: 359:31}>",
  "std::option::Option::<&Expr>::map::<usize, {closure@src/parser.rs:123:39: 123:45}>",
  "std::option::Option::<&Expr>::map::<usize, {closure@src/parser.rs:140:36: 140:42}>",
  "std::option::Option::<(usize, char)>::map::<usize, {closure@src/parser.rs:112:18: 112:31}>",
  "std::option::Option::<(usize, char)>::ok_or_else::<FrontendError, {closure@src/parser.rs:228:58: 228:60}>",
  "std::option::Option::<(usize, char)>::ok_or_else::<FrontendError, {closure@src/parser.rs:295:50: 295:52}>",
  "std::option::Option::<(usize, char)>::ok_or_else::<FrontendError, {closure@src/parser.rs:504:50: 504:52}>",
  "std::option::Option::<std::string::String>::map::<Witness, {closure@src/analysis.rs:1852:22: 1852:25}>",
  "std::option::Option::<usize>::and_then::<usize, {closure@src/nfa.rs:376:27: 376:35}>",
  "std::option::Option::<usize>::and_then::<usize, {closure@src/nfa.rs:377:27: 377:35}>",
  "std::option::Option::<usize>::and_then::<usize, {closure@src/parser.rs:281:27: 281:34}>",
  "std::option::Option::<usize>::ok_or_else::<FrontendError, {closure@src/parser.rs:200:51: 200:53}>",
  "std::option::Option::<usize>::ok_or_else::<FrontendError, {closure@src/parser.rs:282:29: 282:31}>",
  "std::slice::<impl [Interval]>::to_vec",
  "std::slice::<impl [Interval]>::sort_by_key::<(u32, u32), {closure@src/charset.rs:54:31: 54:41}>"
]

def matchE3CandidateNames : List String := [
  "<&Vec<Expr> as IntoIterator>::into_iter",
  "<&Vec<Interval> as IntoIterator>::into_iter",
  "<&Vec<Transition> as IntoIterator>::into_iter",
  "<&Vec<usize> as IntoIterator>::into_iter",
  "<&[Expr] as IntoIterator>::into_iter",
  "<&[usize] as IntoIterator>::into_iter",
  "<(u32, u32) as PartialOrd>::le",
  "<CharIndices<'_> as IntoIterator>::into_iter",
  "<CharIndices<'_> as Iterator>::collect::<Vec<(usize, char)>>",
  "<CharIndices<'_> as Iterator>::next",
  "<Chars<'_> as IntoIterator>::into_iter",
  "<Chars<'_> as Iterator>::count",
  "<Chars<'_> as Iterator>::next",
  "<Duration as PartialOrd>::ge",
  "<Enumerate<std::slice::Iter<'_, Expr>> as IntoIterator>::into_iter",
  "<Enumerate<std::slice::Iter<'_, Expr>> as Iterator>::next",
  "<Result<(), AnalyzeError> as Try>::branch",
  "<Result<(), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual",
  "<Result<(), FrontendError> as Try>::branch",
  "<Result<(usize, char), FrontendError> as Try>::branch",
  "<Result<(usize, std::option::Option<usize>, usize), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual",
  "<Result<(usize, std::option::Option<usize>, usize), FrontendError> as Try>::branch",
  "<Result<ClassAtom, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual",
  "<Result<ClassAtom, FrontendError> as Try>::branch",
  "<Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual",
  "<Result<Expr, FrontendError> as Try>::branch",
  "<Result<report::Report, AnalyzeError> as FromResidual<Result<!, AnalyzeError>>>::from_residual",
  "<Result<std::option::Option<usize>, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual",
  "<Result<std::option::Option<usize>, FrontendError> as Try>::branch",
  "<Result<usize, FrontendError> as Try>::branch",
  "<Result<usize, NfaBuildError> as FromResidual<Result<!, NfaBuildError>>>::from_residual",
  "<Result<usize, NfaBuildError> as Try>::branch",
  "<Vec<(usize, char)> as Deref>::deref",
  "<Vec<Expr> as Deref>::deref",
  "<Vec<Interval> as Deref>::deref",
  "<Vec<Interval> as DerefMut>::deref_mut",
  "<Vec<Interval> as IntoIterator>::into_iter",
  "<Vec<Interval> as std::ops::Index<usize>>::index",
  "<Vec<State> as IndexMut<usize>>::index_mut",
  "<Vec<State> as std::ops::Index<usize>>::index",
  "<Vec<Transition> as Default>::default",
  "<Vec<bool> as IndexMut<usize>>::index_mut",
  "<Vec<bool> as IntoIterator>::into_iter",
  "<Vec<bool> as std::ops::Index<usize>>::index",
  "<Vec<usize> as Clone>::clone",
  "<Vec<usize> as Default>::default",
  "<Vec<usize> as Deref>::deref",
  "<std::ops::Range<usize> as IntoIterator>::into_iter",
  "<std::ops::Range<usize> as Iterator>::next",
  "<std::option::Option<std::string::String> as Clone>::clone",
  "<std::slice::Iter<'_, Expr> as IntoIterator>::into_iter",
  "<std::slice::Iter<'_, Expr> as Iterator>::enumerate",
  "<std::slice::Iter<'_, Expr> as Iterator>::next",
  "<std::slice::Iter<'_, Interval> as Iterator>::next",
  "<std::slice::Iter<'_, Transition> as Iterator>::next",
  "<std::slice::Iter<'_, usize> as Iterator>::next",
  "<std::string::String as Clone>::clone",
  "<std::string::String as Deref>::deref",
  "<std::vec::IntoIter<Interval> as Iterator>::next",
  "<std::vec::IntoIter<bool> as Iterator>::enumerate",
  "<str as ToOwned>::to_owned",
  "<u128 as Default>::default",
  "<u32 as Ord>::max",
  "<u32 as Ord>::min",
  "<u64 as TryFrom<u128>>::try_from",
  "<usize as Ord>::max",
  "<usize as Ord>::min",
  "@drop",
  "Arguments::<'_>::from_str",
  "Arguments::<'_>::from_str_nonconst",
  "Arguments::<'_>::new::<17, 1>",
  "Arguments::<'_>::new::<18, 1>",
  "Arguments::<'_>::new::<20, 1>",
  "Arguments::<'_>::new::<23, 1>",
  "Arguments::<'_>::new::<24, 1>",
  "Arguments::<'_>::new::<26, 1>",
  "Arguments::<'_>::new::<29, 1>",
  "Arguments::<'_>::new::<30, 1>",
  "Arguments::<'_>::new::<31, 2>",
  "Arguments::<'_>::new::<34, 1>",
  "Arguments::<'_>::new::<37, 1>",
  "Arguments::<'_>::new::<47, 1>",
  "Arguments::<'_>::new::<48, 1>",
  "Arguments::<'_>::new::<57, 3>",
  "Arguments::<'_>::new::<58, 1>",
  "Arguments::<'_>::new::<59, 2>",
  "Arguments::<'_>::new::<63, 1>",
  "Box::<Expr>::new",
  "Box::<[Expr; 1]>::new_uninit",
  "Box::<[Interval; 1]>::new_uninit",
  "Box::<[Interval; 2]>::new_uninit",
  "Box::<[Interval; 4]>::new_uninit",
  "Box::<[std::string::String; 6]>::new_uninit",
  "Duration::as_millis",
  "Duration::from_millis",
  "Formatter::<'_>::write_str",
  "HashSet::<Vec<usize>>::contains::<Vec<usize>>",
  "HashSet::<Vec<usize>>::insert",
  "HashSet::<Vec<usize>>::len",
  "HashSet::<Vec<usize>>::new",
  "Instant::elapsed",
  "Instant::now",
  "Result::<u64, TryFromIntError>::unwrap_or",
  "Result::<usize, usize>::is_ok",
  "Vec::<Expr>::is_empty",
  "Vec::<Expr>::len",
  "Vec::<Expr>::new",
  "Vec::<Expr>::pop",
  "Vec::<Expr>::push",
  "Vec::<Interval>::is_empty",
  "Vec::<Interval>::len",
  "Vec::<Interval>::new",
  "Vec::<Interval>::push",
  "Vec::<Interval>::with_capacity",
  "Vec::<State>::len",
  "Vec::<State>::new",
  "Vec::<State>::push",
  "Vec::<Transition>::push",
  "Vec::<usize>::is_empty",
  "Vec::<usize>::new",
  "Vec::<usize>::pop",
  "Vec::<usize>::push",
  "char::methods::<impl char>::len_utf8",
  "char::methods::<impl char>::to_digit",
  "core::bool::<impl bool>::then_some::<usize>",
  "core::fmt::rt::Argument::<'_>::new_debug::<&str>",
  "core::fmt::rt::Argument::<'_>::new_debug::<char>",
  "core::fmt::rt::Argument::<'_>::new_display::<bool>",
  "core::fmt::rt::Argument::<'_>::new_display::<char>",
  "core::fmt::rt::Argument::<'_>::new_display::<u64>",
  "core::fmt::rt::Argument::<'_>::new_display::<usize>",
  "core::num::<impl u32>::saturating_add",
  "core::num::<impl usize>::checked_add",
  "core::num::<impl usize>::checked_mul",
  "core::num::<impl usize>::saturating_sub",
  "core::slice::<impl [(usize, char)]>::get::<usize>",
  "core::slice::<impl [Expr]>::iter",
  "core::slice::<impl [Expr]>::last",
  "core::slice::<impl [Interval]>::last_mut",
  "core::slice::<impl [usize]>::binary_search",
  "core::slice::<impl [usize]>::windows",
  "core::str::<impl str>::char_indices",
  "core::str::<impl str>::chars",
  "core::str::<impl str>::len",
  "must_use::<std::string::String>",
  "std::boxed::box_assume_init_into_vec_unsafe::<Expr, 1>",
  "std::boxed::box_assume_init_into_vec_unsafe::<Interval, 1>",
  "std::boxed::box_assume_init_into_vec_unsafe::<Interval, 2>",
  "std::boxed::box_assume_init_into_vec_unsafe::<Interval, 4>",
  "std::boxed::box_assume_init_into_vec_unsafe::<std::string::String, 6>",
  "std::option::Option::<&(usize, char)>::copied",
  "std::option::Option::<(usize, char)>::expect",
  "std::option::Option::<(usize, char)>::is_some",
  "std::option::Option::<Expr>::expect",
  "std::option::Option::<Witness>::as_mut",
  "std::option::Option::<std::string::String>::is_none",
  "std::option::Option::<usize>::ok_or::<NfaBuildError>",
  "std::option::Option::<usize>::unwrap_or",
  "std::str::<impl str>::to_lowercase",
  "std::vec::from_elem::<bool>"
]

def matchRefusedNames : List String := [

]


def matchNestedFirst (name : String) : Bool :=
  matchDirectFirstNames.contains name || matchCallbackBearingNames.contains name

def matchNestedE3 (name : String) : Bool :=
  !matchNestedFirst name && matchE3CandidateNames.contains name

def matchCoreFirstNames : List String := [
  "parse","required_states","Nfa::from_expr","remaining_budget",
  "<FrontendErrorKind as PartialEq>::eq","<FrontendError as Into<AnalyzeError>>::into",
  "unsupported_report","build_refusal_report",
  "<dyn RelationBackend as RelationBackend>::match_input",
  "report_from_match_outcome","validate_match_witness"]

def matchCoreE3Names : List String := [
  "Instant::now","Instant::elapsed",
  "<Result<(), AnalyzeError> as Try>::branch",
  "<Result<report::Report, AnalyzeError> as FromResidual<Result<!, AnalyzeError>>>::from_residual",
  "@drop"]

def matchCoreFirst (name : String) : Bool := matchCoreFirstNames.contains name
def matchCoreE3 (name : String) : Bool := !matchNestedFirst name && matchCoreE3Names.contains name

def matchFirst : Nat → String → Bool
  | 0 => matchCoreFirst
  | _+1 => matchNestedFirst

def matchExternal : Nat → String → Bool
  | 0 => matchCoreE3
  | _+1 => matchNestedE3

theorem matchCore_census :
    ((callNames MatchRoute.coreCode).eraseDups.all fun name =>
      matchCoreFirst name || matchCoreE3 name) = true ∧
    (matchCoreFirstNames.all fun name => (callNames MatchRoute.coreCode).contains name) = true ∧
    (matchCoreE3Names.all fun name => (callNames MatchRoute.coreCode).contains name) = true ∧
    (matchCoreFirstNames.all matchNestedFirst) = true := by decide

theorem matchExternal_no_first (id : Nat) {name : String}
    (first : matchNestedFirst name = true) : matchExternal id name = false := by
  cases id <;> simp [matchExternal,matchCoreE3,matchNestedE3,first]

theorem matchCallback_no_external :
    matchNestedE3 "<Vec<Interval> as Clone>::clone" = false ∧
    matchNestedE3 "<I as IntoIterator>::into_iter" = false ∧
    matchNestedE3 "format" = false ∧
    matchNestedE3 "<dyn RelationBackend as RelationBackend>::match_input" = false := by decide

theorem matchRefused_no_external :
    (matchRefusedNames.all fun name => !matchNestedE3 name && !matchCoreE3 name) = true := by decide

end RegexRel.OneReader.MatchSizeBuilderCalls
