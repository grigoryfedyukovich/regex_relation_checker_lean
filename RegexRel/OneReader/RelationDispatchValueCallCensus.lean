import RegexRel.OneReader.RelationValidatorCallerCode
import RegexRel.OneReader.ValueReachedRegistry

/-! Exact syntactic terminal-call census of the public-relation route set.
The source ledger and relocated instruction stream reproduce the lists
with OneReaderRelationCallCensus.py. Library wrappers carrying a
first-party closure/key/formatter are conservatively not E3 outcomes:
a binding must expose the reached first-party child or refuse. The
external library list is a candidate whitelist, not a proof of native
library semantics or a claim that all syntactic arms are reached. -/
namespace RegexRel.OneReader.RelationDispatch
open RelationValidatorCaller (binaryCode emptyCode)
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def relationDirectFirstNames : List String := [
  "<Alphabet as Clone>::clone",
  "<Alphabet as PartialEq>::eq",
  "<CharSet as Clone>::clone",
  "<Config as Clone>::clone",
  "<FrontendError as Into<AnalyzeError>>::into",
  "<FrontendErrorKind as PartialEq>::eq",
  "<Self as RelationBackend>::analyze_binary",
  "<Self as RelationBackend>::analyze_empty",
  "<State as Default>::default",
  "<SubsetKey as Clone>::clone",
  "<Timings as Default>::default",
  "<analysis::ProductKey as Clone>::clone",
  "<dyn RelationBackend as RelationBackend>::analyze_binary_expr",
  "<dyn RelationBackend as RelationBackend>::analyze_empty_expr",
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
  "CharSet::intervals",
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
  "Nfa::outgoing_sets",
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
  "alphabet_boundaries::<T>",
  "analysis::classify_relation",
  "analysis::reconstruct::<SubsetKey>",
  "analysis::reconstruct::<analysis::ProductKey>",
  "analysis::search_product",
  "analysis::search_single",
  "analysis::stopped_result",
  "analyze_binary_with_backend",
  "analyze_empty_with_backend",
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
  "parse",
  "parse_inner",
  "reject_nested_anchor",
  "remaining_budget",
  "report_from_binary_outcome",
  "report_from_empty_outcome",
  "representative_chars::<&CharSet>",
  "required_states",
  "semantics",
  "sum_states",
  "unsupported_report",
  "validate_anchors",
  "validate_binary_witness",
  "validate_empty_witness"
]

def relationCallbackBearingNames : List String := [
  "<Enumerate<std::vec::IntoIter<bool>> as Iterator>::filter_map::<usize, {closure@src/nfa.rs:141:25: 141:44}>",
  "<Filter<FilterMap<std::vec::IntoIter<u32>, fn(u32) -> std::option::Option<char> {char::methods::<impl char>::from_u32}>, {closure@src/charset.rs:316:17: 316:21}> as Iterator>::collect::<Vec<char>>",
  "<FilterMap<Enumerate<std::vec::IntoIter<bool>>, {closure@src/nfa.rs:141:25: 141:44}> as Iterator>::collect::<Vec<usize>>",
  "<FilterMap<std::vec::IntoIter<u32>, fn(u32) -> std::option::Option<char> {char::methods::<impl char>::from_u32}> as Iterator>::filter::<{closure@src/charset.rs:316:17: 316:21}>",
  "<FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}> as Iterator>::chain::<FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}>>",
  "<FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}> as Iterator>::collect::<Vec<&CharSet>>",
  "<Windows<'_, usize> as Iterator>::all::<{closure@src/nfa.rs:92:35: 92:43}>",
  "<std::iter::Chain<FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}>, FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}>> as Iterator>::collect::<Vec<&CharSet>>",
  "<std::slice::Iter<'_, T> as Iterator>::any::<{closure@src/charset.rs:316:38: 316:43}>",
  "<std::slice::Iter<'_, Transition> as Iterator>::map::<&CharSet, {closure@src/nfa.rs:103:22: 103:34}>",
  "<std::slice::Iter<'_, usize> as Iterator>::flat_map::<std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}>",
  "HashSet::<SubsetKey>::insert",
  "HashSet::<analysis::ProductKey>::insert",
  "Result::<(), FrontendError>::map_err::<FrontendError, fn(FrontendError) -> FrontendError {FrontendError::with_default_hint}>",
  "Result::<Expr, FrontendError>::map_err::<FrontendError, fn(FrontendError) -> FrontendError {FrontendError::with_default_hint}>",
  "core::slice::<impl [Interval]>::partition_point::<{closure@src/charset.rs:104:30: 104:40}>",
  "format",
  "std::option::Option::<&(usize, char)>::map::<usize, {closure@src/parser.rs:359:18: 359:31}>",
  "std::option::Option::<&Expr>::map::<usize, {closure@src/parser.rs:123:39: 123:45}>",
  "std::option::Option::<&Expr>::map::<usize, {closure@src/parser.rs:140:36: 140:42}>",
  "std::option::Option::<(usize, char)>::map::<usize, {closure@src/parser.rs:112:18: 112:31}>",
  "std::option::Option::<(usize, char)>::ok_or_else::<FrontendError, {closure@src/parser.rs:228:58: 228:60}>",
  "std::option::Option::<(usize, char)>::ok_or_else::<FrontendError, {closure@src/parser.rs:295:50: 295:52}>",
  "std::option::Option::<(usize, char)>::ok_or_else::<FrontendError, {closure@src/parser.rs:504:50: 504:52}>",
  "std::option::Option::<usize>::and_then::<usize, {closure@src/nfa.rs:376:27: 376:35}>",
  "std::option::Option::<usize>::and_then::<usize, {closure@src/nfa.rs:377:27: 377:35}>",
  "std::option::Option::<usize>::and_then::<usize, {closure@src/parser.rs:281:27: 281:34}>",
  "std::option::Option::<usize>::ok_or_else::<FrontendError, {closure@src/parser.rs:200:51: 200:53}>",
  "std::option::Option::<usize>::ok_or_else::<FrontendError, {closure@src/parser.rs:282:29: 282:31}>",
  "std::slice::<impl [Interval]>::sort_by_key::<(u32, u32), {closure@src/charset.rs:54:31: 54:41}>"
]

def relationE3CandidateNames : List String := [
  "<&Vec<Expr> as IntoIterator>::into_iter",
  "<&Vec<Interval> as IntoIterator>::into_iter",
  "<&Vec<Transition> as IntoIterator>::into_iter",
  "<&Vec<usize> as IntoIterator>::into_iter",
  "<&[Expr] as IntoIterator>::into_iter",
  "<&[Interval] as IntoIterator>::into_iter",
  "<&[T] as IntoIterator>::into_iter",
  "<&[usize] as IntoIterator>::into_iter",
  "<(u32, u32) as PartialOrd>::le",
  "<<I as IntoIterator>::IntoIter as Iterator>::next",
  "<CharIndices<'_> as IntoIterator>::into_iter",
  "<CharIndices<'_> as Iterator>::collect::<Vec<(usize, char)>>",
  "<CharIndices<'_> as Iterator>::next",
  "<Chars<'_> as IntoIterator>::into_iter",
  "<Chars<'_> as Iterator>::count",
  "<Chars<'_> as Iterator>::next",
  "<Duration as PartialOrd>::ge",
  "<Enumerate<std::slice::Iter<'_, Expr>> as IntoIterator>::into_iter",
  "<Enumerate<std::slice::Iter<'_, Expr>> as Iterator>::next",
  "<I as IntoIterator>::into_iter",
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
  "<T as Borrow<CharSet>>::borrow",
  "<Vec<&CharSet> as Deref>::deref",
  "<Vec<(usize, char)> as Deref>::deref",
  "<Vec<Expr> as Deref>::deref",
  "<Vec<Interval> as Clone>::clone",
  "<Vec<Interval> as Deref>::deref",
  "<Vec<Interval> as DerefMut>::deref_mut",
  "<Vec<Interval> as IntoIterator>::into_iter",
  "<Vec<Interval> as std::ops::Index<usize>>::index",
  "<Vec<State> as IndexMut<usize>>::index_mut",
  "<Vec<State> as std::ops::Index<usize>>::index",
  "<Vec<Transition> as Default>::default",
  "<Vec<Transition> as Deref>::deref",
  "<Vec<analysis::SearchNode<SubsetKey>> as Deref>::deref",
  "<Vec<analysis::SearchNode<SubsetKey>> as std::ops::Index<usize>>::index",
  "<Vec<analysis::SearchNode<analysis::ProductKey>> as Deref>::deref",
  "<Vec<analysis::SearchNode<analysis::ProductKey>> as std::ops::Index<usize>>::index",
  "<Vec<bool> as IndexMut<usize>>::index_mut",
  "<Vec<bool> as IntoIterator>::into_iter",
  "<Vec<bool> as std::ops::Index<usize>>::index",
  "<Vec<char> as DerefMut>::deref_mut",
  "<Vec<char> as IntoIterator>::into_iter",
  "<Vec<u32> as DerefMut>::deref_mut",
  "<Vec<u32> as IntoIterator>::into_iter",
  "<Vec<usize> as Clone>::clone",
  "<Vec<usize> as Default>::default",
  "<Vec<usize> as Deref>::deref",
  "<Vec<usize> as Hash>::hash::<__H>",
  "<Vec<usize> as PartialEq>::eq",
  "<VecDeque<usize> as From<[usize; 1]>>::from",
  "<impl Into<String> as Into<std::string::String>>::into",
  "<std::ops::Range<usize> as IntoIterator>::into_iter",
  "<std::ops::Range<usize> as Iterator>::next",
  "<std::option::Option<std::string::String> as Clone>::clone",
  "<std::slice::Iter<'_, Expr> as IntoIterator>::into_iter",
  "<std::slice::Iter<'_, Expr> as Iterator>::enumerate",
  "<std::slice::Iter<'_, Expr> as Iterator>::next",
  "<std::slice::Iter<'_, Interval> as Iterator>::next",
  "<std::slice::Iter<'_, T> as Iterator>::next",
  "<std::slice::Iter<'_, Transition> as Iterator>::next",
  "<std::slice::Iter<'_, usize> as Iterator>::next",
  "<std::string::String as Clone>::clone",
  "<std::string::String as Deref>::deref",
  "<std::vec::IntoIter<Interval> as Iterator>::next",
  "<std::vec::IntoIter<bool> as Iterator>::enumerate",
  "<std::vec::IntoIter<char> as Iterator>::collect::<std::string::String>",
  "<std::vec::IntoIter<char> as Iterator>::next",
  "<std::vec::IntoIter<u32> as Iterator>::filter_map::<char, fn(u32) -> std::option::Option<char> {char::methods::<impl char>::from_u32}>",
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
  "Arguments::<'_>::new::<123, 1>",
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
  "Arguments::<'_>::new::<41, 3>",
  "Arguments::<'_>::new::<43, 1>",
  "Arguments::<'_>::new::<47, 1>",
  "Arguments::<'_>::new::<48, 1>",
  "Arguments::<'_>::new::<58, 1>",
  "Arguments::<'_>::new::<59, 2>",
  "Arguments::<'_>::new::<63, 1>",
  "Box::<Expr>::new",
  "Box::<[Expr; 1]>::new_uninit",
  "Box::<[Interval; 1]>::new_uninit",
  "Box::<[Interval; 2]>::new_uninit",
  "Box::<[Interval; 4]>::new_uninit",
  "Box::<[analysis::SearchNode<SubsetKey>; 1]>::new_uninit",
  "Box::<[analysis::SearchNode<analysis::ProductKey>; 1]>::new_uninit",
  "Box::<[std::string::String; 6]>::new_uninit",
  "Box::<[u32; 2]>::new_uninit",
  "Duration::as_millis",
  "Duration::from_millis",
  "Formatter::<'_>::write_str",
  "HashSet::<SubsetKey>::new",
  "HashSet::<analysis::ProductKey>::new",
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
  "Vec::<analysis::SearchNode<SubsetKey>>::len",
  "Vec::<analysis::SearchNode<SubsetKey>>::push",
  "Vec::<analysis::SearchNode<analysis::ProductKey>>::len",
  "Vec::<analysis::SearchNode<analysis::ProductKey>>::push",
  "Vec::<char>::new",
  "Vec::<char>::push",
  "Vec::<u32>::dedup",
  "Vec::<u32>::push",
  "Vec::<usize>::is_empty",
  "Vec::<usize>::new",
  "Vec::<usize>::pop",
  "Vec::<usize>::push",
  "VecDeque::<usize>::pop_front",
  "VecDeque::<usize>::push_back",
  "char::methods::<impl char>::len_utf8",
  "char::methods::<impl char>::to_digit",
  "core::bool::<impl bool>::then_some::<usize>",
  "core::fmt::rt::Argument::<'_>::new_debug::<Alphabet>",
  "core::fmt::rt::Argument::<'_>::new_debug::<Query>",
  "core::fmt::rt::Argument::<'_>::new_debug::<char>",
  "core::fmt::rt::Argument::<'_>::new_debug::<std::string::String>",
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
  "core::slice::<impl [T]>::iter",
  "core::slice::<impl [Transition]>::iter",
  "core::slice::<impl [char]>::reverse",
  "core::slice::<impl [u32]>::sort_unstable",
  "core::slice::<impl [usize]>::binary_search",
  "core::slice::<impl [usize]>::iter",
  "core::slice::<impl [usize]>::windows",
  "core::str::<impl str>::char_indices",
  "core::str::<impl str>::chars",
  "core::str::<impl str>::len",
  "must_use::<std::string::String>",
  "std::boxed::box_assume_init_into_vec_unsafe::<Expr, 1>",
  "std::boxed::box_assume_init_into_vec_unsafe::<Interval, 1>",
  "std::boxed::box_assume_init_into_vec_unsafe::<Interval, 2>",
  "std::boxed::box_assume_init_into_vec_unsafe::<Interval, 4>",
  "std::boxed::box_assume_init_into_vec_unsafe::<analysis::SearchNode<SubsetKey>, 1>",
  "std::boxed::box_assume_init_into_vec_unsafe::<analysis::SearchNode<analysis::ProductKey>, 1>",
  "std::boxed::box_assume_init_into_vec_unsafe::<std::string::String, 6>",
  "std::boxed::box_assume_init_into_vec_unsafe::<u32, 2>",
  "std::option::Option::<&(usize, char)>::copied",
  "std::option::Option::<&str>::unwrap_or",
  "std::option::Option::<(usize, char)>::expect",
  "std::option::Option::<(usize, char)>::is_some",
  "std::option::Option::<Expr>::expect",
  "std::option::Option::<Witness>::as_mut",
  "std::option::Option::<std::string::String>::as_deref",
  "std::option::Option::<std::string::String>::is_none",
  "std::option::Option::<std::string::String>::unwrap_or_default",
  "std::option::Option::<usize>::ok_or::<NfaBuildError>",
  "std::option::Option::<usize>::unwrap_or",
  "std::slice::<impl [Interval]>::to_vec",
  "std::str::<impl str>::to_lowercase",
  "std::vec::from_elem::<bool>"
]


def relationNestedFirst (name : String) : Bool :=
  relationDirectFirstNames.contains name || relationCallbackBearingNames.contains name

def relationNestedE3 (name : String) : Bool :=
  !relationNestedFirst name && relationE3CandidateNames.contains name

def relationCoreFirstNames : List String := [
  "parse","required_states","Nfa::from_expr","remaining_budget",
  "<FrontendErrorKind as PartialEq>::eq","<FrontendError as Into<AnalyzeError>>::into",
  "unsupported_report","build_refusal_report",
  "<dyn RelationBackend as RelationBackend>::analyze_binary_expr",
  "<dyn RelationBackend as RelationBackend>::analyze_empty_expr",
  "report_from_binary_outcome","report_from_empty_outcome",
  "validate_binary_witness","validate_empty_witness"]

def relationCoreE3Names : List String := [
  "Instant::now","Instant::elapsed",
  "<Result<(), AnalyzeError> as Try>::branch",
  "<Result<report::Report, AnalyzeError> as FromResidual<Result<!, AnalyzeError>>>::from_residual",
  "@drop"]

/-- The wrong-query formatting branch is not admitted to the canonical
binary query; no formatter result is supplied to evade that check. -/
def relationCoreRefusedNames : List String := [
  "core::fmt::rt::Argument::<'_>::new_debug::<Query>","Arguments::<'_>::new::<123, 1>",
  "format","must_use::<std::string::String>"]

def relationCoreFirst (name : String) : Bool := relationCoreFirstNames.contains name
def relationCoreE3 (name : String) : Bool := !relationNestedFirst name && relationCoreE3Names.contains name

def relationFirst : Nat → String → Bool
  | 0 => relationCoreFirst
  | _+1 => relationNestedFirst

def relationExternal : Nat → String → Bool
  | 0 => relationCoreE3
  | _+1 => relationNestedE3

def terminalNames (g : List Code) : List String :=
  g.filterMap fun c => match c.last with
    | .call _ name _ _ => some name
    | .drop _ _ => some "@drop"
    | _ => none

/-- Every syntactic core terminal is accounted for, including the
unreachable wrong-query formatting arm and explicit drop terminators. -/
theorem relationCore_census :
    ((terminalNames binaryCode ++ terminalNames emptyCode).eraseDups.all fun name =>
      relationCoreFirst name || relationCoreE3 name || relationCoreRefusedNames.contains name) = true ∧
    (relationCoreFirstNames.all fun name => (terminalNames binaryCode ++ terminalNames emptyCode).contains name) = true ∧
    (relationCoreE3Names.all fun name => (terminalNames binaryCode ++ terminalNames emptyCode).contains name) = true ∧
    (relationCoreFirstNames.all relationNestedFirst) = true := by decide

theorem relationNested_no_external {name : String} (native : relationNestedFirst name = true) :
    relationNestedE3 name = false := by simp [relationNestedE3,native]

theorem relationCore_no_external {name : String} (native : relationNestedFirst name = true) :
    relationCoreE3 name = false := by simp [relationCoreE3,native]

theorem relationExternal_no_native (id : Nat) {name : String}
    (native : relationNestedFirst name = true) :
    relationExternal id name = false := by
  cases id
  · exact relationCore_no_external native
  · exact relationNested_no_external native

/-- In particular these two standard-library wrappers cannot return
unbound first-party callback answers. -/
theorem relationCallback_no_external :
    relationNestedE3 "HashSet::<SubsetKey>::insert" = false ∧
    relationNestedE3 "HashSet::<analysis::ProductKey>::insert" = false ∧
    relationNestedE3 "format" = false := by decide

end RegexRel.OneReader.RelationDispatch
