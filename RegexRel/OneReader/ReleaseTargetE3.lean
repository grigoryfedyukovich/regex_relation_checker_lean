import RegexRel.OneReader.IntersectionSteps
import RegexRel.OneReader.Subtraction
import RegexRel.OneReader.RouteLibrary
import RegexRel.OneReader.ParseFitCursorCode
import RegexRel.OneReader.RankCliCore
import RegexRel.OneReader.RelationDispatchCanonicalRouteGate
import RegexRel.OneReader.RelationSearchWorld
import RegexRel.OneReader.RelationAlphabetWorld
import RegexRel.OneReader.ClassParserClassWorld
import RegexRel.OneReader.ParserAtomNextGroupWorld
import RegexRel.OneReader.NfaClosureRun
import RegexRel.OneReader.MatchValidatorLeaf
import RegexRel.OneReader.RelocateParserE3
import RegexRel.OneReader.RelocateBuilderE3
import RegexRel.OneReader.ClosedIntersectLibrary

/-! The external boundary of the observed evaluator. Return packets are
specified by library operations on their own arguments and live places.
The fixed wrappers and child frames stay in the installed machine. -/
namespace RegexRel.OneReader.ReleaseTarget.LibraryE3

open ClosedRegistry (Place Services)
open ParserGroup (readRef putRef option unit)
open MatchSizeBuilderCalls (nativeOpaque nativeRuntime)
open ForwardCli.DefaultStartup.Installed (defaults)

set_option maxRecDepth 32000
set_option maxHeartbeats 10000000

structure Allocation where
  intervals : Nat
  assumptions : Nat

structure Allocation.Valid (a : Allocation) : Prop where
  intervals : RefusalFit.AllocationFit a.intervals
  assumptions : RefusalFit.AllocationFit a.assumptions

inductive Clock where
  | membership (time : SourceMatch.Public.Time)
  | relation (receipts : RelationDispatch.CanonicalRelationReceipts) (validationMs : Nat)

def Clock.validationMs : Clock → Nat
  | .membership time => time.measured.validationMs
  | .relation _ t => t

private def noneAtom : ClassParser.AtomDeps :=
  ⟨fun _ _ => none, fun _ _ _ => none, fun _ => none, fun _ _ => none⟩

private def workerTime (clock : Clock) : Nat → Nat :=
  match clock with
  | .membership time => MatchSource.nanos time.worker
  | .relation receipts _ => fun i => receipts.now i - receipts.now 0

private def searchTime (clock : Clock) : Nat → Nat :=
  match clock with
  | .relation receipts _ => receipts.now
  | .membership time => time.worker.stamps

private def searchReceipt : Clock → Option RelationSearch.BoxReceipt
  | .relation receipts _ => some receipts.box
  | .membership _ => none

private def alphabetAddress : Clock → Nat
  | .relation receipts _ => receipts.alphabetAddress
  | .membership _ => 0

private def searchKey (owner : String) : String :=
  if owner = "analysis::search_single" then "SubsetKey" else "analysis::ProductKey"

private def searchNode (owner : String) : String :=
  "analysis::SearchNode<" ++ searchKey owner ++ ">"

private def searchType (owner : String) : String :=
  if owner = "analysis::search_single" then
    "std::mem::MaybeUninit<[analysis::SearchNode<analysis::SubsetKey>; 1]>"
  else "std::mem::MaybeUninit<[analysis::SearchNode<analysis::ProductKey>; 1]>"

private def searchOwner (owner : String) : Bool :=
  owner == "analysis::search_single" || owner == "analysis::search_product"

private def searchConst (owner : String) (clock : Clock) (name : String) : Option Val :=
  if name = layoutName (searchType owner) "ALIGN" then
    (searchReceipt clock).map (fun box => .nat box.alignment)
  else if name = layoutName (searchType owner) "SIZE" then
    (searchReceipt clock).map (fun box => .nat box.size)
  else none

private def indexedClock (clock : Clock) (s : Store) : Option Nat := do
  let .nat i := s LiveRelationJournal.cursorSlot | none
  return searchTime clock i

private def wordBinarySearch (s : Store) (r needle : Val) : Option (Val × Store) := do
  let xs ← NfaMatches.decodeSubset (← readRef s r)
  let .nat value ← readRef s needle | none
  let index := (xs.takeWhile (· < value)).length
  return (.node (if xs[index]? = some value then "Ok" else "Err") [.nat index], s)

/-- Ordinary operations interpreted as value packets. Calls may write the
referenced collection or retire their own Box backing. The captured
caller, rather than the library, retires the passed argument place. -/
private def scalarCall (name : String) (args : List Val) (s : Store) : Option (Val × Store) := do
  match name, args with
  | "@drop", [r, value] =>
    let seen ← readRef s r
    guard (ValueEquality.same seen value)
    match value with
    | .node "Box" [.boxPointer _ _ owner []] => return (unit, s.set owner .released)
    | _ => return (unit, s)
  | "char::methods::<impl char>::len_utf8", [.char c] => return (.nat c.utf8Size, s)
  | "core::str::<impl str>::len", [.str text] => return (.nat text.utf8ByteSize, s)
  | "core::str::<impl str>::chars", [.str text] => return (TimedWorker.chars text.toList, s)
  | "<str as ToOwned>::to_owned", [v@(.str _)]
  | "must_use::<std::string::String>", [v@(.str _)]
  | "<Chars<'_> as IntoIterator>::into_iter", [v@(.node "Chars" _)] => return (v, s)
  | "<std::string::String as Clone>::clone", [r]
  | "<std::string::String as Deref>::deref", [r] =>
    let value@(.str _) ← readRef s r | none
    return (value, s)
  | "std::str::<impl str>::to_lowercase", [.str text] => return (.str text.toLower, s)
  | "<u128 as Default>::default", [] => return (.nat 0, s)
  | "<usize as Ord>::min", [.nat a, .nat b]
  | "<u32 as Ord>::min", [.nat a, .nat b] => return (.nat (min a b), s)
  | "<usize as Ord>::max", [.nat a, .nat b]
  | "<u32 as Ord>::max", [.nat a, .nat b] => return (.nat (max a b), s)
  | "core::num::<impl usize>::saturating_sub", [.nat a, .nat b] => return (.nat (a - b), s)
  | "core::num::<impl usize>::checked_add", [.nat a, .nat b] =>
    return (option (if a + b < 2^64 then some (.nat (a + b)) else none), s)
  | "core::num::<impl usize>::checked_mul", [.nat a, .nat b] =>
    return (option (if a * b < 2^64 then some (.nat (a * b)) else none), s)
  | "<u64 as TryFrom<u128>>::try_from", [.nat n] =>
    return (if n < 2^64 then .node "Ok" [.nat n] else .node "Err" [.node "TryFromIntError" []], s)
  | "Result::<u64, TryFromIntError>::unwrap_or", [.node "Ok" [value], _] => return (value, s)
  | "Result::<u64, TryFromIntError>::unwrap_or", [.node "Err" [_], otherwise] => return (otherwise, s)
  | "Result::<usize, usize>::is_ok", [r] =>
    let .node tag [_] ← readRef s r | none
    guard (tag = "Ok" ∨ tag = "Err")
    return (.bool (tag == "Ok"), s)
  | "std::option::Option::<Witness>::as_mut", args => LiveRelation.optionWitnessAsMut args s
  | "std::option::Option::<(usize, char)>::expect", [.node "Some" [value], .str _]
  | "std::option::Option::<Expr>::expect", [.node "Some" [value], .str _]
  | "std::option::Option::<usize>::unwrap_or", [.node "Some" [value], _]
  | "std::option::Option::<&str>::unwrap_or", [.node "Some" [value], _]
  | "std::option::Option::<std::string::String>::unwrap_or_default", [.node "Some" [value]] =>
    return (value, s)
  | "std::option::Option::<usize>::unwrap_or", [.node "None" [], otherwise]
  | "std::option::Option::<&str>::unwrap_or", [.node "None" [], otherwise] => return (otherwise, s)
  | "std::option::Option::<std::string::String>::unwrap_or_default", [.node "None" []] => return (.str "", s)
  | "std::option::Option::<std::string::String>::as_deref", [r]
  | "<std::option::Option<std::string::String> as Clone>::clone", [r]
  | "<Vec<usize> as Clone>::clone", [r] => return (← readRef s r, s)
  | "Box::<Expr>::new", [value@(.node "Expr" [_, _])] => return (.node "Box" [value], s)
  | "core::slice::<impl [usize]>::binary_search", [r, needle] => wordBinarySearch s r needle
  | "core::slice::<impl [usize]>::windows", [r, .nat 2] =>
    let value ← readRef s r
    let _ ← NfaMatches.decodeSubset value
    return (.node "Windows" [value], s)
  | "<VecDeque<usize> as From<[usize; 1]>>::from", [.node "[]" [.nat id]] =>
    return (RelationSearch.queue [id], s)
  | "VecDeque::<usize>::pop_front", [r] => RelationSearch.popQueue s r
  | "VecDeque::<usize>::push_back", [r, .nat id] => return (unit, ← RelationSearch.pushQueue s r id)
  | "<Chars<'_> as Iterator>::count", [.node "Chars" values] => return (.nat values.length, s)
  | "<Vec<char> as IntoIterator>::into_iter", [v@(.node "Chars" _)] => return (v, s)
  | "<Vec<char> as IntoIterator>::into_iter", [.node "slice" values]
  | "<Vec<char> as IntoIterator>::into_iter", [.node "Vec" values] => return (.node "Chars" values, s)
  | "<std::vec::IntoIter<char> as Iterator>::next", [r]
  | "<Chars<'_> as Iterator>::next", [r] =>
    let .node "Chars" values ← readRef s r | none
    match values with
    | [] => return (option none, s)
    | c@(.char _) :: rest => return (option (some c), ← putRef s r (.node "Chars" rest))
    | _ => none
  | name, [v] =>
    if name.startsWith "<Result<" && name.endsWith " as Try>::branch" then
      (ParserOuter.branch v).map (·, s)
    else if name.startsWith "<Result<" && (name.splitOn " as FromResidual<").length = 2 then
      match v with
      | .node "Err" [_] => return (v, s)
      | _ => none
    else if name.startsWith "<Vec<" && (name.endsWith " as Deref>::deref" || name.endsWith " as DerefMut>::deref_mut") then
      let .node tag _ ← readRef s v | none
      guard (tag = "slice" ∨ tag = "Vec" ∨ tag = "Chars")
      return (v, s)
    else if name.startsWith "Vec::<" && name.endsWith ">::len" then
      let .node tag values ← readRef s v | none
      guard (tag = "slice" ∨ tag = "Vec" ∨ tag = "Chars")
      return (.nat values.length, s)
    else none
  | name, [r, value] =>
    if name.startsWith "<Vec<" && (name.endsWith ">::index" || name.endsWith ">::index_mut") then
      let .nat i := value | none
      return (← RelationSearch.indexRef s r i, s)
    else if name.startsWith "Vec::<" && name.endsWith ">::push" then
      return (unit, ← RelationSearch.pushSlice s r value)
    else none
  | name, [] =>
    if (name.startsWith "Vec::<" && name.endsWith ">::new") ||
      (name.startsWith "<Vec<" && name.endsWith " as Default>::default") then
      return (.node "slice" [], s)
    else if name.startsWith "HashSet::<" && name.endsWith ">::new" then
      return (.node "HashSet" [], s)
    else none
  | _, _ => none

private def clockCall (clock : Clock) (owner name : String) (args : List Val) (s : Store) :
    Option (Val × Store) := do
  match name, args with
  | "Instant::now", [] =>
    if searchOwner owner then return (.nat (← indexedClock clock s), s)
    else if owner = "nfa_match_input" then return (.node "Instant" [], s)
    else return (.nat 0, s)
  | "Instant::elapsed", [r] =>
    if searchOwner owner || owner == "analysis::stopped_result" then
      let .nat started ← readRef s r | none
      let now ← indexedClock clock s
      guard (started ≤ now)
      return (.nat (now - started), s)
    else if owner = "nfa_match_input" then
      let .node "Instant" [] ← readRef s r | none
      return (.nat (workerTime clock (TimedWorker.reads s)), s)
    else if owner == "validate_match_witness" || owner == "validate_empty_witness" ||
      owner == "validate_binary_witness" then
      let .nat 0 ← readRef s r | none
      return (.nat clock.validationMs, s)
    else none
  | "Duration::from_millis", [.nat n] => return (.nat (n * 1000000), s)
  | "<Duration as PartialOrd>::ge", [l, r] =>
    return (← TimedWorker.geDuration (← readRef s l) (← readRef s r), s)
  | "Duration::as_millis", [r] =>
    let .nat n ← readRef s r | none
    if owner == "nfa_match_input" || searchOwner owner || owner == "analysis::stopped_result" then
      return (.nat (n / 1000000), s)
    else return (.nat n, s)
  | _, _ => none

private def searchAllocation (clock : Clock) (owner name : String) (args : List Val) (s : Store) :
    Option (Val × Store) := do
  let box ← searchReceipt clock
  let place := LiveRelationJournal.boxSlot
  if name = "Box::<[" ++ searchNode owner ++ "; 1]>::new_uninit" then
    let [] := args | none
    let .released := s place | none
    return (.node "Box" [.boxPointer (searchType owner) box.address place []],
      s.set place RelationSearch.backing)
  else if name = "std::boxed::box_assume_init_into_vec_unsafe::<" ++ searchNode owner ++ ", 1>" then
    let [.node "Box" [.boxPointer ty address root []]] := args | none
    guard (ty = searchType owner ∧ address = box.address ∧ place = root)
    let .node "[]" [node] ← sub (s root) [1, 0] | none
    return (.node "slice" [node], s.set root .released)
  else none

private def matchWorkerWorld (clock : Clock) : World :=
  TimedWorker.world ⟨none, fun _ _ => none, fun _ => none⟩
    ⟨"", defaults.cap.toNat, defaults.deadline.toNat, workerTime clock⟩

private def groupWorld (img : Array String) (owner : String) : World :=
  let layout : ParserGroup.Layout := {}
  let provide := ParserGroup.service ParserGroup.fixed layout
  if owner = "Parser::<'_>::parse_atom" then
    let atom := ParserAtomLeaves.groupWorld img 0 0 (fun _ => none)
    {atom with
      const := ParserGroup.constants layout
      call := fun name args s => (atom.call name args s).orElse fun _ => provide name args s}
  else
    ⟨ParserGroup.tags, ParserGroup.constants layout, provide⟩

/-- The primitive table supplies the iterator constructors. The
installed callbacks consume these handles, including all filter tests. -/
private def representativePrimitives : World :=
  { FrontendErrors.services with call := fun name args s =>
    match name,args with
    | "<Vec<u32> as IntoIterator>::into_iter",[.node "Vec" xs] => some (.node "IterU32" xs,s)
    | "<std::vec::IntoIter<u32> as Iterator>::filter_map::<char, fn(u32) -> std::option::Option<char> {char::methods::<impl char>::from_u32}>",
      [.node "IterU32" xs,.node "Fn" [.str "char::methods::<impl char>::from_u32"]] =>
      some (.node "FilterMapChar" xs,s)
    | _,_ => none }

private def subsetPrimitives : World :=
  { FrontendErrors.services with call := fun name args s =>
    match name,args with
    | "core::slice::<impl [usize]>::iter",[r@(.ref _ _)] => some (.node "Iter" [r],s)
    | _,_ => none }

private def directModel (img : Array String) (a : Allocation) (clock : Clock) (owner : String) : World :=
  match owner with
  | "Parser::<'_>::parse_class" => ClassParser.classWorld img noneAtom 0
  | "Parser::<'_>::parse_class_atom" => ClassParser.atomWorld img noneAtom
  | "Parser::<'_>::parse_escape" => EscapeLiteral.escapeWorld img
  | "Parser::<'_>::literal_expr" => EscapeLiteral.commonWorld img
  | "<Alphabet as PartialEq>::eq" => Leaves.world Leaves.alphabetTag
  | "Parser::<'_>::parse_number" => Decimal.world img
  | "Parser::<'_>::parse_braced_quantifier" => Brace.syntaxWorld img 0
  | "Parser::<'_>::peek_n" => ClassParser.lookaheadWorld
  | "check_group_depth" => GroupDepth.world img
  | "validate_anchors" => AnchorReader.outerWorld img (fun _ => none)
  | "reject_nested_anchor" => AnchorReader.world img (fun _ => none)
  | "parse" => ParserOuter.parseWorld img 0 (fun _ _ => none)
  | "parse_inner" => ParserOuter.innerWorld img (fun _ => none) (fun _ => none)
  | "nfa::Builder::repeat" => BuilderRecRepeat.repeatWorld img (fun _ _ => none)
  | "nfa::Builder::build" => BuilderRec.recWorld img (fun _ _ => none)
  | "nfa::Builder::empty" | "nfa::Builder::state" | "nfa::Builder::epsilon" | "nfa::Builder::transition" =>
    BuilderLeaves.basicWorld img
  | "Nfa::from_expr" => BuilderEntry.world (fun _ _ => none)
  | "Nfa::matches" => NfaMatches.world ⟨none, fun ids _ => if ids.isEmpty then some [] else none, 0, fun _ => rfl⟩
  | "Nfa::step" => NfaStep.world defaults.cap.toNat (fun _ _ => none) (fun _ => none)
  | "Nfa::epsilon_closure::<Vec<usize>>" | "Nfa::epsilon_closure::<[usize; 1]>" =>
    NfaClosure.world defaults.cap.toNat []
  | "nfa_match_input" => matchWorkerWorld clock
  | "analysis::reconstruct::<SubsetKey>" | "analysis::reconstruct::<analysis::ProductKey>" => RelationReconstruct.world
  | "Nfa::outgoing_sets" => subsetPrimitives
  | "representative_chars::<&CharSet>" => representativePrimitives
  | "analysis::search_single" | "analysis::search_product" =>
    { FrontendErrors.services with tagNumber := fun tag => if tag = "Some" then 1 else 0 }
  | "alphabet_boundaries::<T>" => RelationAlphabet.world img (alphabetAddress clock)
  | "assumptions" => ReportAssumptions.world img a.assumptions
  | "base_report" => BaseReport.world img (nativeRuntime defaults) nativeOpaque
  | "analysis::classify_relation" => RelationClassifier.world
  | "validate_match_witness" => MatchValidatorService.strictWorld img clock.validationMs
  | "validate_empty_witness" | "validate_binary_witness" => RelationValidator.world img clock.validationMs
  | "CharSet::contains" | "CharSet::is_empty" => CharSets.world
  | "CharSet::singleton" | "CharSet::from_interval" => EscapeLiteral.ConstructorWorld.boxWorld img 1
  | "CharSet::ascii_word" => EscapeLiteral.ConstructorWorld.boxWorld img 4
  | "CharSet::ascii_space" => EscapeLiteral.ConstructorWorld.boxWorld img 2
  | "CharSet::from_u32_intervals" => EscapeLiteral.ConstructorWorld.normalWorld
  | "CharSet::union" => Union.world img
  | "CharSet::push_merged" => PushMerged.world
  | "CharSet::subtract" => Subtraction.world
  | "CharSet::intersect" => ClosedIntersectLibrary.world
  | _ =>
    if (ParserGroup.identify owner).isSome then groupWorld img owner else
      FrontendErrors.services

private def ctorCall (name : String) (args : List Val) (s : Store) : Option (Val × Store) :=
  if name = ClosedRegistry.ParseFit.indicesName then
    match args with
    | [.str text] => some (ClosedRegistry.ParseFit.indices text, s)
    | _ => none
  else if name = ClosedRegistry.ParseFit.collectName then
    ClosedRegistry.ParseFit.collectCharIndices args s
  else none

private def intervalCount (owner : String) : Option Nat :=
  match owner with
  | "CharSet::singleton" | "CharSet::from_interval" => some 1
  | "CharSet::ascii_word" => some 4
  | "CharSet::ascii_space" => some 2
  | _ => none

private def intervalAllocation (a : Allocation) (count : Nat) (name : String)
    (args : List Val) (s : Store) : Option (Val × Store) := do
  let slot := EscapeLiteral.ConstructorWorld.slot
  let ty := EscapeLiteral.ConstructorWorld.ty count
  if name = EscapeLiteral.ConstructorWorld.boxName count then
    let [] := args | none
    let .released := s slot | none
    return (.node "Box" [.boxPointer ty a.intervals slot []],
      s.set slot (EscapeLiteral.ConstructorWorld.backing count))
  else if name = EscapeLiteral.ConstructorWorld.vectorName count then
    let [.node "Box" [.boxPointer pointee address root []]] := args | none
    guard (pointee = ty ∧ address = a.intervals ∧ root = slot)
    let .node "[]" values ← sub (s root) [1, 0] | none
    guard (values.length = count ∧ values.all EscapeLiteral.ConstructorWorld.isInterval = true)
    return (.node "slice" values, s.set root .released)
  else none

private def reportTag (owner tag : String) : Option Nat :=
  if owner = "report_from_match_outcome" || owner = "report_from_empty_outcome" ||
      owner = "report_from_binary_outcome" then
    match tag with
    | "Found" | "Empty" => some 0
    | "Exhausted" | "Overlap" => some 1
    | "StateLimit" | "Includes" => some 2
    | "Timeout" | "Equivalent" => some 3
    | "Unsupported" | "Match" => some 4
    | _ => none
  else none

private def directTag (img : Array String) (a : Allocation) (clock : Clock) (owner tag : String) : Nat :=
  if owner = "nfa::Builder::build" then SizeRec.tagNumber tag
  else if owner = "<Verdict as PartialEq>::eq" then
    (MatchValidatorService.strictWorld img clock.validationMs).tagNumber tag
  else
    (reportTag owner tag).getD ((directModel img a clock owner).tagNumber tag)

private def directConst (img : Array String) (a : Allocation) (clock : Clock)
    (owner name : String) : Option Val :=
  (searchConst owner clock name).orElse fun _ =>
    ((directModel img a clock owner).const name).orElse fun _ =>
    match name with
    | "FrontendError::with_default_hint" => some ParserOuter.defaultFn
    | "ZeroSized: {closure@src/nfa.rs:92:35: 92:43}" => some (.node "AdjacentOrderCallback" [])
    | "ZeroSized: {closure@src/analysis.rs:1852:22: 1852:25}" => some (.node "WitnessClosure" [])
    | "ZeroSized: {closure@src/parser.rs:359:18: 359:31}" => some (.node "ZeroSized" [])
    | "char::methods::<impl char>::from_u32" => some (.node "Fn" [.str name])
    | "report::relation::IN_LANGUAGE" => some (.str "in_language")
    | "report::relation::IN_BOTH" => some (.str "in_both")
    | "report::relation::LEFT_ONLY" => some (.str "left_only")
    | "report::relation::RIGHT_ONLY" => some (.str "right_only")
    | "core::num::<impl u64>::MAX" => some (.nat (2^64 - 1))
    | "std::time::Duration::ZERO" => some (.nat 0)
    | _ => none

private def directCall (img : Array String) (a : Allocation) (clock : Clock)
    (owner name : String) (args : List Val) (s : Store) : Option (Val × Store) :=
  -- The typed drop at this place owns an Option<String>. It cannot free
  -- a caller Box. The evaluator retires the field in finishDrop.
  if owner = "FrontendError::with_hint::<&str>" ∧ name = "@drop" then
    match args with
    | [.ref 1 [4],_] => some (unit,s)
    | _ => none
  else if owner = "parse_inner" ∧ name = "@drop" then
    -- Both typed places hold owned aggregates. The drop terminator
    -- retires the place itself. No old debug log is published.
    match args with
    | [.ref 3 [],_] | [.ref 4 [],_] => some (unit,s)
    | _ => none
  else if owner = "parse" then
    -- Only the standard Result operations are available here. Map
    -- callbacks and the two parser children go through the selector.
    match name,args with
    | "<Result<(), FrontendError> as Try>::branch", [v] =>
        (ParserOuter.branch v).map (·,s)
    | "<Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual",
        [v@(.node "Err" [_])] => some (v,s)
    | _,_ => none
  else if name = "@drop" then
    if owner = "Nfa::epsilon_closure::<Vec<usize>>" || owner = "Nfa::epsilon_closure::<[usize; 1]>" then
      -- The closure retires its owned seed iterator and work stack.
      match args with
      | [.ref 6 [],_] | [.ref 8 [],_] => some (unit,s)
      | _ => none
    else scalarCall name args s
  else if name = "Instant::now" || name = "Instant::elapsed" || name = "Duration::as_millis" then
    clockCall clock owner name args s
  else
    (if owner = "Parser::<'_>::new" then ctorCall name args s
      else if searchOwner owner then searchAllocation clock owner name args s
      else
        (match intervalCount owner with
          | some count => intervalAllocation a count name args s
          | none => (directModel img a clock owner).call name args s)).orElse fun _ =>
    (clockCall clock owner name args s).orElse fun _ =>
    (scalarCall name args s).orElse fun _ =>
    (CharSets.world.call name args s).orElse fun _ =>
    (BuilderLeaves.basicWorld img).call name args s

/-- Contextually typed external E3 model. The root libraries are
projected from the canonical source world by the query-specific setup.
The selector independently owns all callback-bearing operation names. -/
def Primitive (img : Array String) (a : Allocation) (clock : Clock) : Services :=
  ⟨fun place tag => match place with | .direct owner => directTag img a clock owner tag | _ => 0,
      fun place name => match place with | .direct owner => directConst img a clock owner name | _ => none,
      fun place name args s =>
        match place with
        | .direct owner =>
          if ClosedRegistry.nested.outside name.val then directCall img a clock owner name.val args s else none
        | _ => none⟩

def RawModel (img : Array String) (a : Allocation) (clock : Clock) : Services :=
  RefusalFit.libraryWitness (Relocate.parserE3 img (Relocate.builderE3 (Primitive img a clock))) img a.assumptions false

def Model (img : Array String) (a : Allocation) (clock : Clock) : Services :=
  match clock with
  | .membership _ => RawModel img a clock
  | .relation _ _ => LiveRelation.validationServices (RawModel img a clock)

theorem raw_reports (pin img : Array String) (a : Allocation) (clock : Clock) (fuel : Nat)
    (ops : Option ClosedRegistry.OperandPlan) :
    RefusalFit.ReportE3 ⟨pin, img, fuel, RawModel img a clock, ops⟩ a.assumptions false :=
  RefusalFit.witness_laws pin img fuel (Relocate.parserE3 img (Relocate.builderE3 (Primitive img a clock))) ops a.assumptions false

theorem relation_reports (pin img : Array String) (a : Allocation)
    (receipts : RelationDispatch.CanonicalRelationReceipts) (validation fuel : Nat)
    (ops : Option ClosedRegistry.OperandPlan) :
    RefusalFit.ReportE3 ⟨pin, img, fuel, Model img a (.relation receipts validation), ops⟩
      a.assumptions false := by
  let raw := raw_reports pin img a (.relation receipts validation) fuel ops
  refine ⟨?_, raw.clone, ?_, raw.zero, ?_, ?_, raw.assumptionsAlign, raw.assumptionsSize,
    raw.assumptionsOutside, raw.assumptionsDrop⟩
  · intro owner text store site
    rcases site with rfl | rfl | rfl
    · exact raw.toOwned _ text store (.inl rfl)
    · exact raw.toOwned _ text store (.inr (.inl rfl))
    · exact raw.toOwned _ text store (.inr (.inr rfl))
  · intro owner store slot value site stored
    rcases site with rfl | rfl
    · exact raw.millis _ store slot value (.inl rfl) stored
    · exact raw.millis _ store slot value (.inr rfl) stored
  · intro owner store slot path value site stored
    rcases site with rfl | rfl
    · exact raw.drop _ store slot path value (.inl rfl) stored
    · exact raw.drop _ store slot path value (.inr rfl) stored
  · intro owner kind site
    rcases site with rfl | rfl
    · exact raw.messageTag _ kind (.inl rfl)
    · exact raw.messageTag _ kind (.inr rfl)


theorem builder_operations (pin img : Array String) (a : Allocation) (clock : Clock) (fuel : Nat)
    (ops : Option ClosedRegistry.OperandPlan) :
    Relocate.BuilderLibraryE3 ⟨pin, img, fuel, Model img a clock, ops⟩ := by
  let base := Relocate.builderE3 (Primitive img a clock)
  have raw := Relocate.builderE3_boundary pin img fuel ops (Primitive img a clock)
  have tags (id : Relocate.BuilderBody) :
      (Model img a clock).tag (.direct id.name) = base.tag (.direct id.name) := by
    cases clock <;> cases id <;> rfl
  have primitive (id : Relocate.BuilderBody) (op : Relocate.BuilderPrimitive) (args : List Val) (s : Store) :
      (Model img a clock).external (.direct id.name) ⟨op.name,op.listed⟩ args s =
        base.external (.direct id.name) ⟨op.name,op.listed⟩ args s := by
    cases clock <;> cases id <;> rfl
  refine ⟨fun id => (tags id).trans (raw.tag id),?_,?_⟩
  · cases clock <;> rfl
  · intro id op site args s
    exact (primitive id op args s).trans (raw.external id op site args s)

/-- Compare a library implementation with its operation contracts in
the checked direct contexts. The external name and packet are quantified
before any outcome of the public or child execution. -/
structure Satisfies (pin img : Array String) (a : Allocation) (clock : Clock) (svc : Services) : Prop where
  tag : ∀ owner tag, svc.tag (.direct owner) tag = (Model img a clock).tag (.direct owner) tag
  constant : ∀ owner name,
    svc.constant (.direct owner) name = (Model img a clock).constant (.direct owner) name
  operation : ∀ owner (n : {name // name ∈ ClosedRegistry.externalNames}) args s,
    ClosedRegistry.nested.outside n.val = true →
    (∃ body, ClosedImage.directBody pin img owner = some body ∧ n.val ∈ ValueMemory.callNames body.code) →
    svc.external (.direct owner) n args s = (Model img a clock).external (.direct owner) n args s

theorem satisfies_model (pin img : Array String) (a : Allocation) (clock : Clock) :
    Satisfies pin img a clock (Model img a clock) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

end RegexRel.OneReader.ReleaseTarget.LibraryE3
