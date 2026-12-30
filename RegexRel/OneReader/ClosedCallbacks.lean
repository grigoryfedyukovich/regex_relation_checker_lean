import RegexRel.OneReader.ClosedCallbackOption
import RegexRel.OneReader.ClosedCallbackFormat
import RegexRel.OneReader.ClosedCallbackExisting

/-! The two censuses use fixed callback dispatch. Each library name
selects its one rule, whose arguments and effects are read from the live
value store. No call-site table or per-input binding list is supplied. -/
namespace RegexRel.OneReader.ClosedCallbacks
open ValueMemory (Memory CallRegistry CallbackRegistry CallbackRequest CallbackFit)
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

inductive Rule where
  | combinator (kind : Combinator) (callback : String)
  | lazyIterator (kind : LazyIterator)
  | seedNext | any | collectChars | sort | cloneIntervals | sliceIntervals | intoString | alphabetArgument | format
  | collectMarks | allWindows | partitionPoint | chain | collectOutgoing
  | insertKey (hash equality : String)

def rules : List (String × Rule) :=
  (combinators.map (fun (name, kind, child) => (name, .combinator kind child))) ++
  (lazyRules.map (fun (name, kind) => (name, .lazyIterator kind))) ++
  [(seedNextName, .seedNext), (repAnyName, .any), (repCollectName, .collectChars), (sortName, .sort),
    (cloneIntervalsName, .cloneIntervals), (sliceIntervalsName, .sliceIntervals), (intoStringName, .intoString),
    (alphabetArgumentName, .alphabetArgument), (formatName, .format),
    (markCollectName, .collectMarks), (windowsAllName, .allWindows), (partitionPointName, .partitionPoint),
    (outgoingChainName, .chain), (outgoingCollectName, .collectOutgoing), (chainCollectName, .collectOutgoing),
    (subsetInsertName, .insertKey subsetHashName subsetEqName),
    (productInsertName, .insertKey productHashName productEqName)]

def rule (name : String) : Option Rule :=
  (rules.find? (fun entry => entry.1 == name)).map Prod.snd

def isName (name : String) : Bool := (rule name).isSome

theorem isName_iff {name : String} : isName name = true ↔ name ∈ rules.map Prod.fst := by
  simp only [isName, rule, Option.isSome_map, List.find?_isSome, beq_iff_eq, List.mem_map]

def matchOnly : List String :=
  [seedNextName, seedIntoName, cloneIntervalsName, intoStringName, alphabetArgumentName,
    "std::option::Option::<std::string::String>::map::<Witness, {closure@src/analysis.rs:1852:22: 1852:25}>"]

def relationOnly : List String :=
  [repCollectName, repFilterName, outgoingChainName, outgoingCollectName, chainCollectName,
    repAnyName, outgoingMapName, outgoingFlatMapName, subsetInsertName, productInsertName]

def isMatchName (name : String) : Bool := isName name && !relationOnly.contains name
def isRelationName (name : String) : Bool := isName name && !matchOnly.contains name

def callbackNames : List String :=
  ((combinators.map (fun rule => rule.2.2)) ++
    [anyClosureName, collectClosureName, intervalKeyName, intervalCloneName, alphabetFmtName, queryFmtName,
     markClosureName, orderClosureName, partitionClosureName, outgoingStateName, outgoingLabelName,
     subsetHashName, subsetEqName, productHashName, productEqName]).eraseDups

def isChildName (name : String) : Bool := callbackNames.contains name

def Rule.program (format : ScalarFormat) (id : Nat) (args : List Val) (s : Store) : Rule → Protocol
  | .combinator kind child =>
    match args with
    | [value, closure] => combinatorProgram id child kind s value closure
    | _ => .refuse
  | .lazyIterator kind => lazyProgram kind args s
  | .seedNext => Protocol.ofResult (ClosedCallbacks.seedNext s args)
  | .any => anyProgram id args s
  | .collectChars => representativeCollect id args s
  | .sort => sortProgram id args s
  | .cloneIntervals => cloneProgram id args s
  | .sliceIntervals => sliceIntervalsProgram id args s
  | .intoString => ClosedCallbacks.intoString args s
  | .alphabetArgument => ClosedCallbacks.alphabetArgument args s
  | .format => formatProgram format id args s
  | .collectMarks => markProgram id args s
  | .allWindows => windowsProgram id args s
  | .partitionPoint => partitionProgram id args s
  | .chain => chainProgram args s
  | .collectOutgoing => outgoingCollect id args s
  | .insertKey hash eq => hashSetProgram id hash eq args s

def program (format : ScalarFormat) (id : Nat) (name : String) (args : List Val) (s : Store) : Protocol :=
  match rule name with
  | none => .refuse
  | some entry => (entry.program format id args s).scope id isChildName

def dispatch (format : ScalarFormat) (id : Nat) (invoke : Invoke)
    (name : String) (args : List Val) (s : Store) : Option (Val × Store × List (CallbackRequest Store)) :=
  (program format id name args s).run (fun _ => invoke)

theorem program_requests {format id invoke name args s out t requests}
    (ran : (program format id name args s).run invoke = some (out,t,requests)) :
    ∀ q ∈ requests, q.context = id ∧ isChildName q.name = true := by
  unfold program at ran
  split at ran
  · simp [Protocol.run] at ran
  · exact Protocol.scope_requests ran

theorem dispatch_requests {format id invoke name args s out t requests}
    (ran : dispatch format id invoke name args s = some (out,t,requests)) :
    ∀ q ∈ requests, q.context = id ∧ isChildName q.name = true ∧
      invoke q.name q.args q.before = some (q.result,q.after) := by
  intro q inside
  have known := program_requests ran q inside
  have receipt := Protocol.run_receipt (fun _ => invoke) (program format id name args s) ran
  exact ⟨known.1,known.2,receipt.2 q inside⟩

theorem program_run_same_context {format id invoke name args s out t requests}
    (ran : dispatch format id (invoke id) name args s = some (out,t,requests)) :
    (program format id name args s).run invoke = some (out,t,requests) :=
  Protocol.run_replay ran (fun _ inside => by rw [(program_requests ran _ inside).1])

theorem program_dispatch {format id invoke name args s out t requests}
    (ran : (program format id name args s).run invoke = some (out,t,requests)) :
    dispatch format id (invoke id) name args s = some (out,t,requests) :=
  Protocol.run_replay ran (fun _ inside => by rw [(program_requests ran _ inside).1])

theorem dispatch_answer {format id invoke name args s} :
    (dispatch format id (invoke id) name args s).map (fun (out,t,_) => (out,t)) =
      (program format id name args s).answer invoke := by
  cases ran : (program format id name args s).run invoke with
  | none =>
    cases dispatched : dispatch format id (invoke id) name args s with
    | none => simp [Protocol.answer, ran]
    | some packet =>
      rcases packet with ⟨out,t,requests⟩
      cases (ran.symm.trans (program_run_same_context dispatched))
  | some packet =>
    rcases packet with ⟨out,t,requests⟩
    rw [program_dispatch ran, Protocol.answer, ran]

def registry {State Ref : Type} (m : Memory State Ref) (format : ScalarFormat)
    (enabled : Nat → String → Bool) : CallbackRegistry State :=
  protocolRegistry m enabled (program format)

theorem inventory :
    rules.length = 37 ∧ (rules.map Prod.fst).Nodup ∧
      ((rules.filter fun rule => isMatchName rule.1).length = 27) ∧
      ((rules.filter fun rule => isRelationName rule.1).length = 31) := by decide

theorem wrapperChildDisjoint :
    (rules.map Prod.fst).all (fun name => !isChildName name) = true := by decide

theorem child_not_wrapper {name : String} (known : isChildName name = true) : isName name = false := by
  apply Bool.eq_false_iff.mpr
  intro named
  have disjoint := List.all_eq_true.mp wrapperChildDisjoint name (isName_iff.mp named)
  simp [known] at disjoint

end RegexRel.OneReader.ClosedCallbacks
