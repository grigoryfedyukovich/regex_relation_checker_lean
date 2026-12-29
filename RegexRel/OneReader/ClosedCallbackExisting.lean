import RegexRel.OneReader.ClosedCallbackIterator

namespace RegexRel.OneReader.ClosedCallbacks

def markCollectName :=
  "<FilterMap<Enumerate<std::vec::IntoIter<bool>>, {closure@src/nfa.rs:141:25: 141:44}> as Iterator>::collect::<Vec<usize>>"
def windowsAllName := "<Windows<'_, usize> as Iterator>::all::<{closure@src/nfa.rs:92:35: 92:43}>"
def partitionPointName := "core::slice::<impl [Interval]>::partition_point::<{closure@src/charset.rs:104:30: 104:40}>"
def outgoingFlatMapType :=
  "FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}>"
def outgoingChainName := "<" ++ outgoingFlatMapType ++ " as Iterator>::chain::<" ++ outgoingFlatMapType ++ ">"
def outgoingCollectName := "<" ++ outgoingFlatMapType ++ " as Iterator>::collect::<Vec<&CharSet>>"
def chainCollectName :=
  "<std::iter::Chain<" ++ outgoingFlatMapType ++ ", " ++ outgoingFlatMapType ++ "> as Iterator>::collect::<Vec<&CharSet>>"
def subsetInsertName := "HashSet::<SubsetKey>::insert"
def productInsertName := "HashSet::<analysis::ProductKey>::insert"

def markClosureName := "nfa::<impl at src/nfa.rs:29:1: 29:9>::epsilon_closure::{closure#0}"
def orderClosureName := "nfa::<impl at src/nfa.rs:29:1: 29:9>::is_accepting::{closure#0}"
def partitionClosureName := "charset::<impl at src/charset.rs:26:1: 26:13>::contains::{closure#0}"
def outgoingStateName := "nfa::<impl at src/nfa.rs:29:1: 29:9>::outgoing_sets::{closure#0}"
def outgoingLabelName := "nfa::<impl at src/nfa.rs:29:1: 29:9>::outgoing_sets::{closure#0}::{closure#0}"
def subsetHashName := "<SubsetKey as Hash>::hash"
def subsetEqName := "<SubsetKey as PartialEq>::eq"
def productHashName := "<analysis::ProductKey as Hash>::hash"
def productEqName := "<analysis::ProductKey as PartialEq>::eq"

def closureMarks (id : Nat) (index : Nat) : List Val → List Val → Store → Protocol
  | [], acc, s => .returnValue (.node "slice" acc.reverse) s
  | .bool value :: tail, acc, s =>
    .request id markClosureName [.nat index,.bool value] s fun v t =>
      match v with
      | .node "Some" [v@(.nat _)] => closureMarks id (index+1) tail (v::acc) t
      | .node "None" [] => closureMarks id (index+1) tail acc t
      | _ => .refuse
  | _ :: _, _, _ => .refuse

def markProgram (id : Nat) (args : List Val) (s : Store) : Protocol :=
  match args with
  | [.node "FilterMarks" xs] => closureMarks id 0 xs [] s
  | _ => .refuse

def checkWindows (id : Nat) : List Val → Store → Protocol
  | .nat a :: tail@(.nat b :: _), s =>
    .request id orderClosureName [.nat a,.nat b] s fun v t =>
      match v with
      | .bool true => checkWindows id tail t
      | .bool false => .returnValue (.bool false) t
      | _ => .refuse
  | [], s | [.nat _], s => .returnValue (.bool true) s
  | _, _ => .refuse

def windowsProgram (id : Nat) (args : List Val) (s : Store) : Protocol :=
  match args with
  | [iterator,.node "AdjacentOrderCallback" []] =>
    match readRef s iterator with
    | some (.node "Windows" [.node "slice" xs]) => checkWindows id xs s
    | _ => .refuse
  | _ => .refuse

/-- The normalized interpreter scans the ordered prefix through the first
false answer. The specialized partition receipt also permits physical
binary-search schedules that establish the same boundary. -/
def partitionPrefix (id scalar : Nat) (index : Nat) : List Val → Store → Protocol
  | [], s => .returnValue (.nat index) s
  | .node "Interval" [.nat lo,.nat hi] :: tail, s =>
    .request id partitionClosureName [.nat lo,.nat hi,.nat scalar] s fun result after =>
      match result with
      | .bool true => partitionPrefix id scalar (index+1) tail after
      | .bool false => .returnValue (.nat index) after
      | _ => .refuse
  | _, _ => .refuse

def partitionProgram (id : Nat) (args : List Val) (s : Store) : Protocol :=
  match args with
  | [slice,.node "{closure@src/charset.rs:104:30: 104:40}" [point]] =>
    match readRef s slice, readRef s point with
    | some (.node "slice" xs), some (.nat scalar) => partitionPrefix id scalar 0 xs s
    | _, _ => .refuse
  | _ => .refuse

def hashCompare (id : Nat) (equal : String) (ref key : Val) (table : List Val) :
    List Val → Store → Protocol
  | [], s => Protocol.ofResult ((writeRef s ref (.node "HashSet" (table ++ [key]))).map (.bool true,·))
  | head :: rest, s =>
    .request id equal [key,head] s fun result after =>
      match result with
      | .bool true => .returnValue (.bool false) after
      | .bool false => hashCompare id equal ref key table rest after
      | _ => .refuse

/-- The logical table probes its existing keys in order until equality
succeeds. This full candidate list satisfies the existing candidate-cover
contract. The physical hash implementation and growth stay in E3. -/
def hashSetProgram (id : Nat) (hash equal : String) (args : List Val) (s : Store) : Protocol :=
  match args with
  | [ref,key] =>
    match readRef s ref with
    | some (.node "HashSet" table) =>
      .request id hash [key] s fun fields after =>
        match fields with
        | .node "HashInput" _ => hashCompare id equal ref key table table after
        | _ => .refuse
    | _ => .refuse
  | _ => .refuse

def chainProgram (args : List Val) (s : Store) : Protocol :=
  match args with
  | [left,right] => .returnValue (.node "Chain" [left,right]) s
  | _ => .refuse

def outgoingInputs (s : Store) (plan : Val) : Option (List (Val × Val)) := do
  let (g, subset) ←
    match plan with
    | .node "DeferredOutgoing" [g,subset] => some (g,subset)
    | .node "FlatMap" [.node "Iter" [subset],.node "{closure@src/nfa.rs:99:32: 99:47}" [g]] => some (g,subset)
    | _ => none
  let nfa ← readRef s g
  let .node "slice" ids ← readRef s subset | none
  return ids.map (nfa,·)

/-- A callback can return a normalized reference in its private frame.
Resolve that reference against the exact transition packet with which
the checked label callback was called. -/
def outgoingLabels (id : Nat) (thenStates : List Val → Store → Protocol) :
    List Val → List Val → Store → Protocol
  | [], acc, s => thenStates acc s
  | transition :: rest, acc, s =>
    .request id outgoingLabelName [transition] s fun value after =>
      match value with
      | .ref 10 path =>
        match sub transition path with
        | some label => outgoingLabels id thenStates rest (label::acc) after
        | none => .refuse
      | _ => .refuse

def outgoingStates (id : Nat) : List (Val × Val) → List Val → Store → Protocol
  | [], acc, s => .returnValue (.node "slice" acc.reverse) s
  | (graph, key@(.nat _)) :: rest, acc, s =>
    .request id outgoingStateName [graph,key] s fun plan after =>
      match plan with
      | .node "Map" [.node "Iter" [.ref 20 path],.node "LabelClosure" []] =>
        match sub graph path with
        | some (.node "slice" transitions) => outgoingLabels id (outgoingStates id rest) transitions acc after
        | _ => .refuse
      | _ => .refuse
  | _, _, _ => .refuse

def outgoingCollect (id : Nat) (args : List Val) (s : Store) : Protocol :=
  let pending := match args with
    | [.node "Chain" [a,b]] => do return (← outgoingInputs s a) ++ (← outgoingInputs s b)
    | [v] => outgoingInputs s v
    | _ => none
  match pending with
  | some inputs => outgoingStates id inputs [] s
  | none => .refuse

end RegexRel.OneReader.ClosedCallbacks
