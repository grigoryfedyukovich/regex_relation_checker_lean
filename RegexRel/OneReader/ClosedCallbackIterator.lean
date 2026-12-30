import RegexRel.OneReader.ClosedCallbackProtocol

namespace RegexRel.OneReader.ClosedCallbacks

def readRef (s : Store) : Val → Option Val
  | .ref root path => sub (s root) path
  | _ => none

def writeRef (s : Store) (r value : Val) : Option Store := do
  let .ref root path := r | none
  let next ← put value (s root) path
  return s.set root next

def someVal (v : Val) : Val := .node "Some" [v]
def noneVal : Val := .node "None" []
def unitVal : Val := .node "()" []

def seedNextName := "<<I as IntoIterator>::IntoIter as Iterator>::next"
def seedIntoName := "<I as IntoIterator>::into_iter"
def markFilterName :=
  "<Enumerate<std::vec::IntoIter<bool>> as Iterator>::filter_map::<usize, {closure@src/nfa.rs:141:25: 141:44}>"
def repFilterName :=
  "<FilterMap<std::vec::IntoIter<u32>, fn(u32) -> std::option::Option<char> {char::methods::<impl char>::from_u32}> as Iterator>::filter::<{closure@src/charset.rs:316:17: 316:21}>"
def repCollectName :=
  "<Filter<FilterMap<std::vec::IntoIter<u32>, fn(u32) -> std::option::Option<char> {char::methods::<impl char>::from_u32}>, {closure@src/charset.rs:316:17: 316:21}> as Iterator>::collect::<Vec<char>>"
def repAnyName := "<std::slice::Iter<'_, T> as Iterator>::any::<{closure@src/charset.rs:316:38: 316:43}>"
def outgoingMapName := "<std::slice::Iter<'_, Transition> as Iterator>::map::<&CharSet, {closure@src/nfa.rs:103:22: 103:34}>"
def outgoingFlatMapName :=
  "<std::slice::Iter<'_, usize> as Iterator>::flat_map::<std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}>"
def sortName :=
  "std::slice::<impl [Interval]>::sort_by_key::<(u32, u32), {closure@src/charset.rs:54:31: 54:41}>"
def cloneIntervalsName := "<Vec<Interval> as Clone>::clone"
def sliceIntervalsName := "std::slice::<impl [Interval]>::to_vec"

def anyClosureName := "representative_chars::{closure#0}::{closure#0}"
def collectClosureName := "representative_chars::{closure#0}"
def intervalKeyName := "charset::<impl at src/charset.rs:26:1: 26:13>::from_u32_intervals::{closure#0}"
def intervalCloneName := "charset::<impl at src/charset.rs:4:10: 4:15>::clone"

def repClosureToken := "{closure@src/charset.rs:316:17: 316:21}"
def repCharToken := "{closure@src/charset.rs:316:38: 316:43}"

inductive LazyIterator where
  | seeds | markFilter | repFilter | outgoingMap | outgoingFlatMap

def lazyRules : List (String × LazyIterator) :=
  [(seedIntoName, .seeds), (markFilterName, .markFilter), (repFilterName, .repFilter),
    (outgoingMapName, .outgoingMap), (outgoingFlatMapName, .outgoingFlatMap)]

def lazyValue (kind : LazyIterator) (args : List Val) : Option Val :=
  match kind, args with
  | .seeds, [.node "slice" xs] => some (.node "SeedIter" [.node "slice" xs])
  | .markFilter, [.node "EnumeratedMarks" xs, .node "closure" []] => some (.node "FilterMarks" xs)
  | .repFilter, [.node "FilterMapChar" xs, .node tag [capture]] =>
      if tag = repClosureToken then some (.node "FilterChar" [.node "FilterMapChar" xs,capture]) else none
  | .outgoingMap, [iterator, closure] => some (.node "Map" [iterator,closure])
  | .outgoingFlatMap, [iterator, closure] => some (.node "FlatMap" [iterator,closure])
  | _, _ => none

def lazyProgram (kind : LazyIterator) (args : List Val) (s : Store) : Protocol :=
  Protocol.ofResult ((lazyValue kind args).map (·,s))

theorem lazyProgram_requests {kind args s invoke out t requests}
    (ran : (lazyProgram kind args s).run invoke = some (out,t,requests)) :
    requests = [] ∧ t = s := by
  cases h : lazyValue kind args with
  | none => simp [lazyProgram, Protocol.ofResult, Protocol.run, h] at ran
  | some v =>
    simp [lazyProgram, Protocol.ofResult, Protocol.run, h] at ran
    exact ⟨ran.2.2, ran.2.1.symm⟩

def seedNext (s : Store) (args : List Val) : Option (Val × Store) := do
  let [iter] := args | none
  let .node "SeedIter" [.node "slice" seeds] ← readRef s iter | none
  match seeds with
  | [] => return (noneVal,s)
  | .nat i :: tail =>
    let after ← writeRef s iter (.node "SeedIter" [.node "slice" tail])
    return (someVal (.nat i),after)
  | _ => none

/-- Scan the actual iterator suffix. A true answer returns immediately
and advances precisely through the element that supplied it. -/
def anyWalk (id : Nat) (iterator : Val) (root : Nat) (path : List Nat) (closure : Val)
    (index : Nat) : Nat → Store → Protocol
  | 0, s => .returnValue (.bool false) s
  | remaining + 1, s =>
    let updated := .node "SliceIter" [.ref root path,.nat (index+1)]
    match writeRef s iterator updated with
    | none => .refuse
    | some cursor =>
      .request id anyClosureName [closure,.ref root (path ++ [index])] cursor fun v t =>
        match v with
        | .bool true => .returnValue (.bool true) t
        | .bool false => anyWalk id iterator root path closure (index+1) remaining t
        | _ => .refuse

def anyProgram (id : Nat) (args : List Val) (s : Store) : Protocol :=
  match args with
  | [iterator,closure@(.node tag [_])] =>
      if tag = repCharToken then
        match readRef s iterator with
        | some (.node "SliceIter" [r@(.ref root path),.nat index]) =>
          match readRef s r with
          | some (.node "slice" values) =>
            if index ≤ values.length then anyWalk id iterator root path closure index (values.length-index) s
            else .refuse
          | _ => .refuse
        | _ => .refuse
      else .refuse
  | _ => .refuse

def unicodeScalar (n : Nat) : Bool :=
  decide (n ≤ 0x10FFFF ∧ (n < 0xD800 ∨ 0xDFFF < n))

/-- `char::from_u32` rejects non-scalars before the first-party filter
is consulted. Accepted characters retain their original input order. -/
def collectChars (id : Nat) (capture : Val) : List Val → List Val → Store → Protocol
  | [], acc, s => .returnValue (.node "Vec" acc.reverse) s
  | .nat n :: tail, acc, s =>
    if unicodeScalar n then
      let c := Val.char (Char.ofNat n)
      let closure := Val.node repClosureToken [capture]
      .request id collectClosureName [closure,c] s fun v t =>
        match v with
        | .bool keep => collectChars id capture tail (if keep then c :: acc else acc) t
        | _ => .refuse
    else collectChars id capture tail acc s
  | _ :: _, _, _ => .refuse

def representativeCollect (id : Nat) (args : List Val) (s : Store) : Protocol :=
  match args with
  | [.node "FilterChar" [.node "FilterMapChar" values,capture]] => collectChars id capture values [] s
  | _ => .refuse

def keyLE (left right : Nat × Nat) : Bool :=
  decide (left.1 < right.1 ∨ left.1 = right.1 ∧ left.2 ≤ right.2)

/-- Evaluate the keys on the original slice in input order, then perform
a stable sort on the returned keys. This is the normalized value-level
schedule for exposing first-party key results. -/
def sortKeys (id : Nat) (root : Nat) (path : List Nat) (closure : Val) (index : Nat) :
    List Val → List ((Nat × Nat) × Val) → Store → Protocol
  | [], acc, s =>
    let sorted := acc.reverse.mergeSort (fun a b => keyLE a.1 b.1)
    Protocol.ofResult ((writeRef s (.ref root path) (.node "slice" (sorted.map Prod.snd))).map (unitVal,·))
  | x :: xs, acc, s =>
    .request id intervalKeyName [closure,.ref root (path ++ [index])] s fun key t =>
      match key with
      | .node "" [.nat lo,.nat hi] => sortKeys id root path closure (index+1) xs (((lo,hi),x)::acc) t
      | _ => .refuse

def sortProgram (id : Nat) (args : List Val) (s : Store) : Protocol :=
  match args with
  | [r@(.ref root path), closure] =>
    match readRef s r with
    | some (.node "slice" values) => sortKeys id root path closure 0 values [] s
    | _ => .refuse
  | _ => .refuse

def cloneWalk (id root : Nat) (path : List Nat) (index : Nat) : Nat → List Val → Store → Protocol
  | 0, acc, s => .returnValue (.node "slice" acc.reverse) s
  | remaining + 1, acc, s =>
    .request id intervalCloneName [.ref root (path ++ [index])] s fun v t =>
      cloneWalk id root path (index+1) remaining (v::acc) t

def cloneProgram (id : Nat) (args : List Val) (s : Store) : Protocol :=
  match args with
  | [r@(.ref root path)] =>
    match readRef s r with
    | some (.node "slice" values) => cloneWalk id root path 0 values.length [] s
    | _ => .refuse
  | _ => .refuse

def sliceIntervalsProgram (id : Nat) (args : List Val) (s : Store) : Protocol :=
  match args with
  | [r@(.ref root path)] =>
    match readRef s r with
    | some (.node "[]" values) => cloneWalk id root path 0 values.length [] s
    | _ => .refuse
  | _ => .refuse

end RegexRel.OneReader.ClosedCallbacks
