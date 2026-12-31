import RegexRel.OneReader.NfaClosureCode

/-! Execute epsilon closure with bounded Vec push and typed iterator services.
The collect service executes the separate first-party callback for each bit. -/
namespace RegexRel.OneReader.NfaClosure

open RustNfaArena (Nfa State)
open RustNfaClosure (Worklist)
open NfaMatches (encoded decodeSubset)
open NfaStep (packedMarks)

def someValue (v : Val) : Val := .node "Some" [v]
def noneValue : Val := .node "None" []

def callbackWorld : World where
  tagNumber _ := 0
  const _ := none
  call name args s := match name, args with
    | "core::bool::<impl bool>::then_some::<usize>", [.bool b, .nat i] =>
      some (if b then someValue (.nat i) else noneValue, s)
    | _, _ => none

def runCallback (code : List Code) (s : Store) (i : Nat) (b : Bool) : Option Val :=
  (run callbackWorld code 2 0 (s.set 2 (.node "" [.nat i, .bool b]))).map fun t => t 0

theorem callback_exact (s : Store) (i : Nat) (b : Bool) :
    runCallback callbackCode s i b = some (if b then someValue (.nat i) else noneValue) := by
  cases b <;> rfl

private def collectWith (code : List Code) (s : Store) (i : Nat) : List Bool → Option (List Nat)
  | [] => some []
  | b :: bs => do
    let value ← runCallback code s i b
    let rest ← collectWith code s (i + 1) bs
    match value with
    | .node "Some" [.nat j] => some (j :: rest)
    | .node "None" [] => some rest
    | _ => none

private theorem collectWith_exact (s : Store) (i : Nat) (marks : List Bool) :
    collectWith callbackCode s i marks = some (RustNfaSubset.enumerateFrom i marks) := by
  induction marks generalizing i with
  | nil => rfl
  | cons b _ ih => cases b <;> simp [collectWith, callback_exact, RustNfaSubset.enumerateFrom, ih,
      someValue, noneValue]

def packedRow (row : State) : Val := .node "State" [encoded row.epsilon]
def packedRows (g : Nfa) : Val := .node "slice" (g.states.map packedRow)
def packedGraph (g : Nfa) : Val := .node "Nfa" [packedRows g]
def packedStack (w : Worklist) : Val := encoded w.pending.reverse
def graphRef : Val := .ref 47 []
def seedIter (ids : List Nat) : Val := .node "SeedIter" [encoded ids]
def edgesIter (r : Nat) (path : List Nat) (atIndex remaining : Nat) : Val :=
  .node "EdgesIter" [.ref r path, .nat atIndex, .nat remaining]
def collected (capture : String) : Val := .node capture []
def unitValue : Val := .node "()" []

def releases (s : Store) : List Val :=
  match s 48 with
  | .node "ClosureReleases" xs => xs
  | _ => []

def record (s : Store) (old : Val) : Store :=
  s.set 48 (.node "ClosureReleases" (releases s ++ [old]))

def slice (s : Store) (v : Val) : Option (Nat × List Nat × List Val) := do
  let .ref r path := v | none
  let .node "slice" data ← sub (s r) path | none
  return (r, path, data)

def indexRef (s : Store) (v : Val) (i : Nat) : Option (Val × Store) := do
  let (r, path, data) ← slice s v
  let _ ← data[i]?
  return (.ref r (path ++ [i]), s)

def decodeSeedPacket : Val → Option (List Nat)
  | .node "[]" [.nat id] => some [id]
  | v => decodeSubset v

@[simp] theorem decodeSeedPacket_encoded (ids : List Nat) : decodeSeedPacket (encoded ids) = some ids :=
  NfaMatches.decode_encoded ids

def intoSeeds (s : Store) (v : Val) : Option (Val × Store) := do
  let ids ← decodeSeedPacket v
  return (seedIter ids, s)

def nextSeed (s : Store) (v : Val) : Option (Val × Store) := do
  let .ref slot [] := v | none
  let .node "SeedIter" [data] := s slot | none
  let ids ← decodeSubset data
  match ids with
  | [] => some (noneValue, s)
  | id :: rest => some (someValue (.nat id), s.set slot (seedIter rest))

def intoEdges (s : Store) (v : Val) : Option (Val × Store) := do
  let (r, p, data) ← slice s v
  return (edgesIter r p 0 data.length, s)

def nextEdge (s : Store) (v : Val) : Option (Val × Store) := do
  let .ref slot [] := v | none
  let .node "EdgesIter" [.ref r path, .nat atIndex, .nat remaining] := s slot | none
  match remaining with
  | 0 => some (noneValue, s)
  | n + 1 => some (someValue (.ref r (path ++ [atIndex])), s.set slot (edgesIter r path (atIndex + 1) n))

def push (slots : Nat) (s : Store) (id : Nat) : Option (Val × Store) := do
  let stack ← decodeSubset (s 6)
  if stack.length < slots then some (unitValue, s.set 6 (encoded (stack ++ [id]))) else none

theorem push_denied (slots id : Nat) (s : Store) (work : Worklist)
    (held : s 6 = packedStack work) (full : slots ≤ work.pending.length) :
    push slots s id = none := by
  simp [push, held, packedStack, Nat.not_lt_of_ge full]

def pop (s : Store) : Option (Val × Store) := do
  let stack ← decodeSubset (s 6)
  match stack.reverse with
  | [] => some (noneValue, s)
  | id :: rest => some (someValue (.nat id), s.set 6 (encoded rest.reverse))

def decodeBit : Val → Option Bool
  | .bool b => some b
  | _ => none

private theorem decode_marks (marks : List Bool) : (marks.map Val.bool).mapM decodeBit = some marks := by
  induction marks with
  | nil => rfl
  | cons _ _ ih => simp [List.mapM_cons, decodeBit, ih]

def collect (code : List Code) (s : Store) (data : List Val) : Option (Val × Store) := do
  let marks ← data.mapM decodeBit
  let ids ← collectWith code s 0 marks
  return (encoded ids, s)

theorem collect_marks (s : Store) (marks : List Bool) :
    collect callbackCode s (marks.map Val.bool) =
      some (encoded (RustNfaSubset.enumerateMarks marks), s) := by
  simp only [collect, decode_marks, Option.bind_eq_bind, Option.bind_some, collectWith_exact,
    RustNfaSubset.enumerateMarks]
  rfl

def world (slots : Nat) (callback : List Code) : World where
  tagNumber t := if t = "Some" then 1 else 0
  const c := if c = closureConst then some (collected "closure") else none
  call name args s :=
    match name, args with
    | "Vec::<State>::len", [v] => (slice s v).map fun (_,_,data) => (.nat data.length, s)
    | "std::vec::from_elem::<bool>", [.bool b, .nat n] => some (packedMarks (List.replicate n b), s)
    | "Vec::<usize>::new", [] => some (encoded [], s)
    | "<I as IntoIterator>::into_iter", [v] => intoSeeds s v
    | "<<I as IntoIterator>::IntoIter as Iterator>::next", [v] => nextSeed s v
    | "<&Vec<usize> as IntoIterator>::into_iter", [v] => intoEdges s v
    | "<std::slice::Iter<'_, usize> as Iterator>::next", [v] => nextEdge s v
    | "<Vec<State> as std::ops::Index<usize>>::index", [v, .nat i]
    | "<Vec<bool> as std::ops::Index<usize>>::index", [v, .nat i]
    | "<Vec<bool> as IndexMut<usize>>::index_mut", [v, .nat i] => indexRef s v i
    | "Vec::<usize>::push", [.ref 6 [], .nat id] => push slots s id
    | "Vec::<usize>::pop", [.ref 6 []] => pop s
    | "<Vec<bool> as IntoIterator>::into_iter", [.node "slice" data] => some (.node "MarksIter" data, s)
    | "<std::vec::IntoIter<bool> as Iterator>::enumerate", [.node "MarksIter" data] => some (.node "EnumeratedMarks" data, s)
    | "<Enumerate<std::vec::IntoIter<bool>> as Iterator>::filter_map::<usize, {closure@src/nfa.rs:141:25: 141:44}>",
      [.node "EnumeratedMarks" data, .node "closure" []] => some (.node "FilterMarks" data, s)
    | "<FilterMap<Enumerate<std::vec::IntoIter<bool>>, {closure@src/nfa.rs:141:25: 141:44}> as Iterator>::collect::<Vec<usize>>",
      [.node "FilterMarks" data] => collect callback s data
    | "@drop", [.ref 8 [], old] | "@drop", [.ref 6 [], old] => some (unitValue, record s old)
    | _, _ => none

def entered (g : Nfa) (seeds : List Nat) (s : Store) : Store :=
  ((s.set 47 (packedGraph g)).set 1 graphRef).set 2 (encoded seeds)

def output (s : Store) : Val × Val × Val × List Val := (s 0, s 8, s 6, releases s)

def runChecked (image : Array String) (g : Nfa) (slots : Nat) (seeds : List Nat) (s : Store)
    (fuel : Nat) : Option (Val × Val × Val × List Val) :=
  if check image then do
    let c ← compile capture.text
    let callback ← compile callbackCapture.text
    (run (world slots callback) c fuel 0 (entered g seeds s)).map output
  else none

theorem runChecked_eq {image : Array String} (ok : check image = true) (g : Nfa) (slots : Nat)
    (seeds : List Nat) (s : Store) (fuel : Nat) :
    runChecked image g slots seeds s fuel =
      (run (world slots callbackCode) code fuel 0 (entered g seeds s)).map output := by
  have proved := ok
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at proved
  simp [runChecked, ok, proved.1.2, proved.2]

end RegexRel.OneReader.NfaClosure
