import RegexRel.OneReader.RelationSearchStorageWorld
import RegexRel.OneReader.RelationOutgoingCollect
import RegexRel.OneReader.RelationSearchCapture
import RegexRel.OneReader.RelationValidatorWorld
import RegexRel.OneReader.RelationStopped

/-! One common actual service world for both pinned relation BFS bodies.
The representative call is deliberately a named gap until its own
checked code is linked. Clock input, Box receipt, and collection effects
are E3 value-level services; this is not an allocator/byte-memory proof. -/
namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key)
open RustNfaArena
open RelationSearchCapture (Kind)
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

def kind : Query → Kind
  | .single _ => .single
  | .product _ _ _ => .product

def cursorSlot : Nat := 500
def clockSlot : Nat := 501
def dropSlot : Nat := 502
def clockCursor (s : Store) : Option Nat :=
  match s cursorSlot with | .nat n => some n | _ => none
def events (s : Store) (slot : Nat) (tag : String) : Option (List Val) :=
  match s slot with | .node t xs => if t = tag then some xs else none | _ => none

structure Services where
  now : Nat → Nat
  box : Option BoxReceipt
  reconstructFuel : Nat
  representatives : List Val → Option (List Char)

def consumeClock (svc : Services) (s : Store) (started : Option Nat) : Option (Nat × Store) := do
  let i ← clockCursor s
  let log ← events s clockSlot "Clock"
  let current := svc.now i
  let elapsed ← match started with
    | none => some current
    | some old => if old ≤ current then some (current-old) else none
  let event := match started with
    | none => .node "Now" [.nat current]
    | some old => .node "Elapsed" [.nat old,.nat current,.nat elapsed]
  let t := (s.set cursorSlot (.nat (i+1))).set clockSlot (.node "Clock" (log ++ [event]))
  return (elapsed,t)

def dropCall (s : Store) (r v : Val) : Option (Val × Store) := do
  let log ← events s dropSlot "Drops"
  return (unit,s.set dropSlot (.node "Drops" (log ++ [.node "Drop" [r,v]])))

/-- Keep the borrowed iterator and the graph captured in its closure in
the same representation as the installed flat_map callback. -/
def lazyPlan (r k : Val) : Val :=
  .node "FlatMap" [.node "Iter" [k],.node RelationOutgoing.closureName [r]]

/-- Execute the original outgoing_sets before its lazy iterator is
collected. Preserve the caller reference paths while deferred. -/
def outgoingPlan (img : Array String) (s : Store) (r k : Val) : Option Val := do
  let g ← graph s r
  let is ← ids s k
  let plan ← RelationOutgoing.outer.invoke img RelationOutgoing.world (RelationOutgoing.base g is)
  guard (plan == RelationOutgoing.outerPlan)
  return RelationSearch.lazyPlan r k

def collectOne (img : Array String) (s : Store) : Val → Option (List Val)
  | .node "FlatMap" [.node "Iter" [k],.node "{closure@src/nfa.rs:99:32: 99:47}" [r]] => do
    let g ← graph s r
    let is ← ids s k
    RelationOutgoing.pullAll img g is
  | _ => none

def collectPlan (img : Array String) (s : Store) : Val → Option (List Val)
  | .node "Chain" [a,b] => do
    let x ← collectOne img s a
    let y ← collectOne img s b
    return x ++ y
  | v => collectOne img s v

def flatMapType : String :=
  "FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}>"
def chainName := "<" ++ flatMapType ++ " as Iterator>::chain::<" ++ flatMapType ++ ">"
def collectFlatName := "<" ++ flatMapType ++ " as Iterator>::collect::<Vec<&CharSet>>"
def collectChainName := "<std::iter::Chain<" ++ flatMapType ++ ", " ++ flatMapType ++ "> as Iterator>::collect::<Vec<&CharSet>>"

def world (img : Array String) (q : Query) (svc : Services) : World where
  tagNumber t := if t = "Some" then 1 else 0
  const n :=
    if n = layoutName (pointee q) "ALIGN" then svc.box.map (fun b => .nat b.alignment)
    else if n = layoutName (pointee q) "SIZE" then svc.box.map (fun b => .nat b.size)
    else if n = "report::relation::IN_LANGUAGE" then some (.str "in_language") else none
  call name args s :=
    let key := keyType q
    let node := nodeType q
    match name,args with
    | "Instant::now",[] => do
      let (n,t) ← consumeClock svc s none
      return (.nat n,t)
    | "Duration::from_millis",[.nat ms] => some (.nat (ms*1000000),s)
    | "Instant::elapsed",[r] => do
      let .nat old ← deref s r | none
      let (ns,t) ← consumeClock svc s (some old)
      return (.nat ns,t)
    | "<Duration as PartialOrd>::ge",[a,b] => do
      let .nat n ← deref s a | none
      let .nat m ← deref s b | none
      return (.bool (decide (m≤n)),s)
    | "Duration::as_millis",[r] => do
      let .nat n ← deref s r | none
      return (.nat (n/1000000),s)
    | "Nfa::start_subset",[r] => (startCall img s r).map (·,s)
    | "Nfa::step",[r,k,.char c] => (stepCall img s r k c).map (·,s)
    | "Nfa::is_accepting",[r,k] => (acceptCall img s r k).map (·,s)
    | "Nfa::outgoing_sets",[r,k] => (outgoingPlan img s r k).map (·,s)
    | "analysis::classify_relation",[raw,.bool a,.bool b] => do
      let query ← RelationValidator.queryModel raw
      return (← RelationClassifier.invoke img query a b,s)
    | "analysis::stopped_result",[status,.nat vis,.nat gen,.nat old] => do
      let (elapsed,t) ← consumeClock svc s (some old)
      return (← RelationStopped.invoke img status vis gen old elapsed,t)
    | "representative_chars::<&CharSet>",[r] => do
      let .node "slice" labels ← deref s r | none
      let cs ← svc.representatives labels
      return (.node "Chars" (cs.map Val.char),s)
    | "<Vec<char> as IntoIterator>::into_iter",[v@(.node "Chars" _)] => some (v,s)
    | "<std::vec::IntoIter<char> as Iterator>::next",[r] => do
      let .node "Chars" xs ← deref s r | none
      match xs with
      | [] => return (.node "None" [],s)
      | .char c :: rest => return (.node "Some" [.char c],← writeRef s r (.node "Chars" rest))
      | _ => none
    | "<VecDeque<usize> as From<[usize; 1]>>::from",[.node "[]" [.nat id]] =>
      some (queue [id],s)
    | "VecDeque::<usize>::pop_front",[r] => popQueue s r
    | "VecDeque::<usize>::push_back",[r,.nat id] => (pushQueue s r id).map (unit,·)
    | "<str as ToOwned>::to_owned",[v@(.str _)] => some (v,s)
    | "@drop",[r,v] => dropCall s r v
    | "<Vec<usize> as Deref>::deref",[r@(.ref _ _)] => some (r,s)
    | "<Vec<&CharSet> as Deref>::deref",[r@(.ref _ _)] => some (r,s)
    | n,[] =>
      if n = "Box::<[" ++ node ++ "; 1]>::new_uninit" then newBox q svc.box s
      else if n = "HashSet::<" ++ key ++ ">::new" then some (.node "HashSet" [],s)
      else none
    | n,[r] =>
      if n = "<" ++ key ++ " as Clone>::clone" then (cloneCall img q s r).map (·,s)
      else if n = "std::boxed::box_assume_init_into_vec_unsafe::<" ++ node ++ ", 1>" then finishBox q svc.box s r
      else if n = "<Vec<" ++ node ++ "> as Deref>::deref" then some (r,s)
      else if n = "Vec::<" ++ node ++ ">::len" then do
        let .node "slice" xs ← deref s r | none
        return (.nat xs.length,s)
      else if n = collectFlatName || n = collectChainName then do
        let xs ← collectPlan img s r
        return (.node "slice" xs,s)
      else none
    | n,[r,v] =>
      if n = "HashSet::<" ++ key ++ ">::insert" then insertKey img q s r v
      else if n = "Vec::<" ++ node ++ ">::push" then (pushSlice s r v).map (unit,·)
      else if n = chainName then some (.node "Chain" [r,v],s)
      else if n = "<Vec<" ++ node ++ "> as std::ops::Index<usize>>::index" then do
        let .nat id := v | none
        return (← indexRef s r id,s)
      else if n = "analysis::reconstruct::<" ++ key ++ ">" then do
        let .nat id := v | none
        return (← reconstructRaw img s r id svc.reconstructFuel,s)
      else none
    | _,_ => none

def initial (q : Query) (cfg : Val) : Store :=
  let common : Store := fun n =>
    if n = cursorSlot then .nat 0
    else if n = clockSlot then .node "Clock" []
    else if n = dropSlot then .node "Drops" []
    else if n = 507 then cfg else .released
  match q with
  | .single g => ((common.set 1 (.ref 505 [])).set 2 (.ref 507 [])).set 505 (BuilderEntry.encodeNfa g)
  | .product k l r =>
    let init := (((common.set 1 (RelationValidator.queryValue k)).set 2 (.ref 505 [])).set 3 (.ref 506 [])).set 4 (.ref 507 [])
    (init.set 505 (BuilderEntry.encodeNfa l)).set 506 (BuilderEntry.encodeNfa r)

def gate (img : Array String) (q : Query) : Bool :=
  (kind q).check img && RelationKeys.gate img q && TimedWorker.checkNfa img &&
  RelationOutgoing.gate img && RelationReconstruct.body.check img &&
  RelationClassifier.check img && RelationStopped.body.check img

def execute (img : Array String) (q : Query) (svc : Services) (cfg : Val) (fuel : Nat) :
    Option (Val × List Val × List Val) := do
  guard (gate img q)
  let t ← (kind q).run img (world img q svc) fuel (initial q cfg)
  return (t 0,← events t clockSlot "Clock",← events t dropSlot "Drops")

theorem execute_denied {img q svc cfg fuel} (bad : gate img q = false) :
    execute img q svc cfg fuel = none := by simp [execute,guard,bad]

end RegexRel.OneReader.RelationSearch
