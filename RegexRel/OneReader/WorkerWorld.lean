import RegexRel.OneReader.WorkerSpec
import RegexRel.OneReader.WorkerCode

/-! Service semantics for the exact calls in nfa_match_input. The three
first-party calls are supplied by the compiled NFA layer. The graph is
fixed by the typed invocation. Slots above the local declarations hold
the config, the clock cursor and the event history. -/
namespace RegexRel.OneReader.TimedWorker

def reads (s : Store) : Nat :=
  match s 91 with | .nat n => n | _ => 0

def trace (s : Store) : List Val :=
  match s 92 with | .node "Trace" events => events | _ => []

def observe (s : Store) : Val × Nat × List Val := (s 0,reads s,trace s)

def enter (graph : Val) (a : Args) (alpha repeats dots : Val) : Store
  | 1 => graph
  | 2 => .str a.subject
  | 3 => .ref 90 []
  | 90 => .node "Config" [alpha,.nat a.cap,.nat a.deadline,repeats,dots]
  | 91 => .nat 0
  | 92 => .node "Trace" []
  | _ => .released

structure Frame (a : Args) (st : State) (s : Store) : Prop where
  subject : s 2 = .str a.subject
  started : s 4 = .node "Instant" []
  subset : s 7 = vec st.subset
  seen : s 8 = table st.seen
  generated : s 13 = .nat st.generated
  count : reads s = st.reads
  log : trace s = st.trace

def push (s : Store) (event : Val) : Store :=
  s.set 92 (.node "Trace" (trace s ++ [event]))

def tick (a : Args) (s : Store) : Store :=
  (push s (elapsedEvent (a.nanos (reads s)))).set 91 (.nat (reads s + 1))

def getTable : Val → Option (List Key)
  | .node "HashSet" values => values.mapM getVec
  | _ => none

@[simp] theorem getTable_table (seen : List Key) : getTable (table seen) = some seen := by
  change (seen.map vec).mapM getVec = some seen
  induction seen with
  | nil => rfl
  | cons n rest ih => simp [List.mapM_cons, ih]

def nextChar (s : Store) (iter : Val) : Option (Val × Store) :=
  match iter with
  | .node "Chars" [] => some (.node "None" [],s)
  | .node "Chars" (.char c :: cs) => some (.node "Some" [.char c],s.set 16 (.node "Chars" cs))
  | _ => none

@[simp] theorem nextChar_nil (s : Store) :
    nextChar s (chars []) = some (.node "None" [],s) := rfl
@[simp] theorem nextChar_cons (s : Store) (c : Char) (cs : List Char) :
    nextChar s (chars (c :: cs)) = some (.node "Some" [.char c],s.set 16 (chars cs)) := rfl

def insertKey (s : Store) (t v : Val) : Option (Val × Store) := do
  let keys ← getTable t
  let k ← getVec v
  if k ∈ keys then return (.bool false,s)
  else return (.bool true,s.set 8 (table (k :: keys)))

@[simp] theorem insertKey_table (s : Store) (keys : List Key) (k : Key) :
    insertKey s (table keys) (vec k) =
      if k ∈ keys then some (.bool false,s) else some (.bool true,s.set 8 (table (k :: keys))) := by
  simp [insertKey]

def geDuration : Val → Val → Option Val
  | .nat sample, .nat ns => some (.bool (decide (ns ≤ sample)))
  | _,_ => none

def toMillis : Val → Option Val
  | .nat ns => some (.nat (ns / 1000000))
  | _ => none

@[simp] theorem geDuration_nat (i j : Nat) :
    geDuration (.nat i) (.nat j) = some (.bool (decide (j ≤ i))) := rfl
@[simp] theorem toMillis_nat (n : Nat) : toMillis (.nat n) = some (.nat (n / 1000000)) := rfl

def world (m : Ops) (a : Args) : World where
  tagNumber t := if t = "Some" then 1 else 0
  const n := if n = inLanguageName then some (.str "in_language") else none
  call name args s := match name,args with
    | "Instant::now",[] => some (.node "Instant" [],s)
    | "Duration::from_millis",[.nat ms] => some (.nat (ms*1000000),s)
    | "Nfa::start_subset",[_] => m.start.map fun k => (vec k,s)
    | "HashSet::<Vec<usize>>::new",[] => some (table [],s)
    | "<Vec<usize> as Clone>::clone",[.ref n []] => some (s n,s)
    | "HashSet::<Vec<usize>>::insert",[.ref 8 [],v] => insertKey s (s 8) v
    | "core::str::<impl str>::chars",[.str text] => some (chars text.toList,s)
    | "<Chars<'_> as IntoIterator>::into_iter",[v] => some (v,s)
    | "<Chars<'_> as Iterator>::next",[.ref 16 []] => nextChar s (s 16)
    | "Instant::elapsed",[.ref 4 []] => some (.nat (a.nanos (reads s)),tick a s)
    | "<Duration as PartialOrd>::ge",[.ref i [],.ref j []] => (geDuration (s i) (s j)).map fun v => (v,s)
    | "HashSet::<Vec<usize>>::len",[.ref 8 []] => (getTable (s 8)).map fun l => (.nat l.length,s)
    | "Duration::as_millis",[.ref i []] => (toMillis (s i)).map fun v => (v,s)
    | "<Vec<usize> as Deref>::deref",[.ref 7 []] => some (.ref 7 [],s)
    | "Nfa::step",[_,.ref 7 [],.char c] => do
      let k ← getVec (s 7)
      return (vec (← m.step k c),s)
    | "HashSet::<Vec<usize>>::contains::<Vec<usize>>",[.ref 8 [],.ref 37 []] => do
      let ks ← getTable (s 8)
      let k ← getVec (s 37)
      return (.bool (decide (k ∈ ks)),s)
    | "Nfa::is_accepting",[_,.ref 7 []] => do
      let k ← getVec (s 7)
      return (.bool (← m.accept k),s)
    | "<str as ToOwned>::to_owned",[.str text] => some (.str text,s)
    | "@drop",[.ref n [],v] => some (.node "()" [],push s (dropEvent n v))
    | _,_ => none

section
variable (s : Store) (m : Ops) (a : Args)
@[simp] theorem reads_set {i : Nat} (v : Val) (ne : 91 ≠ i) :
    reads (s.set i v) = reads s := by simp [reads,Store.set,ne]
@[simp] theorem trace_set {i : Nat} (v : Val) (ne : 92 ≠ i) :
    trace (s.set i v) = trace s := by simp [trace,Store.set,ne]
@[simp] theorem push_at (e : Val) {i : Nat} (ne : i ≠ 92) :
    push s e i = s i := by simp [push,Store.set,ne]
@[simp] theorem tick_at {i : Nat} (ne : i ≠ 91) (ne' : i ≠ 92) :
    tick a s i = s i := by simp [tick,Store.set,ne,ne']
@[simp] theorem reads_push (e : Val) : reads (push s e) = reads s := by simp [push]
@[simp] theorem trace_push (e : Val) : trace (push s e) = trace s ++ [e] := by
  simp [trace,push,Store.set]
@[simp] theorem reads_tick : reads (tick a s) = reads s + 1 := by
  simp [reads,tick,Store.set]
@[simp] theorem trace_tick : trace (tick a s) = trace s ++ [elapsedEvent (a.nanos (reads s))] := by
  simp [tick]
@[simp] theorem reads_enter (g x y z : Val) : reads (enter g a x y z) = 0 := rfl
@[simp] theorem trace_enter (g x y z : Val) : trace (enter g a x y z) = [] := rfl
@[simp] theorem callTag (t : String) :
    (world m a).tagNumber t = (if t = "Some" then 1 else 0) := rfl
@[simp] theorem callConst : (world m a).const inLanguageName = some (.str "in_language") := rfl

@[simp] theorem callNow :
    (world m a).call nowName [] s = some (.node "Instant" [],s) := rfl
@[simp] theorem callFromMillis (n : Nat) :
    (world m a).call fromMillisName [.nat n] s = some (.nat (n * 1000000),s) := rfl
@[simp] theorem callStart (v : Val) :
    (world m a).call startName [v] s = m.start.map (fun k => (vec k,s)) := rfl
@[simp] theorem callNew :
    (world m a).call newName [] s = some (table [],s) := rfl
@[simp] theorem callClone (i : Nat) :
    (world m a).call cloneName [.ref i []] s = some (s i,s) := rfl
@[simp] theorem callInsert (v : Val) :
    (world m a).call insertName [.ref 8 [],v] s = insertKey s (s 8) v := rfl
@[simp] theorem callChars (t : String) :
    (world m a).call charsName [.str t] s = some (chars t.toList,s) := rfl
@[simp] theorem callInto (v : Val) :
    (world m a).call intoIterName [v] s = some (v,s) := rfl
@[simp] theorem callNext :
    (world m a).call nextName [.ref 16 []] s = nextChar s (s 16) := rfl
@[simp] theorem callElapsed :
    (world m a).call elapsedName [.ref 4 []] s = some (.nat (a.nanos (reads s)),tick a s) := rfl
@[simp] theorem callGe (i j : Nat) :
    (world m a).call geName [.ref i [],.ref j []] s =
      (geDuration (s i) (s j)).map (fun v => (v,s)) := rfl
@[simp] theorem callLen :
    (world m a).call lenName [.ref 8 []] s = (getTable (s 8)).map (fun l => (.nat l.length,s)) := rfl
@[simp] theorem callMillis (i : Nat) :
    (world m a).call millisName [.ref i []] s = (toMillis (s i)).map (fun v => (v,s)) := rfl
@[simp] theorem callDeref :
    (world m a).call derefName [.ref 7 []] s = some (.ref 7 [],s) := rfl
@[simp] theorem callStep (n : Val) (c : Char) :
    (world m a).call stepName [n,.ref 7 [],.char c] s = (do
      let k ← getVec (s 7)
      return (vec (← m.step k c),s)) := rfl
@[simp] theorem callContains :
    (world m a).call containsName [.ref 8 [],.ref 37 []] s = (do
      let ks ← getTable (s 8)
      let k ← getVec (s 37)
      return (.bool (decide (k ∈ ks)),s)) := rfl
@[simp] theorem callAccept (n : Val) :
    (world m a).call acceptName [n,.ref 7 []] s = (do
      let k ← getVec (s 7)
      return (.bool (← m.accept k),s)) := rfl
@[simp] theorem callOwned (v : String) :
    (world m a).call toOwnedName [.str v] s = some (.str v,s) := rfl
@[simp] theorem callDrop (n : Nat) (v : Val) :
    (world m a).call "@drop" [.ref n [],v] s =
      some (.node "()" [],push s (dropEvent n v)) := rfl
end

end RegexRel.OneReader.TimedWorker
