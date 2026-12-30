import RegexRel.OneReader.Leaves
import RegexRel.RustIntervals
import RegexRel.RustDebugChar

/-! Logical vector and slice operations for four captured CharSet bodies.
Partition point calls the checked source closure over a linear prefix. -/
namespace RegexRel.OneReader.CharSets

open LinkedBodies (Capture)

def emptyCapture : Capture := ⟨29407, 29411,
  "fn charset::<impl at src/charset.rs:26:1: 26:13>::empty() -> CharSet {",
  [([],
    "_1 = Vec::<Interval>::new() -> [return: bb1, unwind unreachable];"),
   (["_0 = CharSet { intervals: move _1 };"],
    "return;")]⟩

def intervalsCapture : Capture := ⟨29936, 29941,
  "fn charset::<impl at src/charset.rs:26:1: 26:13>::intervals(_1: &CharSet) -> &[Interval] {",
  [(["_2 = &((*_1).0: std::vec::Vec<charset::Interval>);"],
    "_0 = <Vec<Interval> as Deref>::deref(copy _2) -> [return: bb1, unwind unreachable];"),
   ([],
    "return;")]⟩

def containsCapture : Capture := ⟨29951, 29974,
  "fn charset::<impl at src/charset.rs:26:1: 26:13>::contains(_1: &CharSet, _2: char) -> bool {",
  [(["_3 = copy _2 as u32 (IntToInt);", "_6 = &((*_1).0: std::vec::Vec<charset::Interval>);"],
    "_5 = <Vec<Interval> as Deref>::deref(move _6) -> [return: bb1, unwind unreachable];"),
   (["_8 = &_3;", "_7 = {closure@src/charset.rs:104:30: 104:40} { value: move _8 };"],
    "_4 = core::slice::<impl [Interval]>::partition_point::<{closure@src/charset.rs:104:30: 104:40}>(copy _5, move _7) -> [return: bb2, unwind unreachable];"),
   (["_9 = Gt(copy _4, const 0_usize);"],
    "switchInt(move _9) -> [0: bb4, otherwise: bb3];"),
   (["_12 = &((*_1).0: std::vec::Vec<charset::Interval>);", "_14 = SubWithOverflow(copy _4, const 1_usize);"],
    "assert(!move (_14.1: bool), \"attempt to compute `{} - {}`, which would overflow\", copy _4, const 1_usize) -> [success: bb5, unwind unreachable];"),
   (["_0 = const false;"],
    "goto -> bb7;"),
   (["_13 = move (_14.0: usize);"],
    "_11 = <Vec<Interval> as std::ops::Index<usize>>::index(move _12, move _13) -> [return: bb6, unwind unreachable];"),
   (["_10 = copy ((*_11).1: u32);", "_0 = Ge(move _10, copy _3);"],
    "goto -> bb7;"),
   ([],
    "return;")]⟩

def isEmptyCapture : Capture := ⟨30805, 30810,
  "fn charset::<impl at src/charset.rs:26:1: 26:13>::is_empty(_1: &CharSet) -> bool {",
  [(["_2 = &((*_1).0: std::vec::Vec<charset::Interval>);"],
    "_0 = Vec::<Interval>::is_empty(move _2) -> [return: bb1, unwind unreachable];"),
   ([],
    "return;")]⟩

def interval (i : Interval) : Val := .node "Interval" [.nat i.lo, .nat i.hi]
def vector (xs : List Interval) : Val := .node "slice" (xs.map interval)
def charset (xs : List Interval) : Val := .node "CharSet" [vector xs]

private def arg (n : Nat) (path : List Step := []) : Arg := .at ⟨n, path⟩
private def call (n : Nat) (callee : String) (args : List Arg) (next : Nat) : End :=
  .call ⟨n, []⟩ callee args next
private def borrowVector (n : Nat) : Loc × Rhs :=
  (⟨n, []⟩, .ref ⟨1, [.deref, .field 0]⟩)

private def newName := "Vec::<Interval>::new"
private def derefName := "<Vec<Interval> as Deref>::deref"
private def emptyName := "Vec::<Interval>::is_empty"
private def indexName := "<Vec<Interval> as std::ops::Index<usize>>::index"
private def closureName := "{closure@src/charset.rs:104:30: 104:40}"
private def partitionName :=
  "core::slice::<impl [Interval]>::partition_point::<{closure@src/charset.rs:104:30: 104:40}>"

private def emptyCode : List Code :=
  [⟨[], call 1 newName [] 1⟩, ⟨[(⟨0, []⟩, .make "CharSet" [arg 1])], .ret⟩]
private def intervalsCode : List Code :=
  [⟨[borrowVector 2], call 0 derefName [arg 2] 1⟩, ⟨[], .ret⟩]
private def isEmptyCode : List Code :=
  [⟨[borrowVector 2], call 0 emptyName [arg 2] 1⟩, ⟨[], .ret⟩]
private def contains0 : Code :=
  ⟨[(⟨3, []⟩, .cast (.integer 32 false) (arg 2)), borrowVector 6],
    call 5 derefName [arg 6] 1⟩
private def contains1 : Code :=
  ⟨[(⟨8, []⟩, .ref ⟨3, []⟩), (⟨7, []⟩, .make closureName [arg 8])],
    call 4 partitionName [arg 5, arg 7] 2⟩
private def contains2 : Code :=
  ⟨[(⟨9, []⟩, .op "Gt" [arg 4, .nat 0])], .switch (arg 9) [(0, 4)] (some 3)⟩
private def contains3 : Code :=
  ⟨[borrowVector 12, (⟨14, []⟩, .wordOp "SubWithOverflow" 64 (arg 4) (.nat 1))],
    .check false (arg 14 [.field 1]) 5⟩
private def contains4 : Code := ⟨[(⟨0, []⟩, .use (.bool false))], .goto 7⟩
private def contains5 : Code :=
  ⟨[(⟨13, []⟩, .use (arg 14 [.field 0]))], call 11 indexName [arg 12, arg 13] 6⟩
private def contains6 : Code :=
  ⟨[(⟨10, []⟩, .use (arg 11 [.deref, .field 1])),
    (⟨0, []⟩, .op "Ge" [arg 10, arg 3])], .goto 7⟩
private def containsCode : List Code :=
  [contains0, contains1, contains2, contains3, contains4, contains5, contains6, ⟨[], .ret⟩]

private def readRef (s : Store) : Val → Option Val
  | .ref r p => sub (s r) p
  | _ => none

private def callback (s : Store) (scalar : Nat) : Val → Option Bool
  | .node "Interval" [.nat lo, .nat hi] => do
    let .bool b ← Leaves.runText Leaves.Id.containsPartition.capture
      Leaves.world (Leaves.partitionFrame s lo hi scalar) | none
    return b
  | _ => none

theorem callbackPartition_exact (s : Store) (scalar : Nat) (i : Interval) :
    callback s scalar (interval i) = some (decide (i.lo ≤ scalar)) := by
  simp only [interval, callback, Leaves.containsPartition_exact]
  rfl

private def callbackPrefix (s : Store) (scalar : Nat) : List Val → Option Nat
  | [] => some 0
  | v :: rest => do
    if ← callback s scalar v then (callbackPrefix s scalar rest).map (· + 1)
    else some 0

private theorem prefix_exact (s : Store) (xs : List Interval) (scalar : Nat) :
    callbackPrefix s scalar (xs.map interval) = some (RustIntervals.partitionPoint xs scalar) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases le : i.lo ≤ scalar <;>
      simp [callbackPrefix, callbackPartition_exact, le, RustIntervals.partitionPoint, RustIntervals.startPrefix] at ih ⊢
    rw [ih]

private def service (name : String) (args : List Val) (s : Store) : Option (Val × Store) :=
  if name = newName then
    match args with | [] => some (vector [], s) | _ => none
  else if name = derefName then
    match args with
    | [r@(.ref _ _)] => do
      let .node "slice" _ ← readRef s r | none
      return (r, s)
    | _ => none
  else if name = emptyName then
    match args with
    | [r] => do
      let .node "slice" items ← readRef s r | none
      return (.bool items.isEmpty, s)
    | _ => none
  else if name = partitionName then
    match args with
    | [r, .node tag [scalarRef]] => do
      if tag ≠ closureName then none else
        let .node "slice" items ← readRef s r | none
        let .nat scalar ← readRef s scalarRef | none
        return (.nat (← callbackPrefix s scalar items), s)
    | _ => none
  else if name = indexName then
    match args with
    | [.ref r p, .nat n] => do
      let .node "slice" items ← sub (s r) p | none
      let _ ← items[n]?
      return (.ref r (p ++ [n]), s)
    | _ => none
  else none

def world : World := ⟨fun _ => 0, fun _ => none, service⟩

private def receiver (s : Store) (xs : List Interval) : Store :=
  (s.set 20 (charset xs)).set 1 (.ref 20 [])

def runChecked (c : Capture) (image : Array String) (fuel : Nat) (s : Store) : Option Val :=
  if c.check image then (compile c.text).bind fun code => (run world code fuel 0 s).map (· 0)
  else none

private def check (capture : Capture) (code : List Code) (image : Array String) : Bool :=
  capture.check image && decide (compile capture.text = some code)

private theorem runLowered (capture : Capture) (code : List Code) (image : Array String)
    (fuel : Nat) (s : Store) (accepted : check capture code image = true) :
    runChecked capture image fuel s = (run world code fuel 0 s).map (· 0) := by
  have h := Bool.and_eq_true_iff.mp accepted
  simp only [runChecked, h.1, ite_true, of_decide_eq_true h.2, Option.bind_some]

def checkEmpty := check emptyCapture emptyCode
def checkIntervals := check intervalsCapture intervalsCode
private def hasPartitionCallback (image : Array String) : Bool :=
  Leaves.Id.containsPartition.capture.check image

def checkContains (image : Array String) : Bool :=
  hasPartitionCallback image && check containsCapture containsCode image
def checkIsEmpty := check isEmptyCapture isEmptyCode

def runEmpty (image : Array String) (s : Store) := runChecked emptyCapture image 2 s
def runIntervals (image : Array String) (s : Store) (xs : List Interval) :=
  runChecked intervalsCapture image 2 (receiver s xs)
def runIsEmpty (image : Array String) (s : Store) (xs : List Interval) :=
  runChecked isEmptyCapture image 2 (receiver s xs)
def runContains (image : Array String) (s : Store) (xs : List Interval) (c : Char) :=
  if hasPartitionCallback image then
    runChecked containsCapture image 8 ((receiver s xs).set 2 (.char c))
  else none

theorem empty_exact (image : Array String) (s : Store)
    (accepted : checkEmpty image = true) :
    runEmpty image s = some (charset []) := by
  rw [runEmpty, runLowered _ _ _ _ _ accepted]
  rfl

theorem intervals_exact (image : Array String) (s : Store) (xs : List Interval)
    (accepted : checkIntervals image = true) :
    runIntervals image s xs = some (.ref 20 [0]) ∧ sub (receiver s xs 20) [0] = some (vector xs) := by
  rw [runIntervals, runLowered _ _ _ _ _ accepted]
  exact ⟨rfl, rfl⟩

theorem isEmpty_exact (image : Array String) (s : Store) (xs : List Interval)
    (accepted : checkIsEmpty image = true) :
    runIsEmpty image s xs = some (.bool xs.isEmpty) := by
  rw [runIsEmpty, runLowered _ _ _ _ _ accepted]
  cases xs <;> rfl

private theorem charCast (c : Char) :
    Cast.eval w s (.integer 32 false) (.char c) = some (.nat c.toNat) := by
  have boundNat : c.toNat < 4294967296 := by
    have valid := c.valid
    change c.toNat.isValidChar at valid
    unfold Nat.isValidChar at valid
    omega
  have bound : (↑c.toNat : Int) < 4294967296 := by exact_mod_cast boundNat
  change some (Val.nat ((↑c.toNat : Int) % 4294967296).toNat) = _
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) bound, Int.toNat_natCast]

@[local simp] private theorem setSame (s : Store) (n : Nat) (v : Val) : s.set n v n = v := by
  simp [Store.set]

@[local simp] private theorem setOther (s : Store) {n m : Nat} (v : Val) (h : m ≠ n) :
    s.set n v m = s m := by simp [Store.set, h]

private theorem runOne {g : List Code} {w : World} {k pc next : Nat}
    {b : Code} {s t : Store} (found : g[pc]? = some b) (live : b.last ≠ .ret)
    (stepped : advance w b s = some (next,t)) :
    run w g (k + 1) pc s = run w g k next t := by
  obtain ⟨mid, assignment, stepped⟩ := Option.bind_eq_some_iff.mp stepped
  simp [run, found, assignment, live, stepped]

private def insertionState (s : Store) (xs : List Interval) (c : Char) : Store :=
  let start := (receiver s xs).set 2 (.char c)
  let entered := ((start.set 3 (.nat c.toNat)).set 6 (.ref 20 [0])).set 5 (.ref 20 [0])
  ((entered.set 8 (.ref 3 [])).set 7 (.node closureName [.ref 3 []])).set 4
    (.nat (RustIntervals.partitionPoint xs c.toNat))

private theorem enter_contains (s : Store) (xs : List Interval) (c : Char) :
    run world containsCode 8 0 ((receiver s xs).set 2 (.char c)) =
      run world containsCode 6 2 (insertionState s xs c) := by
  let t0 := (receiver s xs).set 2 (.char c)
  let t1 := ((t0.set 3 (.nat c.toNat)).set 6 (.ref 20 [0])).set 5 (.ref 20 [0])
  have first : advance world contains0 t0 = some (1, t1) := by
    simp [advance, contains0, assignAll, End.next, Arg.eval, Rhs.eval, load, store, locate,
      walk, put, sub, arg, call, borrowVector, charCast, world, service, newName, derefName,
      readRef, t0, t1, receiver, charset, vector]
  have partitioned : advance world contains1 t1 = some (2, insertionState s xs c) := by
    simp [advance, contains1, assignAll, End.next, Arg.eval, Rhs.eval, load, store, locate,
      put, sub, arg, call, world, service, newName, derefName, emptyName, partitionName,
      readRef, t0, t1, insertionState, receiver, charset, vector, prefix_exact]
  rw [runOne (pc := 0) (k := 7) rfl (by decide) first,
    runOne (pc := 1) (k := 6) rfl (by decide) partitioned]

private theorem clear_contains (t : Store) (zero : t 4 = .nat 0) :
    (run world containsCode 6 2 t).map (· 0) = some (.bool false) := by
  have stop : advance world contains2 t = some (4, t.set 9 (.bool false)) := by
    simp [advance, contains2, assignAll, End.next, Arg.eval, Rhs.eval, load, store, locate,
      put, sub, arg, zero, binaryValue, compareUnsigned, binary, truth]
  rw [runOne (pc := 2) (k := 5) rfl (by decide) stop]
  rfl

private theorem decrementOfWidth (width p : Nat) (pos : 0 < p) (bound : p < 2 ^ width)
    (enabled : width ∈ [8, 16, 32, 64, 128]) (below : 1 < (2 : Nat) ^ width) :
    wordBinary "SubWithOverflow" width p 1 = some (.node "" [.nat (p - 1), .bool false]) := by
  have remains : p - 1 < 2 ^ width := by omega
  have step : p + 2 ^ width - 1 = p - 1 + 2 ^ width := by omega
  have modulo : (p + 2 ^ width - 1) % (2 ^ width) = p - 1 := by
    rw [step, Nat.add_mod_right, Nat.mod_eq_of_lt remains]
  have noBorrow : ¬ p < 1 := by omega
  simp [wordBinary, enabled, bound, below, modulo, noBorrow]

private theorem decrement (p : Nat) (pos : 0 < p) (bound : p < 2 ^ 64) :
    wordBinary "SubWithOverflow" 64 p 1 = some (.node "" [.nat (p - 1), .bool false]) :=
  decrementOfWidth 64 p pos bound (by decide) (by decide)

private def predecessorState (t : Store) (p : Nat) : Store :=
  let prepared := (t.set 9 (.bool true)).set 12 (.ref 20 [0])
  prepared.set 14 (.node "" [.nat (p - 1), .bool false])

private theorem prepare_predecessor (t : Store) (p : Nat) (hp : t 4 = .nat p)
    (owner : t 1 = .ref 20 []) (pos : 0 < p) (bound : p < 2 ^ 64) :
    run world containsCode 6 2 t = run world containsCode 4 5 (predecessorState t p) := by
  have branch : advance world contains2 t = some (3, t.set 9 (.bool true)) := by
    simp [advance, contains2, assignAll, End.next, Arg.eval, Rhs.eval, load, store, locate,
      put, sub, arg, hp, pos, binaryValue, compareUnsigned, binary, truth]
  have arithmetic : advance world contains3 (t.set 9 (.bool true)) =
      some (5, predecessorState t p) := by
    simp [advance, contains3, assignAll, End.next, Arg.eval, Rhs.eval, load, store, locate,
      walk, put, sub, arg, borrowVector, predecessorState, truth, hp, owner, decrement p pos bound]
  rw [runOne (pc := 2) (k := 5) rfl (by decide) branch,
    runOne (pc := 3) (k := 4) rfl (by decide) arithmetic]

private theorem test_predecessor (t : Store) (p scalar : Nat) (xs : List Interval)
    (i : Interval) (get : xs[p - 1]? = some i)
    (scalarHeld : t 3 = .nat scalar) (held : t 20 = charset xs) :
    (run world containsCode 4 5 (predecessorState t p)).map (· 0) =
      some (.bool (decide (scalar ≤ i.hi))) := by
  let t5 := predecessorState t p
  let t6 := (t5.set 13 (.nat (p - 1))).set 11 (.ref 20 [0, p - 1])
  have indexed : advance world contains5 t5 = some (6, t6) := by
    simp [advance, contains5, assignAll, End.next, Arg.eval, Rhs.eval, load, store, locate,
      walk, put, sub, arg, call, world, service, newName, derefName, emptyName, partitionName,
      indexName, t6, t5, predecessorState, charset, vector, get, held]
  have finish : advance world contains6 t6 = some
      (7, (t6.set 10 (.nat i.hi)).set 0 (.bool (decide (scalar ≤ i.hi)))) := by
    simp [advance, contains6, assignAll, End.next, Arg.eval, Rhs.eval, load, store, locate,
      walk, put, sub, arg, t6, t5, predecessorState, charset, vector, get,
      interval, binaryValue, compareUnsigned, binary, held, scalarHeld]
  rw [runOne (pc := 5) (k := 3) rfl (by decide) indexed,
    runOne (pc := 6) (k := 2) rfl (by decide) finish]
  rfl

theorem contains_exact (image : Array String) (s : Store) (xs : List Interval) (c : Char)
    (admitted : checkContains image = true) (lengthFits : xs.length < 2 ^ 64) :
    runContains image s xs c = some (.bool (RustIntervals.test xs (RustDebugChar.ofChar c))) := by
  have gates := Bool.and_eq_true_iff.mp admitted
  rw [runContains, ite_eq_left gates.1, runLowered _ _ _ _ _ gates.2, enter_contains,
    RustIntervals.test, ← RustIntervals.containsByIndex_eq]
  let p := RustIntervals.partitionPoint xs c.toNat
  let t := insertionState s xs c
  have atFour : t 4 = .nat p := rfl
  change _ = some (Val.bool (RustIntervals.containsByIndex xs c.toNat p))
  by_cases zero : p = 0
  · rw [clear_contains t (by rw [atFour, zero]), RustIntervals.containsByIndex, ite_eq_left zero]
  · have pLe : p ≤ xs.length := RustIntervals.partitionPoint_le _ _
    have valid : p - 1 < xs.length := by omega
    have get : xs[p - 1]? = some xs[p - 1] := List.getElem?_eq_getElem valid
    have pos : 0 < p := Nat.pos_of_ne_zero zero
    have bound : p < 2 ^ 64 := Nat.lt_of_le_of_lt pLe lengthFits
    rw [prepare_predecessor t p atFour rfl pos bound,
      test_predecessor t p c.toNat xs xs[p - 1] get rfl rfl]
    simp only [RustIntervals.containsByIndex, ite_eq_right zero, get]

end RegexRel.OneReader.CharSets
