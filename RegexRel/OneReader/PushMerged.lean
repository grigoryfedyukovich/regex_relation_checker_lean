import RegexRel.OneReader.CharSets
import RegexRel.RustCharsetNormalize
import RegexRel.RustCharsetPrimitives

/-! Pinned merging of one interval into a live output vector. The helper
uses a fresh logical frame and writes the resulting vector back through the
caller-provided path after the frame returns. -/
namespace RegexRel.OneReader.PushMerged

open LinkedBodies (Capture)
open RustCharsetNormalize (pushMerged saturatingSuccessor)
open RustCharsetPrimitives (u32Max)

def capture : Capture := ⟨30736, 30756,
  "fn charset::<impl at src/charset.rs:26:1: 26:13>::push_merged(_1: &mut Vec<Interval>, _2: Interval) -> () {",
  [([],
    "_4 = <Vec<Interval> as DerefMut>::deref_mut(copy _1) -> [return: bb1, unwind unreachable];"),
   ([],
    "_3 = core::slice::<impl [Interval]>::last_mut(copy _4) -> [return: bb2, unwind unreachable];"),
   (["_5 = discriminant(_3);"],
    "switchInt(move _5) -> [1: bb3, 0: bb7, otherwise: bb9];"),
   (["_6 = move ((_3 as Some).0: &mut charset::Interval);", "_8 = copy (_2.0: u32);", "_10 = copy ((*_6).1: u32);"],
    "_9 = core::num::<impl u32>::saturating_add(move _10, const 1_u32) -> [return: bb4, unwind unreachable];"),
   (["_7 = Le(move _8, move _9);"],
    "switchInt(move _7) -> [0: bb7, otherwise: bb5];"),
   (["_12 = copy ((*_6).1: u32);", "_13 = copy (_2.1: u32);"],
    "_11 = <u32 as Ord>::max(move _12, move _13) -> [return: bb6, unwind unreachable];"),
   (["((*_6).1: u32) = move _11;"],
    "goto -> bb8;"),
   ([],
    "_14 = Vec::<Interval>::push(copy _1, copy _2) -> [return: bb8, unwind unreachable];"),
   ([],
    "return;"),
   ([],
    "unreachable;")]⟩

private def arg (n : Nat) (path : List Step := []) : Arg := .at ⟨n, path⟩
private def copy (n src : Nat) (path : List Step := []) : Loc × Rhs :=
  (⟨n, []⟩, .use (arg src path))
private def call (n : Nat) (callee : String) (args : List Arg) (next : Nat) : End :=
  .call ⟨n, []⟩ callee args next
private def derefName := "<Vec<Interval> as DerefMut>::deref_mut"
private def lastName := "core::slice::<impl [Interval]>::last_mut"
private def satName := "core::num::<impl u32>::saturating_add"
private def maxName := "<u32 as Ord>::max"
private def pushName := "Vec::<Interval>::push"

private def bb0 : Code := ⟨[], call 4 derefName [arg 1] 1⟩
private def bb1 : Code := ⟨[], call 3 lastName [arg 4] 2⟩
private def bb2 : Code := ⟨[(⟨5, []⟩, .disc ⟨3, []⟩)], .switch (arg 5) [(1, 3), (0, 7)] (some 9)⟩
private def bb3 : Code :=
  ⟨[copy 6 3 [.variant "Some", .field 0], copy 8 2 [.field 0], copy 10 6 [.deref, .field 1]],
    call 9 satName [arg 10, .nat 1] 4⟩
private def bb4 : Code :=
  ⟨[(⟨7, []⟩, .op "Le" [arg 8, arg 9])], .switch (arg 7) [(0, 7)] (some 5)⟩
private def bb5 : Code :=
  ⟨[copy 12 6 [.deref, .field 1], copy 13 2 [.field 1]], call 11 maxName [arg 12, arg 13] 6⟩
private def bb6 : Code :=
  ⟨[(⟨6, [.deref, .field 1]⟩, .use (arg 11))], .goto 8⟩
private def bb7 : Code := ⟨[], call 14 pushName [arg 1, arg 2] 8⟩
private def code : List Code := [bb0,bb1,bb2,bb3,bb4,bb5,bb6,bb7,⟨[], .ret⟩,⟨[], .stop⟩]

def check (image : Array String) : Bool := capture.check image && decide (compile capture.text = some code)

private def readRef (s : Store) : Val → Option Val
  | .ref r p => sub (s r) p
  | _ => none

private def unit : Val := .node "()" []

private def service (name : String) (args : List Val) (s : Store) : Option (Val × Store) :=
  if name = derefName then
    match args with
    | [r@(.ref _ _)] => do
      let .node "slice" _ ← readRef s r | none
      return (r,s)
    | _ => none
  else if name = lastName then
    match args with
    | [r@(.ref root path)] => do
      let .node "slice" items ← readRef s r | none
      return (if items.isEmpty then .node "None" []
        else .node "Some" [.ref root (path ++ [items.length - 1])], s)
    | _ => none
  else if name = satName then
    match args with | [.nat a,.nat b] => some (.nat (min u32Max (a + b)), s) | _ => none
  else if name = maxName then
    match args with | [.nat a,.nat b] => some (.nat (max a b), s) | _ => none
  else if name = pushName then
    match args with
    | [.ref root [], value] => do
      let .node "slice" fields := s root | none
      return (unit, s.set root (.node "slice" (fields ++ [value])))
    | _ => none
  else none

def world : World := ⟨fun tag => if tag = "Some" then 1 else 0, fun _ => none, service⟩

private def enter (s : Store) (buffer incoming : Val) : Store :=
  (((s.set 20 buffer).set 0 unit).set 1 (.ref 20 [])).set 2 incoming

private def observe (t : Store) : Val × Val := (t 0,t 20)

def invoke (image : Array String) (s : Store) (target incoming : Val) : Option (Val × Store) := do
  if !capture.check image then none else
    let .ref r path := target | none
    let buffer ← sub (s r) path
    let code ← compile capture.text
    let t ← run world code 8 0 (enter s buffer incoming)
    return (t 0, s.set r (← put (t 20) (s r) path))

/-- Use a concrete successor edge once, keeping recursive runner reduction
out of the proof of the individual block. -/
theorem advanceRun {w g k pc n b s t} (found : g[pc]? = some b) (live : b.last ≠ .ret)
    (step : advance w b s = some (n,t)) : run w g (k + 1) pc s = run w g k n t := by
  obtain ⟨u, done, stepped⟩ := Option.bind_eq_some_iff.mp step
  simp [run, found, done, live, stepped]

@[local simp] private theorem setSame (s : Store) (n : Nat) (v : Val) : s.set n v n = v := by
  simp [Store.set]

@[local simp] private theorem setOther (s : Store) {n m : Nat} (v : Val) (ne : m ≠ n) :
    s.set n v m = s m := by simp [Store.set, ne]

private def lastState (s : Store) (rest : List Interval) : Store :=
  let afterDeref := s.set 4 (.ref 20 [])
  (afterDeref.set 3 (.node "Some" [.ref 20 [rest.length]])).set 5 (.nat 1)

private theorem enterLast (s : Store) (rest : List Interval) (last incoming : Interval) :
    let t := enter s (CharSets.vector (last :: rest).reverse) (CharSets.interval incoming)
    run world code 8 0 t = run world code 5 3 (lastState t rest) := by
  intro t
  have moved0 : advance world bb0 t = some (1, t.set 4 (.ref 20 [])) := rfl
  have moved1 : advance world bb1 (t.set 4 (.ref 20 [])) =
      some (2, (t.set 4 (.ref 20 [])).set 3 (.node "Some" [.ref 20 [rest.length]])) := by
    simp [advance, bb1, assignAll, End.next, Arg.eval, load, store, locate, put, sub, arg,
      call, world, service, derefName, lastName, readRef, t, enter, CharSets.vector]
  have moved2 : advance world bb2 ((t.set 4 (.ref 20 [])).set 3 (.node "Some" [.ref 20 [rest.length]])) =
      some (3, lastState t rest) := rfl
  rw [advanceRun (pc := 0) (k := 7) rfl (by decide) moved0,
    advanceRun (pc := 1) (k := 6) rfl (by decide) moved1,
    advanceRun (pc := 2) (k := 5) rfl (by decide) moved2]

private theorem replace_last (rest : List Interval) (last : Interval) (hi : Nat) :
    put (.nat hi) (CharSets.vector (rest.reverse ++ [last])) [rest.length, 1] =
      some (CharSets.vector (rest.reverse ++ [⟨last.lo, hi⟩])) := by
  simp [CharSets.vector, put, CharSets.interval]

private def adjacentState (t : Store) (rest : List Interval) (last incoming : Interval) : Store :=
  (((t.set 6 (.ref 20 [rest.length])).set 8 (.nat incoming.lo)).set 10 (.nat last.hi)).set 9
    (.nat (saturatingSuccessor u32Max last.hi))

private theorem read_endpoints (s : Store) (rest : List Interval) (last incoming : Interval) :
    let t := lastState (enter s (CharSets.vector (last :: rest).reverse) (CharSets.interval incoming)) rest
    advance world bb3 t = some (4, adjacentState t rest last incoming) := by
  intro t
  simp [advance, bb3, assignAll, End.next, Arg.eval, Rhs.eval, load, store, locate, walk, put, sub,
    copy, arg, call, world, service, derefName, lastName, satName, t, lastState, enter,
    CharSets.vector, CharSets.interval, adjacentState, saturatingSuccessor]

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

private theorem observe_exact (s : Store) (acc : List Interval) (incoming : Interval) :
    (run world code 8 0 (enter s (CharSets.vector acc.reverse) (CharSets.interval incoming))).map observe =
      some (unit, CharSets.vector (pushMerged u32Max acc incoming).reverse) := by
  cases acc with
  | nil => rfl
  | cons last rest =>
    let t := lastState (enter s (CharSets.vector (last :: rest).reverse) (CharSets.interval incoming)) rest
    let u := adjacentState t rest last incoming
    rw [enterLast, advanceRun (pc := 3) (k := 4) rfl (by decide) (read_endpoints _ _ _ _)]
    by_cases h : incoming.lo ≤ saturatingSuccessor u32Max last.hi
    · let v := u.set 7 (.bool true)
      let m := max last.hi incoming.hi
      let v6 := ((v.set 12 (.nat last.hi)).set 13 (.nat incoming.hi)).set 11 (.nat m)
      have adjacent : advance world bb4 u = some (5,v) := by
        simp [advance, bb4, assignAll, End.next, Arg.eval, Rhs.eval, load, store, locate, put, sub,
          arg, u, v, adjacentState, binaryValue, compareUnsigned, binary, truth, h]
      have extend : advance world bb5 v = some (6, v6) := by
        simp [advance, bb5, assignAll, End.next, Arg.eval, Rhs.eval, load, store, locate, walk, put, sub,
          copy, arg, call, world, service, derefName, lastName, satName, maxName, v6, v, u, t, m,
          adjacentState, lastState, enter, CharSets.vector, CharSets.interval]
      have storeHi : advance world bb6 v6 =
          some (8, v6.set 20 (CharSets.vector (⟨last.lo, m⟩ :: rest).reverse)) := by
        simp [advance, bb6, assignAll, End.next, Arg.eval, Rhs.eval, load, store, locate, walk, sub,
          arg, v6, v, u, t, adjacentState, lastState, enter, replace_last]
      rw [advanceRun (pc := 4) (k := 3) rfl (by decide) adjacent,
        advanceRun (pc := 5) (k := 2) rfl (by decide) extend,
        advanceRun (pc := 6) (k := 1) rfl (by decide) storeHi]
      simp [run, code, assignAll, observe, pushMerged, h]
      exact ⟨rfl, rfl⟩
    · let v := u.set 7 (.bool false)
      have separate : advance world bb4 u = some (7,v) := by
        simp [advance, bb4, assignAll, End.next, Arg.eval, Rhs.eval, load, store, locate, put, sub,
          arg, u, v, adjacentState, binaryValue, compareUnsigned, binary, truth, h]
      have appended : advance world bb7 v =
          some (8, (v.set 20 (CharSets.vector (incoming :: last :: rest).reverse)).set 14 unit) := by
        simp [advance, bb7, assignAll, End.next, Arg.eval, Rhs.eval, load, store, locate, put, sub,
          arg, call, world, service, derefName, lastName, satName, maxName, pushName, v, u, t,
          adjacentState, lastState, enter, CharSets.vector]
      rw [advanceRun (pc := 4) (k := 3) rfl (by decide) separate,
        advanceRun (pc := 7) (k := 2) rfl (by decide) appended]
      simp [run, code, assignAll, observe, pushMerged, h]
      rfl

/-- A successful invocation publishes the updated vector through exactly the
input path. The helper frame itself stays local to the call. -/
theorem exact (image : Array String) (s : Store) (r : Nat) (path : List Nat)
    (acc : List Interval) (incoming : Interval) (admitted : check image = true)
    (held : sub (s r) path = some (CharSets.vector acc.reverse)) :
    invoke image s (.ref r path) (CharSets.interval incoming) =
      (put (CharSets.vector (pushMerged u32Max acc incoming).reverse) (s r) path).map
        (fun owner => (unit, s.set r owner)) := by
  have gates := Bool.and_eq_true_iff.mp admitted
  simp only [invoke, gates.1, Bool.not_true, Bool.false_eq_true, ite_false, held,
    of_decide_eq_true gates.2]
  have out := observe_exact s acc incoming
  cases ran : run world code 8 0 (enter s (CharSets.vector acc.reverse) (CharSets.interval incoming)) with
  | none => simp [ran] at out
  | some t =>
    have values : t 0 = unit ∧ t 20 = CharSets.vector (pushMerged u32Max acc incoming).reverse := by
      simpa [ran, observe] using out
    change (do
      let final ← run world code 8 0 (enter s (CharSets.vector acc.reverse) (CharSets.interval incoming))
      let owner ← put (final 20) (s r) path
      pure (final 0, s.set r owner)) = _
    rw [ran]
    change (do
      let owner ← put (t 20) (s r) path
      pure (t 0, s.set r owner)) = _
    rw [values.1, values.2]
    cases put (CharSets.vector (pushMerged u32Max acc incoming).reverse) (s r) path <;> rfl

theorem exact_root (image : Array String) (s : Store) (r : Nat) (acc : List Interval)
    (incoming : Interval) (admitted : check image = true)
    (held : s r = CharSets.vector acc.reverse) :
    invoke image s (.ref r []) (CharSets.interval incoming) =
      some (.node "()" [], s.set r (CharSets.vector (pushMerged u32Max acc incoming).reverse)) := by
  rw [exact _ _ _ _ _ _ admitted (by simpa [sub] using held)]
  rfl

end RegexRel.OneReader.PushMerged
