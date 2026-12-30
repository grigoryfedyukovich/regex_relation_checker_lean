import RegexRel.OneReader.CharSets
import RegexRel.RustCharsetSubtract
import RegexRel.RustCharsetPrimitives

/-! Execute the pinned CharSet subtraction loop at the logical vector boundary.
An iterator keeps its original vector path and advances a logical index. -/
namespace RegexRel.OneReader.Subtraction

open LinkedBodies (Capture)
open RustCharsetNormalize (Bounded saturatingSuccessor)
open RustCharsetPrimitives (u32Max)

def capture : Capture := ⟨30460, 30531,
  "fn charset::<impl at src/charset.rs:26:1: 26:13>::subtract(_1: &CharSet, _2: &CharSet) -> CharSet {",
  [([],
    "_3 = Vec::<Interval>::new() -> [return: bb1, unwind unreachable];"),
   (["_5 = &((*_1).0: std::vec::Vec<charset::Interval>);"],
    "_4 = <&Vec<Interval> as IntoIterator>::into_iter(move _5) -> [return: bb2, unwind unreachable];"),
   (["_6 = move _4;"],
    "goto -> bb3;"),
   (["_8 = &mut _6;"],
    "_7 = <std::slice::Iter<'_, Interval> as Iterator>::next(copy _8) -> [return: bb4, unwind unreachable];"),
   (["_9 = discriminant(_7);"],
    "switchInt(move _9) -> [0: bb7, 1: bb6, otherwise: bb5];"),
   ([],
    "unreachable;"),
   (["_10 = copy ((_7 as Some).0: &charset::Interval);", "_11 = copy ((*_10).0: u32);", "_13 = &((*_2).0: std::vec::Vec<charset::Interval>);"],
    "_12 = <&Vec<Interval> as IntoIterator>::into_iter(move _13) -> [return: bb8, unwind unreachable];"),
   (["_50 = move _3;", "_0 = CharSet { intervals: move _50 };"],
    "return;"),
   (["_14 = move _12;"],
    "goto -> bb9;"),
   (["_16 = &mut _14;"],
    "_15 = <std::slice::Iter<'_, Interval> as Iterator>::next(copy _16) -> [return: bb10, unwind unreachable];"),
   (["_17 = discriminant(_15);"],
    "switchInt(move _17) -> [0: bb20, 1: bb11, otherwise: bb5];"),
   (["_18 = copy ((_15 as Some).0: &charset::Interval);", "_20 = copy ((*_18).1: u32);", "_21 = copy _11;", "_19 = Lt(move _20, move _21);"],
    "switchInt(move _19) -> [0: bb12, otherwise: bb9];"),
   (["_23 = copy ((*_18).0: u32);", "_24 = copy ((*_10).1: u32);", "_22 = Gt(move _23, move _24);"],
    "switchInt(move _22) -> [0: bb13, otherwise: bb9];"),
   (["_26 = copy ((*_18).0: u32);", "_27 = copy _11;", "_25 = Gt(move _26, move _27);"],
    "switchInt(move _25) -> [0: bb17, otherwise: bb14];"),
   (["_29 = &mut _3;", "_31 = copy _11;", "_33 = copy ((*_18).0: u32);", "_34 = SubWithOverflow(copy _33, const 1_u32);"],
    "assert(!move (_34.1: bool), \"attempt to compute `{} - {}`, which would overflow\", move _33, const 1_u32) -> [success: bb15, unwind unreachable];"),
   (["_32 = move (_34.0: u32);"],
    "_30 = Interval::new(move _31, move _32) -> [return: bb16, unwind unreachable];"),
   ([],
    "_28 = Vec::<Interval>::push(move _29, move _30) -> [return: bb17, unwind unreachable];"),
   (["_36 = copy _11;", "_38 = copy ((*_18).1: u32);"],
    "_37 = core::num::<impl u32>::saturating_add(move _38, const 1_u32) -> [return: bb18, unwind unreachable];"),
   ([],
    "_35 = <u32 as Ord>::max(move _36, move _37) -> [return: bb19, unwind unreachable];"),
   (["_11 = move _35;", "_40 = copy _11;", "_41 = copy ((*_10).1: u32);", "_39 = Gt(move _40, move _41);"],
    "switchInt(move _39) -> [0: bb9, otherwise: bb20];"),
   (["_43 = copy _11;", "_44 = copy ((*_10).1: u32);", "_42 = Le(move _43, move _44);"],
    "switchInt(move _42) -> [0: bb3, otherwise: bb21];"),
   (["_46 = &mut _3;", "_48 = copy _11;", "_49 = copy ((*_10).1: u32);"],
    "_47 = Interval::new(move _48, move _49) -> [return: bb22, unwind unreachable];"),
   ([],
    "_45 = Vec::<Interval>::push(move _46, move _47) -> [return: bb3, unwind unreachable];")]⟩

private def localArg (n : Nat) (path : List Step := []) : Arg := .at ⟨n, path⟩
private def call (n : Nat) (callee : String) (args : List Arg) (next : Nat) : End :=
  .call ⟨n, []⟩ callee args next
private def copy (n src : Nat) (path : List Step := []) : Loc × Rhs :=
  (⟨n, []⟩, .use (localArg src path))
private def borrow (n src : Nat) (path : List Step := []) : Loc × Rhs :=
  (⟨n, []⟩, .ref ⟨src, path⟩)
private def disc (n src : Nat) : Loc × Rhs := (⟨n, []⟩, .disc ⟨src, []⟩)
private def cmp (n : Nat) (op : String) (left right : Nat) : Loc × Rhs :=
  (⟨n, []⟩, .op op [localArg left, localArg right])
private def choice (n no yes : Nat) : End := .switch (localArg n) [(0, no)] (some yes)

private def newName := "Vec::<Interval>::new"
private def intoName := "<&Vec<Interval> as IntoIterator>::into_iter"
private def nextName := "<std::slice::Iter<'_, Interval> as Iterator>::next"
private def intervalName := "Interval::new"
private def pushName := "Vec::<Interval>::push"
private def satName := "core::num::<impl u32>::saturating_add"
private def maxName := "<u32 as Ord>::max"

private def bb0 : Code := ⟨[], call 3 newName [] 1⟩
private def bb1 : Code := ⟨[borrow 5 1 [.deref, .field 0]], call 4 intoName [localArg 5] 2⟩
private def bb2 : Code := ⟨[copy 6 4], .goto 3⟩
private def bb3 : Code := ⟨[borrow 8 6], call 7 nextName [localArg 8] 4⟩
private def bb4 : Code := ⟨[disc 9 7], .switch (localArg 9) [(0, 7), (1, 6)] (some 5)⟩
private def bb5 : Code := ⟨[], .stop⟩
private def bb6 : Code :=
  ⟨[copy 10 7 [.variant "Some", .field 0], copy 11 10 [.deref, .field 0],
    borrow 13 2 [.deref, .field 0]], call 12 intoName [localArg 13] 8⟩
private def bb7 : Code :=
  ⟨[copy 50 3, (⟨0, []⟩, .make "CharSet" [localArg 50])], .ret⟩
private def bb8 : Code := ⟨[copy 14 12], .goto 9⟩
private def bb9 : Code := ⟨[borrow 16 14], call 15 nextName [localArg 16] 10⟩
private def bb10 : Code := ⟨[disc 17 15], .switch (localArg 17) [(0, 20), (1, 11)] (some 5)⟩
private def bb11 : Code :=
  ⟨[copy 18 15 [.variant "Some", .field 0], copy 20 18 [.deref, .field 1],
    copy 21 11, cmp 19 "Lt" 20 21], choice 19 12 9⟩
private def bb12 : Code :=
  ⟨[copy 23 18 [.deref, .field 0], copy 24 10 [.deref, .field 1], cmp 22 "Gt" 23 24], choice 22 13 9⟩
private def bb13 : Code :=
  ⟨[copy 26 18 [.deref, .field 0], copy 27 11, cmp 25 "Gt" 26 27], choice 25 17 14⟩
private def bb14 : Code :=
  ⟨[borrow 29 3, copy 31 11, copy 33 18 [.deref, .field 0],
    (⟨34, []⟩, .wordOp "SubWithOverflow" 32 (localArg 33) (.nat 1))],
    .check false (localArg 34 [.field 1]) 15⟩
private def bb15 : Code :=
  ⟨[copy 32 34 [.field 0]], call 30 intervalName [localArg 31, localArg 32] 16⟩
private def bb16 : Code := ⟨[], call 28 pushName [localArg 29, localArg 30] 17⟩
private def bb17 : Code :=
  ⟨[copy 36 11, copy 38 18 [.deref, .field 1]], call 37 satName [localArg 38, .nat 1] 18⟩
private def bb18 : Code := ⟨[], call 35 maxName [localArg 36, localArg 37] 19⟩
private def bb19 : Code :=
  ⟨[copy 11 35, copy 40 11, copy 41 10 [.deref, .field 1], cmp 39 "Gt" 40 41], choice 39 9 20⟩
private def bb20 : Code :=
  ⟨[copy 43 11, copy 44 10 [.deref, .field 1], cmp 42 "Le" 43 44], choice 42 3 21⟩
private def bb21 : Code :=
  ⟨[borrow 46 3, copy 48 11, copy 49 10 [.deref, .field 1]],
    call 47 intervalName [localArg 48, localArg 49] 22⟩
private def bb22 : Code := ⟨[], call 45 pushName [localArg 46, localArg 47] 3⟩

def code : List Code :=
  [bb0, bb1, bb2, bb3, bb4, bb5, bb6, bb7, bb8, bb9, bb10, bb11, bb12, bb13, bb14, bb15, bb16,
    bb17, bb18, bb19, bb20, bb21, bb22]

def check (image : Array String) : Bool :=
  capture.check image && decide (compile capture.text = some code)

private def iterator (root : Nat) (path : List Nat) (i : Nat) : Val :=
  .node "Iter" [.ref root path, .nat i]
private def intervalRef (root index : Nat) : Val := .ref root [0, index]
private def noneValue : Val := .node "None" []
private def someValue (r : Val) : Val := .node "Some" [r]

private def readRef (s : Store) : Val → Option Val
  | .ref r p => sub (s r) p
  | _ => none

private def service (name : String) (args : List Val) (s : Store) : Option (Val × Store) :=
  if name = newName then
    match args with | [] => some (CharSets.vector [], s) | _ => none
  else if name = intoName then
    match args with
    | [r@(.ref root path)] => do
      let .node "slice" _ ← readRef s r | none
      return (iterator root path 0, s)
    | _ => none
  else if name = nextName then
    match args with
    | [.ref owner []] => do
      let .node "Iter" [.ref root path, .nat index] := s owner | none
      let .node "slice" items ← sub (s root) path | none
      match items[index]? with
      | none => some (noneValue, s)
      | some _ => some (someValue (.ref root (path ++ [index])), s.set owner (iterator root path (index + 1)))
    | _ => none
  else if name = intervalName then
    match args with | [.nat lo, .nat hi] => some (CharSets.interval ⟨lo, hi⟩, s) | _ => none
  else if name = pushName then
    match args with
    | [.ref r [], v] => do
      let .node "slice" items := s r | none
      return (.node "()" [], s.set r (.node "slice" (items ++ [v])))
    | _ => none
  else if name = satName then
    match args with | [.nat left, .nat right] => some (.nat (min u32Max (left + right)), s) | _ => none
  else if name = maxName then
    match args with | [.nat left, .nat right] => some (.nat (max left right), s) | _ => none
  else none

def world : World := ⟨fun tag => if tag = "Some" then 1 else 0, fun _ => none, service⟩

def frame (s : Store) (left right : List Interval) : Store :=
  (((s.set 60 (CharSets.charset left)).set 61 (CharSets.charset right)).set 1 (.ref 60 [])).set 2 (.ref 61 [])

def fuel (left right : List Interval) : Nat := 6 + left.length * (9 + 11 * right.length)

def runChecked (image : Array String) (s : Store) (left right : List Interval) : Option Val :=
  if capture.check image then (compile capture.text).bind fun g =>
    (run world g (fuel left right) 0 (frame s left right)).map (· 0)
  else none

private inductive Walk : Nat → Nat → Store → Nat → Store → Prop where
  | stay : Walk 0 pc s pc s
  | step (found : code[pc]? = some b) (live : b.last ≠ .ret)
      (moved : advance world b s = some (next,t)) (tail : Walk n next t goal u) :
      Walk (n + 1) pc s goal u

private theorem Walk.append (front : Walk n pc s mid t) (back : Walk m mid t dst u) :
    Walk (n + m) pc s dst u := by
  induction front with
  | stay => simpa using back
  | step found live moved tail ih =>
    rw [Nat.add_right_comm _ 1 m]
    exact .step found live moved (ih back)

private theorem Walk.run_eq (path : Walk n pc s dst t) (remaining : Nat) :
    run world code (n + remaining) pc s = run world code remaining dst t := by
  induction path with
  | stay => simp
  | step found live moved tail ih =>
    obtain ⟨u, assignment, stop⟩ := Option.bind_eq_some_iff.mp moved
    rw [Nat.add_right_comm _ 1 remaining]
    simp [run, found, live, assignment, stop, ih]

private def Arrives (bound pc : Nat) (s : Store) (dst : Nat) (post : Store → Prop) : Prop :=
  ∃ n t, Walk n pc s dst t ∧ n ≤ bound ∧ post t

private theorem Arrives.then (first : Arrives a pc s mid P)
    (next : ∀ t, P t → Arrives b mid t dst Q) :
    Arrives (a + b) pc s dst Q := by
  obtain ⟨n,t,path,hn,post⟩ := first
  obtain ⟨m,u,tail,hm,fact⟩ := next t post
  exact ⟨n+m,u,path.append tail,Nat.add_le_add hn hm,fact⟩

private theorem Arrives.mono (path : Arrives a pc s dst P) (le : a ≤ b) : Arrives b pc s dst P := by
  obtain ⟨n,t,walk,hn,post⟩ := path
  exact ⟨n,t,walk,Nat.le_trans hn le,post⟩

private def Fixed (left right : List Interval) (s : Store) : Prop :=
  s 1 = .ref 60 [] ∧ s 2 = .ref 61 [] ∧ s 60 = CharSets.charset left ∧ s 61 = CharSets.charset right

private def Outer (left right : List Interval) (i : Nat) (output : List Interval) (s : Store) : Prop :=
  Fixed left right s ∧ s 6 = iterator 60 [0] i ∧ s 3 = CharSets.vector output

private def Inner (left right : List Interval) (i j cursor : Nat)
    (output : List Interval) (s : Store) : Prop :=
  Outer left right (i + 1) output s ∧ s 10 = intervalRef 60 i ∧ s 11 = .nat cursor ∧
    s 14 = iterator 61 [0] j

@[local simp] private theorem setSame (s : Store) (n : Nat) (v : Val) : s.set n v n = v := by
  simp [Store.set]

@[local simp] private theorem setOther (s : Store) {n m : Nat} (v : Val) (h : m ≠ n) :
    s.set n v m = s m := by simp [Store.set, h]

set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

macro "hop" b:ident "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Walk.step (b := $b) rfl (by decide) (by
    unfold $b
    simp [advance, assignAll, End.next, Arg.eval, Rhs.eval, load, store, locate, walk, sub, put,
      localArg, call, copy, borrow, disc, cmp, choice, world, service, newName, intoName, nextName,
      intervalName, pushName, satName, maxName, readRef, noneValue, someValue,
      CharSets.charset, CharSets.vector, binaryValue, compareUnsigned, binary, truth, $facts,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_))

private theorem setup (left right : List Interval) (s : Store) :
    Arrives 3 0 (frame s left right) 3 (Outer left right 0 []) := by
  refine ⟨3, ?walkEnd1, ?walkPath1, by decide, ?walkPost1⟩
  case walkPath1 =>
    hop bb0 [frame]
    hop bb1 [frame]
    hop bb2 [frame]
    exact .stay
  case walkPost1 =>
    simp [Outer, Fixed, CharSets.charset, CharSets.vector]

private theorem sourceDone (left right : List Interval) (i : Nat) (acc : List Interval)
    (s : Store) (held : Outer left right i acc s) (nothing : left[i]? = none) :
    Arrives 2 3 s 7 (fun t => t 3 = CharSets.vector acc) := by
  simp only [Outer, Fixed, CharSets.charset, CharSets.vector, iterator] at held
  obtain ⟨⟨a,b,l,r⟩,outputIter,buffer⟩ := held
  refine ⟨2, ?walkEnd2, ?walkPath2, by decide, ?walkPost2⟩
  case walkPath2 =>
    hop bb3 [outputIter, l, nothing]
    hop bb4 []
    exact .stay
  case walkPost2 =>
    simpa [CharSets.vector] using buffer

private theorem sourceStart (left right : List Interval) (i : Nat) (acc : List Interval)
    (s : Store) (held : Outer left right i acc s) (current : Interval)
    (found : left[i]? = some current) :
    Arrives 4 3 s 9 (Inner left right i 0 current.lo acc) := by
  simp only [Outer, Fixed, CharSets.charset, CharSets.vector, iterator] at held
  obtain ⟨⟨a,b,l,r⟩,outputIter,buffer⟩ := held
  refine ⟨4, ?walkEnd3, ?walkPath3, by decide, ?walkPost3⟩
  case walkPath3 =>
    hop bb3 [outputIter, l, found]
    hop bb4 []
    hop bb6 [l, found, b, r, CharSets.interval]
    hop bb8 []
    exact .stay
  case walkPost3 =>
    simp [Inner, Outer, Fixed, a, b, l, r, buffer, intervalRef, iterator,
      CharSets.charset, CharSets.vector]

private theorem finishing (left right : List Interval) (i j cursor : Nat)
    (acc : List Interval) (s : Store) (held : Inner left right i j cursor acc s)
    (cur : Interval) (found : left[i]? = some cur) :
    Arrives 3 20 s 3 (Outer left right (i + 1) (acc ++ RustCharsetSubtract.remainder cursor cur.hi)) := by
  simp only [Inner, Outer, Fixed, CharSets.charset, CharSets.vector, iterator, intervalRef] at held
  obtain ⟨⟨⟨a,b,l,r⟩,sourceIt,buffer⟩,sourceRef,cursorHeld,removeIt⟩ := held
  by_cases emit : cursor ≤ cur.hi
  · refine ⟨3, ?walkEnd4, ?walkPath4, by decide, ?walkPost4⟩
    case walkPath4 =>
      hop bb20 [cursorHeld, sourceRef, l, found, CharSets.interval, emit]
      hop bb21 [cursorHeld, sourceRef, l, found, CharSets.interval]
      hop bb22 [buffer]
      exact .stay
    case walkPost4 =>
      simp [Outer, Fixed, a, b, l, r, sourceIt, iterator, CharSets.vector, CharSets.charset,
        RustCharsetSubtract.remainder, emit, CharSets.interval]
  · refine ⟨1, ?walkEnd5, ?walkPath5, by decide, ?walkPost5⟩
    case walkPath5 =>
      hop bb20 [cursorHeld, sourceRef, l, found, CharSets.interval, emit]
      exact .stay
    case walkPost5 =>
      simp [Outer, Fixed, a, b, l, r, sourceIt, buffer, iterator, CharSets.vector, CharSets.charset,
        RustCharsetSubtract.remainder, emit]

private theorem removeDone (left right : List Interval) (i j cursor : Nat)
    (acc : List Interval) (s : Store) (held : Inner left right i j cursor acc s)
    (nothing : right[j]? = none) :
    Arrives 2 9 s 20 (Inner left right i j cursor acc) := by
  simp only [Inner, Outer, Fixed, CharSets.charset, CharSets.vector, iterator, intervalRef] at held
  obtain ⟨⟨⟨a,b,l,r⟩,sourceIt,buffer⟩,sourceRef,cursorHeld,removeIt⟩ := held
  refine ⟨2, ?walkEnd6, ?walkPath6, by decide, ?walkPost6⟩
  case walkPath6 =>
    hop bb9 [removeIt, r, nothing]
    hop bb10 []
    exact .stay
  case walkPost6 =>
    simp [Inner, Outer, Fixed, a, b, l, r, sourceIt, buffer, sourceRef, cursorHeld, removeIt,
      iterator, intervalRef, CharSets.vector, CharSets.charset]

private def Item (left right : List Interval) (i j cursor : Nat)
    (acc : List Interval) (s : Store) : Prop :=
  Inner left right i (j + 1) cursor acc s ∧ s 15 = someValue (intervalRef 61 j)

private theorem removeStart (left right : List Interval) (i j cursor : Nat)
    (acc : List Interval) (s : Store) (held : Inner left right i j cursor acc s)
    (removed : Interval) (found : right[j]? = some removed) :
    Arrives 2 9 s 11 (Item left right i j cursor acc) := by
  simp only [Inner, Outer, Fixed, CharSets.charset, CharSets.vector, iterator, intervalRef] at held
  obtain ⟨⟨⟨a,b,l,r⟩,sourceIt,buffer⟩,sourceRef,cursorHeld,removeIt⟩ := held
  refine ⟨2, ?walkEnd7, ?walkPath7, by decide, ?walkPost7⟩
  case walkPath7 =>
    hop bb9 [removeIt, r, found]
    hop bb10 []
    exact .stay
  case walkPost7 =>
    simp [Item, Inner, Outer, Fixed, a, b, l, r, sourceIt, buffer, sourceRef, cursorHeld,
      iterator, intervalRef, someValue, CharSets.vector, CharSets.charset]

private def Compare (left right : List Interval) (i j cursor : Nat)
    (acc : List Interval) (s : Store) : Prop :=
  Inner left right i (j + 1) cursor acc s ∧ s 18 = intervalRef 61 j

private theorem below (left right : List Interval) (i j cursor : Nat)
    (acc : List Interval) (s : Store) (held : Item left right i j cursor acc s)
    (removed : Interval) (found : right[j]? = some removed) :
    Arrives 1 11 s (if removed.hi < cursor then 9 else 12) (Compare left right i j cursor acc) := by
  simp only [Item, someValue, intervalRef] at held
  obtain ⟨held,item⟩ := held
  simp only [Inner, Outer, Fixed, CharSets.charset, CharSets.vector, iterator, intervalRef] at held
  obtain ⟨⟨⟨a,b,l,r⟩,sourceIt,buffer⟩,sourceRef,cursorHeld,removeIt⟩ := held
  by_cases h : removed.hi < cursor
  · rw [ite_eq_left h]
    refine ⟨1, ?walkEnd8, ?walkPath8, by decide, ?walkPost8⟩
    case walkPath8 =>
      hop bb11 [item, r, found, cursorHeld, CharSets.interval, h]
      exact .stay
    case walkPost8 =>
      simp [Compare, Inner, Outer, Fixed, a, b, l, r, sourceIt, buffer, sourceRef, cursorHeld, removeIt,
        iterator, intervalRef, CharSets.vector, CharSets.charset]
  · rw [ite_eq_right h]
    refine ⟨1, ?walkEnd9, ?walkPath9, by decide, ?walkPost9⟩
    case walkPath9 =>
      hop bb11 [item, r, found, cursorHeld, CharSets.interval, h]
      exact .stay
    case walkPost9 =>
      simp [Compare, Inner, Outer, Fixed, a, b, l, r, sourceIt, buffer, sourceRef, cursorHeld, removeIt,
        iterator, intervalRef, CharSets.vector, CharSets.charset]

private theorem above (left right : List Interval) (i j cursor : Nat)
    (acc : List Interval) (s : Store) (held : Compare left right i j cursor acc s)
    (current removed : Interval) (currentFound : left[i]? = some current)
    (found : right[j]? = some removed) :
    Arrives 1 12 s (if current.hi < removed.lo then 9 else 13) (Compare left right i j cursor acc) := by
  simp only [Compare, intervalRef] at held
  obtain ⟨held,item⟩ := held
  simp only [Inner, Outer, Fixed, CharSets.charset, CharSets.vector, iterator, intervalRef] at held
  obtain ⟨⟨⟨a,b,l,r⟩,sourceIt,buffer⟩,sourceRef,cursorHeld,removeIt⟩ := held
  by_cases h : current.hi < removed.lo
  · rw [ite_eq_left h]
    refine ⟨1, ?walkEnd10, ?walkPath10, by decide, ?walkPost10⟩
    case walkPath10 =>
      hop bb12 [item, sourceRef, r, l, found, currentFound, CharSets.interval, h]
      exact .stay
    case walkPost10 =>
      simp [Compare, Inner, Outer, Fixed, a, b, l, r, sourceIt, buffer, sourceRef, cursorHeld, removeIt,
        iterator, intervalRef, CharSets.vector, CharSets.charset, item]
  · rw [ite_eq_right h]
    refine ⟨1, ?walkEnd11, ?walkPath11, by decide, ?walkPost11⟩
    case walkPath11 =>
      hop bb12 [item, sourceRef, r, l, found, currentFound, CharSets.interval, h]
      exact .stay
    case walkPost11 =>
      simp [Compare, Inner, Outer, Fixed, a, b, l, r, sourceIt, buffer, sourceRef, cursorHeld, removeIt,
        iterator, intervalRef, CharSets.vector, CharSets.charset, item]

private def leading (cursor : Nat) (removed : Interval) : List Interval :=
  if cursor < removed.lo then [⟨cursor, removed.lo - 1⟩] else []

private theorem predecessor_word (width p : Nat) (pos : 0 < p) (bound : p < 2 ^ width)
    (enabled : width ∈ [8, 16, 32, 64, 128]) (below : 1 < (2 : Nat) ^ width) :
    wordBinary "SubWithOverflow" width p 1 = some (.node "" [.nat (p - 1), .bool false]) := by
  have remains : p - 1 < 2 ^ width := by omega
  have step : p + 2 ^ width - 1 = p - 1 + 2 ^ width := by omega
  have modulo : (p + 2 ^ width - 1) % (2 ^ width) = p - 1 := by
    rw [step, Nat.add_mod_right, Nat.mod_eq_of_lt remains]
  have noBorrow : ¬ p < 1 := by omega
  simp [wordBinary, enabled, bound, below, modulo, noBorrow]

private theorem emission (left right : List Interval) (i j cursor : Nat)
    (acc : List Interval) (s : Store) (held : Compare left right i j cursor acc s)
    (removed : Interval) (found : right[j]? = some removed)
    (bounded : removed.lo ≤ u32Max) :
    Arrives 4 13 s 17 (Compare left right i j cursor (acc ++ leading cursor removed)) := by
  simp only [Compare, intervalRef] at held
  obtain ⟨held,item⟩ := held
  simp only [Inner, Outer, Fixed, CharSets.charset, CharSets.vector, iterator, intervalRef] at held
  obtain ⟨⟨⟨a,b,l,r⟩,sourceIt,buffer⟩,sourceRef,cursorHeld,removeIt⟩ := held
  by_cases h : cursor < removed.lo
  · have positive : 0 < removed.lo := by omega
    have bound : removed.lo < 2 ^ 32 := by change removed.lo ≤ 4294967295 at bounded; omega
    have pred := predecessor_word 32 removed.lo positive bound (by decide) (by decide)
    refine ⟨4, ?walkEnd12, ?walkPath12, by decide, ?walkPost12⟩
    case walkPath12 =>
      hop bb13 [item, r, found, cursorHeld, CharSets.interval, h]
      hop bb14 [item, r, found, cursorHeld, CharSets.interval, pred]
      hop bb15 []
      hop bb16 [buffer]
      exact .stay
    case walkPost12 =>
      simp [Compare, Inner, Outer, Fixed, a, b, l, r, sourceIt, sourceRef, cursorHeld, removeIt,
        iterator, intervalRef, CharSets.vector, CharSets.charset, item, leading, h]
  · refine ⟨1, ?walkEnd13, ?walkPath13, by decide, ?walkPost13⟩
    case walkPath13 =>
      hop bb13 [item, r, found, cursorHeld, CharSets.interval, h]
      exact .stay
    case walkPost13 =>
      simp [Compare, Inner, Outer, Fixed, a, b, l, r, sourceIt, buffer, sourceRef, cursorHeld, removeIt,
        iterator, intervalRef, CharSets.vector, CharSets.charset, item, leading, h]

private def nextCursor (cursor : Nat) (removed : Interval) : Nat :=
  max cursor (saturatingSuccessor u32Max removed.hi)

private theorem bumped (left right : List Interval) (i j cursor : Nat)
    (acc : List Interval) (s : Store) (held : Compare left right i j cursor acc s)
    (current removed : Interval) (currentFound : left[i]? = some current)
    (found : right[j]? = some removed) :
    Arrives 3 17 s (if current.hi < nextCursor cursor removed then 20 else 9)
      (Inner left right i (j + 1) (nextCursor cursor removed) acc) := by
  simp only [Compare, intervalRef] at held
  obtain ⟨held,item⟩ := held
  simp only [Inner, Outer, Fixed, CharSets.charset, CharSets.vector, iterator, intervalRef] at held
  obtain ⟨⟨⟨a,b,l,r⟩,sourceIt,buffer⟩,sourceRef,cursorHeld,removeIt⟩ := held
  by_cases h : current.hi < nextCursor cursor removed
  · have test : (decide (current.hi < cursor) ||
          decide (current.hi < u32Max) && decide (current.hi < removed.hi + 1)) = true := by
      simpa [nextCursor, saturatingSuccessor] using decide_eq_true h
    rw [ite_eq_left h]
    refine ⟨3, ?walkEnd14, ?walkPath14, by decide, ?walkPost14⟩
    case walkPath14 =>
      hop bb17 [item, r, found, cursorHeld, CharSets.interval]
      hop bb18 []
      hop bb19 [sourceRef, l, currentFound, CharSets.interval, test]
      exact .stay
    case walkPost14 =>
      simp [Inner, Outer, Fixed, a, b, l, r, sourceIt, buffer, sourceRef, removeIt,
        iterator, intervalRef, CharSets.vector, CharSets.charset, nextCursor, saturatingSuccessor]
  · have test : (decide (current.hi < cursor) ||
          decide (current.hi < u32Max) && decide (current.hi < removed.hi + 1)) = false := by
      simpa [nextCursor, saturatingSuccessor] using decide_eq_false h
    rw [ite_eq_right h]
    refine ⟨3, ?walkEnd15, ?walkPath15, by decide, ?walkPost15⟩
    case walkPath15 =>
      hop bb17 [item, r, found, cursorHeld, CharSets.interval]
      hop bb18 []
      hop bb19 [sourceRef, l, currentFound, CharSets.interval, test]
      exact .stay
    case walkPost15 =>
      simp [Inner, Outer, Fixed, a, b, l, r, sourceIt, buffer, sourceRef, removeIt,
        iterator, intervalRef, CharSets.vector, CharSets.charset, nextCursor, saturatingSuccessor]

private theorem scan_suffix (left right : List Interval) (i : Nat) (current : Interval)
    (currentFound : left[i]? = some current) (rest : List Interval)
    (bounded : Bounded u32Max rest) :
    ∀ j cursor acc s, right.drop j = rest → Inner left right i j cursor acc s →
      Arrives (5 + 11 * rest.length) 9 s 3
        (Outer left right (i + 1) (acc ++ RustCharsetSubtract.scan u32Max current.hi cursor rest)) := by
  induction rest with
  | nil =>
    intro j cursor acc s suffix held
    have nothing : right[j]? = none := by
      have atZero : (right.drop j)[0]? = right[j]? := by
        simpa only [Nat.add_zero] using List.getElem?_drop (xs := right) (i := j) (j := 0)
      rw [← atZero, suffix]
      rfl
    exact (removeDone left right i j cursor acc s held nothing).then fun t live =>
      finishing left right i j cursor acc t live current currentFound
  | cons removed rest ih =>
    intro j cursor acc s suffix held
    have found : right[j]? = some removed := by
      have atZero : (right.drop j)[0]? = right[j]? := by
        simpa only [Nat.add_zero] using List.getElem?_drop (xs := right) (i := j) (j := 0)
      rw [← atZero, suffix]
      rfl
    have tailEq : right.drop (j + 1) = rest := by
      rw [← List.drop_drop, suffix]
      rfl
    have restBound : Bounded u32Max rest := fun x hx => bounded x (List.mem_cons_of_mem _ hx)
    have first := removeStart left right i j cursor acc s held removed found
    by_cases lower : removed.hi < cursor
    · have done := first.then fun t live =>
        below left right i j cursor acc t live removed found
      simp only [ite_eq_left lower] at done
      have tail := done.then fun t h =>
        ih restBound (j + 1) cursor acc t tailEq h.1
      have enough : (2 + 1 : Nat) + (5 + 11 * rest.length) ≤
          5 + 11 * (removed :: rest).length := by simp; omega
      simpa [RustCharsetSubtract.scan, lower] using tail.mono enough
    · have second := first.then fun t live => below left right i j cursor acc t live removed found
      simp only [ite_eq_right lower] at second
      by_cases upper : current.hi < removed.lo
      · have done := second.then fun t live =>
          above left right i j cursor acc t live current removed currentFound found
        simp only [ite_eq_left upper] at done
        have tail := done.then fun t h =>
          ih restBound (j + 1) cursor acc t tailEq h.1
        have enough : (2 + 1 + 1 : Nat) + (5 + 11 * rest.length) ≤
            5 + 11 * (removed :: rest).length := by simp; omega
        simpa [RustCharsetSubtract.scan, lower, upper] using tail.mono enough
      · have third := second.then fun t live =>
          above left right i j cursor acc t live current removed currentFound found
        simp only [ite_eq_right upper] at third
        have last := third.then fun t live => emission left right i j cursor acc t live removed found
          (Nat.le_trans (bounded removed (by simp)).1 (bounded removed (by simp)).2)
        have entered := last.then fun t live =>
          bumped left right i j cursor _ t live current removed currentFound found
        by_cases cross : current.hi < nextCursor cursor removed
        · simp only [ite_eq_left cross] at entered
          have tail := entered.then fun t live =>
            finishing left right i (j + 1) _ _ t live current currentFound
          have split : current.hi < cursor ∨ current.hi < saturatingSuccessor u32Max removed.hi := by
            simpa [nextCursor] using cross
          have noneLeft : RustCharsetSubtract.remainder (nextCursor cursor removed) current.hi = [] := by
            simp [RustCharsetSubtract.remainder, Nat.not_le_of_gt cross]
          have bound : (2 + 1 + 1 + 4 + 3 + 3 : Nat) ≤ 5 + 11 * (removed :: rest).length := by simp; omega
          by_cases emit : cursor < removed.lo <;>
            simpa [RustCharsetSubtract.scan, lower, upper, split, leading, emit, noneLeft] using
              tail.mono bound
        · simp only [ite_eq_right cross] at entered
          have tail := entered.then fun t live =>
            ih restBound (j + 1) (nextCursor cursor removed) _ t tailEq live
          have bound : (2 + 1 + 1 + 4 + 3 : Nat) + (5 + 11 * rest.length) ≤
              5 + 11 * (removed :: rest).length := by simp; omega
          have split : ¬ (current.hi < cursor ∨ current.hi < saturatingSuccessor u32Max removed.hi) := by
            simpa [nextCursor] using cross
          by_cases emit : cursor < removed.lo <;>
            simpa [RustCharsetSubtract.scan, lower, upper, split, nextCursor, leading, emit, List.append_assoc] using
              tail.mono bound

private theorem outer_suffix (left right : List Interval) (rightBound : Bounded u32Max right)
    (remaining : List Interval) :
    ∀ i acc s, left.drop i = remaining → Outer left right i acc s →
      Arrives (2 + remaining.length * (9 + 11 * right.length)) 3 s 7
        (fun t => t 3 = CharSets.vector (acc ++ RustCharsetSubtract.subtract u32Max remaining right)) := by
  induction remaining with
  | nil =>
    intro i acc s suffix held
    have nothing : left[i]? = none := by
      have atZero : (left.drop i)[0]? = left[i]? := by
        simpa only [Nat.add_zero] using List.getElem?_drop (xs := left) (i := i) (j := 0)
      rw [← atZero, suffix]
      rfl
    simpa [RustCharsetSubtract.subtract] using sourceDone left right i acc s held nothing
  | cons cur rest ih =>
    intro i acc s suffix held
    have found : left[i]? = some cur := by
      have atZero : (left.drop i)[0]? = left[i]? := by
        simpa only [Nat.add_zero] using List.getElem?_drop (xs := left) (i := i) (j := 0)
      rw [← atZero, suffix]
      rfl
    have tailEq : left.drop (i + 1) = rest := by
      rw [← List.drop_drop, suffix]
      rfl
    have body := (sourceStart left right i acc s held cur found).then fun t live =>
      scan_suffix left right i cur found right rightBound 0 cur.lo acc t List.drop_zero live
    have total := body.then fun t live => ih (i + 1) _ t tailEq live
    have arithmetic : (4 + (5 + 11 * right.length)) + (2 + rest.length * (9 + 11 * right.length)) ≤
        2 + (cur :: rest).length * (9 + 11 * right.length) := by
      simp [Nat.add_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
      omega
    simpa [RustCharsetSubtract.subtract, List.append_assoc] using total.mono arithmetic

/-- Equality with the existing natural-number subtraction model, including
its saturating increment at the upper u32 boundary. -/
theorem exact (image : Array String) (s : Store) (left right : List Interval)
    (admitted : check image = true) (bounded : Bounded u32Max right) :
    runChecked image s left right =
      some (CharSets.charset (RustCharsetSubtract.subtract u32Max left right)) := by
  have h := Bool.and_eq_true_iff.mp admitted
  simp only [runChecked, h.1, ite_true, of_decide_eq_true h.2, Option.bind_some]
  have path := (setup left right s).then fun t live =>
    outer_suffix left right bounded left 0 [] t List.drop_zero live
  obtain ⟨n,t,walk,enough,out⟩ := path
  have fuelOk : fuel left right = n + (fuel left right - n) := by unfold fuel; omega
  have positive : 0 < fuel left right - n := by unfold fuel; omega
  rw [fuelOk, walk.run_eq]
  have remaining : fuel left right - n = (fuel left right - n - 1) + 1 := by omega
  rw [remaining]
  simp [run, code, bb7, assignAll, copy, localArg, Arg.eval, Rhs.eval, locate, load, sub, store, put,
    out, CharSets.charset]

end RegexRel.OneReader.Subtraction
