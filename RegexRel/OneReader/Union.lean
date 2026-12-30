import RegexRel.OneReader.PushMerged
import RegexRel.RustCharsetUnion

/-! The pinned union loop uses indices into two live immutable vectors.
Each selected interval is passed to the checked push_merged body. -/
namespace RegexRel.OneReader.Union

open LinkedBodies (Capture)
open RustCharsetNormalize (pushMerged lexOrder)
open RustCharsetPrimitives (u32Max)

def capture : Capture := ⟨30035, 30123,
  "fn charset::<impl at src/charset.rs:26:1: 26:13>::union(_1: &CharSet, _2: &CharSet) -> CharSet {",
  [(["_6 = &((*_1).0: std::vec::Vec<charset::Interval>);"],
    "_5 = Vec::<Interval>::len(move _6) -> [return: bb1, unwind unreachable];"),
   (["_8 = &((*_2).0: std::vec::Vec<charset::Interval>);"],
    "_7 = Vec::<Interval>::len(move _8) -> [return: bb2, unwind unreachable];"),
   (["_9 = AddWithOverflow(copy _5, copy _7);"],
    "assert(!move (_9.1: bool), \"attempt to compute `{} + {}`, which would overflow\", move _5, move _7) -> [success: bb3, unwind unreachable];"),
   (["_4 = move (_9.0: usize);"],
    "_3 = Vec::<Interval>::with_capacity(move _4) -> [return: bb4, unwind unreachable];"),
   (["_10 = const 0_usize;", "_11 = const 0_usize;"],
    "goto -> bb5;"),
   (["_13 = copy _10;", "_15 = &((*_1).0: std::vec::Vec<charset::Interval>);"],
    "_14 = Vec::<Interval>::len(move _15) -> [return: bb6, unwind unreachable];"),
   (["_12 = Lt(move _13, move _14);"],
    "switchInt(move _12) -> [0: bb7, otherwise: bb9];"),
   (["_17 = copy _11;", "_19 = &((*_2).0: std::vec::Vec<charset::Interval>);"],
    "_18 = Vec::<Interval>::len(move _19) -> [return: bb8, unwind unreachable];"),
   (["_16 = Lt(move _17, move _18);"],
    "switchInt(move _16) -> [0: bb28, otherwise: bb9];"),
   (["_22 = copy _11;", "_24 = &((*_2).0: std::vec::Vec<charset::Interval>);"],
    "_23 = Vec::<Interval>::len(move _24) -> [return: bb10, unwind unreachable];"),
   (["_21 = Eq(move _22, move _23);"],
    "switchInt(move _21) -> [0: bb12, otherwise: bb11];"),
   (["_20 = const true;"],
    "goto -> bb20;"),
   (["_26 = copy _10;", "_28 = &((*_1).0: std::vec::Vec<charset::Interval>);"],
    "_27 = Vec::<Interval>::len(move _28) -> [return: bb13, unwind unreachable];"),
   (["_25 = Lt(move _26, move _27);"],
    "switchInt(move _25) -> [0: bb15, otherwise: bb14];"),
   (["_33 = &((*_1).0: std::vec::Vec<charset::Interval>);", "_34 = copy _10;"],
    "_32 = <Vec<Interval> as std::ops::Index<usize>>::index(move _33, move _34) -> [return: bb16, unwind unreachable];"),
   (["_20 = const false;"],
    "goto -> bb20;"),
   (["_31 = copy ((*_32).0: u32);", "_37 = &((*_1).0: std::vec::Vec<charset::Interval>);", "_38 = copy _10;"],
    "_36 = <Vec<Interval> as std::ops::Index<usize>>::index(move _37, move _38) -> [return: bb17, unwind unreachable];"),
   (["_35 = copy ((*_36).1: u32);", "_30 = (move _31, move _35);", "_29 = &_30;", "_43 = &((*_2).0: std::vec::Vec<charset::Interval>);", "_44 = copy _11;"],
    "_42 = <Vec<Interval> as std::ops::Index<usize>>::index(move _43, move _44) -> [return: bb18, unwind unreachable];"),
   (["_41 = copy ((*_42).0: u32);", "_47 = &((*_2).0: std::vec::Vec<charset::Interval>);", "_48 = copy _11;"],
    "_46 = <Vec<Interval> as std::ops::Index<usize>>::index(move _47, move _48) -> [return: bb19, unwind unreachable];"),
   (["_45 = copy ((*_46).1: u32);", "_40 = (move _41, move _45);", "_39 = &_40;"],
    "_20 = <(u32, u32) as PartialOrd>::le(move _29, move _39) -> [return: bb20, unwind unreachable];"),
   (["_50 = copy _20;"],
    "switchInt(move _50) -> [0: bb24, otherwise: bb21];"),
   (["_53 = &((*_1).0: std::vec::Vec<charset::Interval>);", "_54 = copy _10;"],
    "_52 = <Vec<Interval> as std::ops::Index<usize>>::index(move _53, move _54) -> [return: bb22, unwind unreachable];"),
   (["_51 = copy (*_52);", "_55 = AddWithOverflow(copy _10, const 1_usize);"],
    "assert(!move (_55.1: bool), \"attempt to compute `{} + {}`, which would overflow\", copy _10, const 1_usize) -> [success: bb23, unwind unreachable];"),
   (["_10 = move (_55.0: usize);", "_49 = copy _51;"],
    "goto -> bb27;"),
   (["_58 = &((*_2).0: std::vec::Vec<charset::Interval>);", "_59 = copy _11;"],
    "_57 = <Vec<Interval> as std::ops::Index<usize>>::index(move _58, move _59) -> [return: bb25, unwind unreachable];"),
   (["_56 = copy (*_57);", "_60 = AddWithOverflow(copy _11, const 1_usize);"],
    "assert(!move (_60.1: bool), \"attempt to compute `{} + {}`, which would overflow\", copy _11, const 1_usize) -> [success: bb26, unwind unreachable];"),
   (["_11 = move (_60.0: usize);", "_49 = copy _56;"],
    "goto -> bb27;"),
   (["_62 = &mut _3;", "_63 = copy _49;"],
    "_61 = CharSet::push_merged(copy _62, move _63) -> [return: bb5, unwind unreachable];"),
   (["_64 = move _3;", "_0 = CharSet { intervals: move _64 };"],
    "return;")]⟩

private def arg (n : Nat) (path : List Step := []) : Arg := .at ⟨n, path⟩
private def copy (n src : Nat) (path : List Step := []) : Loc × Rhs :=
  (⟨n, []⟩, .use (arg src path))
private def call (n : Nat) (callee : String) (args : List Arg) (next : Nat) : End :=
  .call ⟨n, []⟩ callee args next
private def borrow (n src : Nat) (path : List Step := []) : Loc × Rhs :=
  (⟨n, []⟩, .ref ⟨src, path⟩)
private def borrowVec (n src : Nat) : Loc × Rhs := borrow n src [.deref, .field 0]
private def op (n : Nat) (name : String) (left right : Nat) : Loc × Rhs :=
  (⟨n, []⟩, .op name [arg left, arg right])
private def flag (n no yes : Nat) : End := .switch (arg n) [(0,no)] (some yes)
private def add (n : Nat) (lhs rhs : Arg) : Loc × Rhs :=
  (⟨n, []⟩, .wordOp "AddWithOverflow" 64 lhs rhs)

private def lenName := "Vec::<Interval>::len"
private def capacityName := "Vec::<Interval>::with_capacity"
private def indexName := "<Vec<Interval> as std::ops::Index<usize>>::index"
private def leName := "<(u32, u32) as PartialOrd>::le"
private def pushName := "CharSet::push_merged"

private def bb0 : Code := ⟨[borrowVec 6 1], call 5 lenName [arg 6] 1⟩
private def bb1 : Code := ⟨[borrowVec 8 2], call 7 lenName [arg 8] 2⟩
private def bb2 : Code := ⟨[add 9 (arg 5) (arg 7)], .check false (arg 9 [.field 1]) 3⟩
private def bb3 : Code := ⟨[copy 4 9 [.field 0]], call 3 capacityName [arg 4] 4⟩
private def bb4 : Code := ⟨[(⟨10, []⟩, .use (.nat 0)), (⟨11, []⟩, .use (.nat 0))], .goto 5⟩
private def bb5 : Code := ⟨[copy 13 10, borrowVec 15 1], call 14 lenName [arg 15] 6⟩
private def bb6 : Code := ⟨[op 12 "Lt" 13 14], flag 12 7 9⟩
private def bb7 : Code := ⟨[copy 17 11, borrowVec 19 2], call 18 lenName [arg 19] 8⟩
private def bb8 : Code := ⟨[op 16 "Lt" 17 18], flag 16 28 9⟩
private def bb9 : Code := ⟨[copy 22 11, borrowVec 24 2], call 23 lenName [arg 24] 10⟩
private def bb10 : Code := ⟨[op 21 "Eq" 22 23], flag 21 12 11⟩
private def bb11 : Code := ⟨[(⟨20, []⟩, .use (.bool true))], .goto 20⟩
private def bb12 : Code := ⟨[copy 26 10, borrowVec 28 1], call 27 lenName [arg 28] 13⟩
private def bb13 : Code := ⟨[op 25 "Lt" 26 27], flag 25 15 14⟩
private def bb14 : Code := ⟨[borrowVec 33 1, copy 34 10], call 32 indexName [arg 33, arg 34] 16⟩
private def bb15 : Code := ⟨[(⟨20, []⟩, .use (.bool false))], .goto 20⟩
private def bb16 : Code :=
  ⟨[copy 31 32 [.deref, .field 0], borrowVec 37 1, copy 38 10],
    call 36 indexName [arg 37, arg 38] 17⟩
private def bb17 : Code :=
  ⟨[copy 35 36 [.deref, .field 1], (⟨30, []⟩, .make "" [arg 31,arg 35]), borrow 29 30,
    borrowVec 43 2, copy 44 11], call 42 indexName [arg 43,arg 44] 18⟩
private def bb18 : Code :=
  ⟨[copy 41 42 [.deref, .field 0], borrowVec 47 2, copy 48 11],
    call 46 indexName [arg 47, arg 48] 19⟩
private def bb19 : Code :=
  ⟨[copy 45 46 [.deref, .field 1], (⟨40, []⟩, .make "" [arg 41,arg 45]), borrow 39 40],
    call 20 leName [arg 29,arg 39] 20⟩
private def bb20 : Code := ⟨[copy 50 20], flag 50 24 21⟩
private def bb21 : Code := ⟨[borrowVec 53 1, copy 54 10], call 52 indexName [arg 53,arg 54] 22⟩
private def bb22 : Code :=
  ⟨[copy 51 52 [.deref], add 55 (arg 10) (.nat 1)], .check false (arg 55 [.field 1]) 23⟩
private def bb23 : Code := ⟨[copy 10 55 [.field 0], copy 49 51], .goto 27⟩
private def bb24 : Code := ⟨[borrowVec 58 2, copy 59 11], call 57 indexName [arg 58,arg 59] 25⟩
private def bb25 : Code :=
  ⟨[copy 56 57 [.deref], add 60 (arg 11) (.nat 1)], .check false (arg 60 [.field 1]) 26⟩
private def bb26 : Code := ⟨[copy 11 60 [.field 0], copy 49 56], .goto 27⟩
private def bb27 : Code := ⟨[borrow 62 3, copy 63 49], call 61 pushName [arg 62,arg 63] 5⟩
private def bb28 : Code := ⟨[copy 64 3, (⟨0, []⟩, .make "CharSet" [arg 64])], .ret⟩

def code : List Code :=
  [bb0,bb1,bb2,bb3,bb4,bb5,bb6,bb7,bb8,bb9,bb10,bb11,bb12,bb13,bb14,bb15,bb16,bb17,
    bb18,bb19,bb20,bb21,bb22,bb23,bb24,bb25,bb26,bb27,bb28]

private def width (n : Nat) : Option String := if n = 5 || n = 7 then some "usize" else none

private def declarations (image : Array String) : Bool :=
  image[30040]? == some "    let mut _5: usize;" &&
    image[30042]? == some "    let mut _7: usize;"

private def rawGate (image : Array String) : Bool :=
  capture.check image && declarations image && PushMerged.capture.check image

def check (image : Array String) : Bool :=
  rawGate image && decide (compileTyped width capture.text = some code) && PushMerged.check image

private def readRef (s : Store) : Val → Option Val
  | .ref r p => sub (s r) p
  | _ => none

private def service (image : Array String) (name : String) (args : List Val) (s : Store) :
    Option (Val × Store) :=
  if name = lenName then
    match args with
    | [r] => do
      let .node "slice" items ← readRef s r | none
      return (.nat items.length,s)
    | _ => none
  else if name = capacityName then
    match args with | [.nat _] => some (CharSets.vector [],s) | _ => none
  else if name = indexName then
    match args with
    | [r@(.ref root path), .nat i] => do
      let .node "slice" fields ← readRef s r | none
      let _ ← fields[i]?
      return (.ref root (path ++ [i]),s)
    | _ => none
  else if name = leName then
    match args with
    | [l,r] => do
      let .node "" [.nat lo,.nat hi] ← readRef s l | none
      let .node "" [.nat otherLo,.nat otherHi] ← readRef s r | none
      return (.bool (lexOrder ⟨lo,hi⟩ ⟨otherLo,otherHi⟩),s)
    | _ => none
  else if name = pushName then
    match args with | [r,i] => PushMerged.invoke image s r i | _ => none
  else none

def world (image : Array String) : World := ⟨fun _ => 0, fun _ => none, service image⟩

def frame (s : Store) (left right : List Interval) : Store :=
  (((s.set 70 (CharSets.charset left)).set 71 (CharSets.charset right)).set 1 (.ref 70 [])).set 2 (.ref 71 [])

def fuel (left right : List Interval) : Nat := 10 + 20 * (left.length + right.length)

def runChecked (image : Array String) (s : Store) (left right : List Interval) : Option Val :=
  if rawGate image then (compileTyped width capture.text).bind fun g =>
    (run (world image) g (fuel left right) 0 (frame s left right)).map (· 0)
  else none

/-- Retain the arguments already established at the two merge edges so that
a caller can install a checked implementation of the nested mutation. -/
def MergeAt (pc : Nat) (s : Store) : Prop :=
  pc = 27 → ∃ acc x, s 3 = CharSets.vector (List.reverse acc) ∧ s 49 = CharSets.interval x

inductive Walk (image : Array String) : Nat → Nat → Store → Nat → Store → Prop where
  | stay : Walk image 0 pc s pc s
  | step (found : code[pc]? = some b) (live : b.last ≠ .ret)
      (site : MergeAt pc s) (moved : advance (world image) b s = some (next,t)) (tail : Walk image n next t goal u) :
      Walk image (n+1) pc s goal u

private theorem Walk.append (front : Walk image n pc s mid t) (back : Walk image m mid t dst u) :
    Walk image (n+m) pc s dst u := by
  induction front with
  | stay => simpa using back
  | step found live site moved tail ih =>
    rw [Nat.add_right_comm _ 1 m]
    exact .step found live site moved (ih back)

private theorem Walk.run_eq (path : Walk image n pc s dst t) (k : Nat) :
    run (world image) code (n+k) pc s = run (world image) code k dst t := by
  induction path with
  | stay => simp
  | step found live site moved tail ih =>
    rw [Nat.add_right_comm _ 1 k, PushMerged.advanceRun found live moved, ih]

private def Arrives (image : Array String) (bound pc : Nat) (s : Store) (dst : Nat) (post : Store → Prop) : Prop :=
  ∃ n t, Walk image n pc s dst t ∧ n ≤ bound ∧ post t

private theorem Arrives.then (first : Arrives image a pc s mid P)
    (next : ∀ t, P t → Arrives image b mid t dst Q) :
    Arrives image (a+b) pc s dst Q := by
  obtain ⟨n,t,path,hn,post⟩ := first
  obtain ⟨m,u,tail,hm,fact⟩ := next t post
  exact ⟨n+m,u,path.append tail,Nat.add_le_add hn hm,fact⟩

private theorem Arrives.mono (path : Arrives image a pc s dst P) (le : a ≤ b) : Arrives image b pc s dst P := by
  obtain ⟨n,t,walk,hn,post⟩ := path
  exact ⟨n,t,walk,Nat.le_trans hn le,post⟩

private def Loop (left right : List Interval) (i j : Nat) (acc : List Interval) (s : Store) : Prop :=
  s 1 = .ref 70 [] ∧ s 2 = .ref 71 [] ∧ s 70 = CharSets.charset left ∧ s 71 = CharSets.charset right ∧
    s 10 = .nat i ∧ s 11 = .nat j ∧ s 3 = CharSets.vector acc.reverse

private def Chosen (left right : List Interval) (i j : Nat)
    (acc : List Interval) (takeLeft : Bool) (s : Store) : Prop :=
  Loop left right i j acc s ∧ s 20 = .bool takeLeft

private def Pending (left right : List Interval) (i j : Nat)
    (acc : List Interval) (incoming : Interval) (s : Store) : Prop :=
  Loop left right i j acc s ∧ s 49 = CharSets.interval incoming

@[local simp] private theorem setSame (s : Store) (n : Nat) (v : Val) : s.set n v n = v := by
  simp [Store.set]

@[local simp] private theorem setOther (s : Store) {n m : Nat} (v : Val) (h : m ≠ n) :
    s.set n v m = s m := by simp [Store.set, h]

set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

macro "hopUnion" b:ident "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Walk.step (b := $b) rfl (by decide) (by unfold MergeAt; intro; contradiction) (by
    unfold $b
    simp [advance, assignAll, End.next, Arg.eval, Rhs.eval, load, store, locate, walk, sub, put,
      arg, call, copy, borrow, borrowVec, op, flag, add, world, service, lenName, capacityName,
      indexName, leName, pushName, readRef, CharSets.charset, CharSets.vector,
      binaryValue, compareUnsigned, binary, truth, $facts,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_))

private theorem addWidth (width a b : Nat) (fits : a+b < 2 ^ width)
    (enabled : width ∈ [8,16,32,64,128]) :
    wordBinary "AddWithOverflow" width a b = some (.node "" [.nat (a+b), .bool false]) := by
  have first : a < 2 ^ width := by omega
  have second : b < 2 ^ width := by omega
  have noWrap := Nat.not_le_of_gt fits
  simp [wordBinary, enabled, first, second, noWrap, Nat.mod_eq_of_lt fits]

private theorem starting (image : Array String) (left right : List Interval) (s : Store)
    (fits : left.length + right.length < 2 ^ 64) :
    Arrives image 5 0 (frame s left right) 5 (Loop left right 0 0 []) := by
  have arith := addWidth 64 left.length right.length fits (by decide)
  refine ⟨5, ?st, ?path, by decide, ?post⟩
  case path =>
    hopUnion bb0 [frame]
    hopUnion bb1 [frame]
    hopUnion bb2 [arith]
    hopUnion bb3 []
    hopUnion bb4 []
    exact .stay
  case post =>
    simp [Loop, CharSets.charset, CharSets.vector]

private theorem available (image : Array String) (left right : List Interval) (i j : Nat)
    (acc : List Interval) (s : Store) (held : Loop left right i j acc s) :
    Arrives image 4 5 s (if i < left.length ∨ j < right.length then 9 else 28) (Loop left right i j acc) := by
  simp only [Loop, CharSets.charset, CharSets.vector] at held
  obtain ⟨a,b,l,r,fi,fj,buf⟩ := held
  by_cases moreLeft : i < left.length
  · rw [ite_eq_left (.inl moreLeft)]
    refine ⟨2, ?stL, ?pathL, by decide, ?postL⟩
    case pathL =>
      hopUnion bb5 [a,l,fi]
      hopUnion bb6 [moreLeft]
      exact .stay
    case postL =>
      simp [Loop, a,b,l,r,fi,fj,buf, CharSets.charset, CharSets.vector]
  · by_cases moreRight : j < right.length
    · rw [ite_eq_left (.inr moreRight)]
      refine ⟨4, ?stR, ?pathR, by decide, ?postR⟩
      case pathR =>
        hopUnion bb5 [a,l,fi]
        hopUnion bb6 [moreLeft]
        hopUnion bb7 [b,r,fj]
        hopUnion bb8 [moreRight]
        exact .stay
      case postR =>
        simp [Loop, a,b,l,r,fi,fj,buf, CharSets.charset, CharSets.vector]
    · rw [ite_eq_right (fun h => h.elim moreLeft moreRight)]
      refine ⟨4, ?stDone, ?pathDone, by decide, ?postDone⟩
      case pathDone =>
        hopUnion bb5 [a,l,fi]
        hopUnion bb6 [moreLeft]
        hopUnion bb7 [b,r,fj]
        hopUnion bb8 [moreRight]
        exact .stay
      case postDone =>
        simp [Loop, a,b,l,r,fi,fj,buf, CharSets.charset, CharSets.vector]

private theorem chooseLeftEnd (image : Array String) (left right : List Interval) (i j : Nat)
    (acc : List Interval) (s : Store) (held : Loop left right i j acc s) (ended : j = right.length) :
    Arrives image 9 9 s 20 (Chosen left right i j acc true) := by
  simp only [Loop, CharSets.charset, CharSets.vector] at held
  obtain ⟨a,b,l,r,fi,fj,buf⟩ := held
  refine ⟨3, ?st, ?path, by decide, ?post⟩
  case path =>
    hopUnion bb9 [b,r,fj]
    hopUnion bb10 [ended]
    hopUnion bb11 []
    exact .stay
  case post =>
    simp [Chosen, Loop, a,b,l,r,fi,fj,buf, CharSets.charset, CharSets.vector]

private theorem chooseRightEnd (image : Array String) (left right : List Interval) (i j : Nat)
    (acc : List Interval) (s : Store) (held : Loop left right i j acc s)
    (ended : ¬ i < left.length) (moreRight : j < right.length) :
    Arrives image 9 9 s 20 (Chosen left right i j acc false) := by
  simp only [Loop, CharSets.charset, CharSets.vector] at held
  obtain ⟨a,b,l,r,fi,fj,buf⟩ := held
  have notEnd : (j == right.length) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_lt moreRight)
  refine ⟨5, ?st, ?path, by decide, ?post⟩
  case path =>
    hopUnion bb9 [b,r,fj]
    hopUnion bb10 [notEnd]
    hopUnion bb12 [a,l,fi]
    hopUnion bb13 [ended]
    hopUnion bb15 []
    exact .stay
  case post =>
    simp [Chosen, Loop, a,b,l,r,fi,fj,buf, CharSets.charset, CharSets.vector]

private theorem chooseBoth (image : Array String) (left right : List Interval) (i j : Nat)
    (acc : List Interval) (s : Store) (held : Loop left right i j acc s) (x y : Interval)
    (leftGet : left[i]? = some x) (rightGet : right[j]? = some y) :
    Arrives image 9 9 s 20 (Chosen left right i j acc (lexOrder x y)) := by
  simp only [Loop, CharSets.charset, CharSets.vector] at held
  obtain ⟨a,b,l,r,fi,fj,buf⟩ := held
  have moreLeft := (List.getElem?_eq_some_iff.mp leftGet).1
  have notEnd : (j == right.length) = false :=
    beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (List.getElem?_eq_some_iff.mp rightGet).1)
  refine ⟨9, ?st, ?path, by decide, ?post⟩
  case path =>
    hopUnion bb9 [b,r,fj]
    hopUnion bb10 [notEnd]
    hopUnion bb12 [a,l,fi]
    hopUnion bb13 [moreLeft]
    hopUnion bb14 [a,l,fi,leftGet]
    hopUnion bb16 [a,l,fi,leftGet,CharSets.interval]
    hopUnion bb17 [b,r,fj,l,leftGet,rightGet,CharSets.interval]
    hopUnion bb18 [b,r,fj,rightGet,CharSets.interval]
    hopUnion bb19 [r,rightGet,CharSets.interval]
    exact .stay
  case post =>
    simp [Chosen, Loop, a,b,l,r,fi,fj,buf, CharSets.charset, CharSets.vector]

private theorem takeLeft (image : Array String) (left right : List Interval) (i j : Nat)
    (acc : List Interval) (s : Store) (held : Chosen left right i j acc true s) (x : Interval)
    (found : left[i]? = some x) (fits : left.length + right.length < 2 ^ 64) :
    Arrives image 4 20 s 27 (Pending left right (i+1) j acc x) := by
  simp only [Chosen, Loop, CharSets.charset, CharSets.vector] at held
  obtain ⟨⟨a,b,l,r,fi,fj,buf⟩,choice⟩ := held
  have iLt := (List.getElem?_eq_some_iff.mp found).1
  have iFits : i+1 < 2 ^ 64 := by omega
  have arith := addWidth 64 i 1 iFits (by decide)
  refine ⟨4, ?st, ?path, by decide, ?post⟩
  case path =>
    hopUnion bb20 [choice]
    hopUnion bb21 [a,l,fi,found]
    hopUnion bb22 [l,found,fi,arith]
    hopUnion bb23 []
    exact .stay
  case post =>
    simp [Pending, Loop, a,b,l,r,fj,buf, CharSets.charset, CharSets.vector]

private theorem takeRight (image : Array String) (left right : List Interval) (i j : Nat)
    (acc : List Interval) (s : Store) (held : Chosen left right i j acc false s) (y : Interval)
    (found : right[j]? = some y) (fits : left.length + right.length < 2 ^ 64) :
    Arrives image 4 20 s 27 (Pending left right i (j+1) acc y) := by
  simp only [Chosen, Loop, CharSets.charset, CharSets.vector] at held
  obtain ⟨⟨a,b,l,r,fi,fj,buf⟩,choice⟩ := held
  have jLt := (List.getElem?_eq_some_iff.mp found).1
  have jFits : j+1 < 2 ^ 64 := by omega
  have arith := addWidth 64 j 1 jFits (by decide)
  refine ⟨4, ?st, ?path, by decide, ?post⟩
  case path =>
    hopUnion bb20 [choice]
    hopUnion bb24 [b,r,fj,found]
    hopUnion bb25 [r,found,fj,arith]
    hopUnion bb26 []
    exact .stay
  case post =>
    simp [Pending, Loop, a,b,l,r,fi,buf, CharSets.charset, CharSets.vector]

private theorem publish (image : Array String) (left right : List Interval) (i j : Nat)
    (acc : List Interval) (s : Store) (x : Interval)
    (held : Pending left right i j acc x s) (admitted : PushMerged.check image = true) :
    Arrives image 1 27 s 5 (Loop left right i j (pushMerged u32Max acc x)) := by
  simp only [Pending, Loop, CharSets.charset, CharSets.vector] at held
  obtain ⟨⟨a,b,l,r,fi,fj,buf⟩,picked⟩ := held
  have pushed := PushMerged.exact_root image ((s.set 62 (.ref 3 [])).set 63 (CharSets.interval x))
    3 acc x admitted (by simpa [CharSets.vector] using buf)
  simp only [CharSets.vector] at pushed
  refine ⟨1, ?st, ?path, by decide, ?post⟩
  case path =>
    refine Walk.step (b := bb27) rfl (by decide) (fun _ => ⟨acc,x,buf,picked⟩) (by
      unfold bb27
      simp [advance, assignAll, End.next, Arg.eval, Rhs.eval, load, store, locate, sub, put,
        arg, call, copy, borrow, world, service, lenName, capacityName, indexName, leName, pushName,
        picked, pushed]
      exact ⟨rfl,rfl⟩) ?_
    exact .stay
  case post =>
    simp [Loop, a,b,l,r,fi,fj, CharSets.charset, CharSets.vector]

private theorem at_head (all : List Interval) (i : Nat) (x : Interval) (rest : List Interval)
    (suffix : all.drop i = x :: rest) : all[i]? = some x := by
  have headEq : (all.drop i)[0]? = all[i]? := by
    simpa only [Nat.add_zero] using List.getElem?_drop (xs := all) (i := i) (j := 0)
  rw [← headEq, suffix]
  rfl

private theorem after_head (all : List Interval) (i : Nat) (x : Interval) (rest : List Interval)
    (suffix : all.drop i = x :: rest) : all.drop (i+1) = rest := by
  rw [← List.drop_drop, suffix]
  rfl

private theorem walkLeft (image : Array String) (left right : List Interval) (i j : Nat)
    (acc : List Interval) (s : Store) (held : Loop left right i j acc s) (x : Interval)
    (found : left[i]? = some x) (fits : left.length + right.length < 2 ^ 64)
    (admitted : PushMerged.check image = true)
    (choose : ∀ t, Loop left right i j acc t → Arrives image 9 9 t 20 (Chosen left right i j acc true)) :
    Arrives image 18 5 s 5 (Loop left right (i+1) j (pushMerged u32Max acc x)) := by
  have more := (List.getElem?_eq_some_iff.mp found).1
  have ready := available image left right i j acc s held
  simp only [ite_eq_left (show i < left.length ∨ j < right.length from .inl more)] at ready
  exact ((ready.then choose).then fun t live => takeLeft image left right i j acc t live x found fits).then
    fun t live => publish image left right (i+1) j acc t x live admitted

private theorem walkRight (image : Array String) (left right : List Interval) (i j : Nat)
    (acc : List Interval) (s : Store) (held : Loop left right i j acc s) (y : Interval)
    (found : right[j]? = some y) (fits : left.length + right.length < 2 ^ 64)
    (admitted : PushMerged.check image = true)
    (choose : ∀ t, Loop left right i j acc t → Arrives image 9 9 t 20 (Chosen left right i j acc false)) :
    Arrives image 18 5 s 5 (Loop left right i (j+1) (pushMerged u32Max acc y)) := by
  have more := (List.getElem?_eq_some_iff.mp found).1
  have ready := available image left right i j acc s held
  simp only [ite_eq_left (show i < left.length ∨ j < right.length from .inr more)] at ready
  exact ((ready.then choose).then fun t live => takeRight image left right i j acc t live y found fits).then
    fun t live => publish image left right i (j+1) acc t y live admitted

private theorem follow (image : Array String) (left right : List Interval)
    (fits : left.length + right.length < 2 ^ 64) (admitted : PushMerged.check image = true)
    (total : Nat) :
    ∀ (lrem rrem : List Interval) (i j : Nat) (acc : List Interval) (s : Store),
      lrem.length + rrem.length = total → i ≤ left.length → j ≤ right.length →
      left.drop i = lrem → right.drop j = rrem → Loop left right i j acc s →
    Arrives image (4 + 20 * (lrem.length + rrem.length)) 5 s 28
      (fun t => t 70 = CharSets.charset left ∧ t 71 = CharSets.charset right ∧ t 3 = CharSets.vector
        ((RustCharsetUnion.selected lrem rrem).foldl (pushMerged u32Max) acc).reverse) := by
  induction total using Nat.strong_induction_on with
  | ind total ih =>
    intro lrem rrem i j acc s size iBound jBound ls rs held
    cases lrem with
    | nil =>
      have noLeft := Nat.not_lt_of_ge (List.drop_eq_nil_iff.mp ls)
      cases rrem with
      | nil =>
        have noRight := Nat.not_lt_of_ge (List.drop_eq_nil_iff.mp rs)
        have ended : ¬ (i < left.length ∨ j < right.length) := fun h => h.elim noLeft noRight
        have ready := available image left right i j acc s held
        simp only [ite_eq_right ended] at ready
        obtain ⟨n,t,walk,enough,post⟩ := ready
        exact ⟨n,t,walk,enough,post.2.2.1,post.2.2.2.1,by
          simpa [RustCharsetUnion.selected] using post.2.2.2.2.2.2⟩
      | cons y ys =>
        have found := at_head right j y ys rs
        have more := (List.getElem?_eq_some_iff.mp found).1
        have moved := walkRight image left right i j acc s held y found fits admitted
          (fun t live => chooseRightEnd image left right i j acc t live noLeft more)
        have later := moved.then fun t live =>
          ih (([] : List Interval).length + ys.length) (by simp at size ⊢; omega)
            [] ys i (j+1) _ t rfl iBound more ls (after_head right j y ys rs) live
        have enough : 18 + (4 + 20 * ([] : List Interval).length + 20 * ys.length) ≤
            4 + 20 * (([] : List Interval).length + (y :: ys).length) := by simp; omega
        simpa [RustCharsetUnion.selected] using later.mono (by simpa using enough)
    | cons x xs =>
      have found := at_head left i x xs ls
      have more := (List.getElem?_eq_some_iff.mp found).1
      cases rrem with
      | nil =>
        have ended := Nat.le_antisymm jBound (List.drop_eq_nil_iff.mp rs)
        have moved := walkLeft image left right i j acc s held x found fits admitted
          (fun t live => chooseLeftEnd image left right i j acc t live ended)
        have later := moved.then fun t live =>
          ih (xs.length + ([] : List Interval).length) (by simp at size ⊢; omega)
            xs [] (i+1) j _ t rfl more jBound (after_head left i x xs ls) rs live
        have enough : 18 + (4 + 20 * (xs.length + ([] : List Interval).length)) ≤
            4 + 20 * ((x :: xs).length + ([] : List Interval).length) := by simp; omega
        cases xs <;> simpa [RustCharsetUnion.selected] using later.mono enough
      | cons y ys =>
        have rightGet := at_head right j y ys rs
        by_cases preferred : lexOrder x y = true
        · have moved := walkLeft image left right i j acc s held x found fits admitted (fun t live => by
            simpa only [preferred] using chooseBoth image left right i j acc t live x y found rightGet)
          have later := moved.then fun t live =>
            ih (xs.length + (y :: ys).length) (by simp at size ⊢; omega)
              xs (y :: ys) (i+1) j _ t rfl more jBound (after_head left i x xs ls) rs live
          have enough : 18 + (4 + 20 * (xs.length + (y :: ys).length)) ≤
              4 + 20 * ((x :: xs).length + (y :: ys).length) := by simp; omega
          simpa only [RustCharsetUnion.selected, preferred, ite_true, List.foldl_cons] using later.mono enough
        · have against := Bool.eq_false_iff.mpr preferred
          have rightMore := (List.getElem?_eq_some_iff.mp rightGet).1
          have moved := walkRight image left right i j acc s held y rightGet fits admitted (fun t live => by
            simpa only [against] using chooseBoth image left right i j acc t live x y found rightGet)
          have later := moved.then fun t live =>
            ih ((x :: xs).length + ys.length) (by simp at size ⊢; omega)
              (x :: xs) ys i (j+1) _ t rfl iBound rightMore ls (after_head right j y ys rs) live
          have enough : 18 + (4 + 20 * ((x :: xs).length + ys.length)) ≤
              4 + 20 * ((x :: xs).length + (y :: ys).length) := by simp; omega
          simpa only [RustCharsetUnion.selected, against, Bool.false_eq_true, ite_false, List.foldl_cons] using
            later.mono enough

theorem route (image : Array String) (s : Store) (left right : List Interval)
    (admitted : check image = true) (fits : left.length + right.length < 2 ^ 64) :
    ∃ n t, Walk image n 0 (frame s left right) 28 t ∧
      n ≤ 5 + (4 + 20 * (left.length + right.length)) ∧ t 70 = CharSets.charset left ∧
      t 71 = CharSets.charset right ∧
      t 3 = CharSets.vector (RustCharsetUnion.union u32Max left right) := by
  have gates := Bool.and_eq_true_iff.mp admitted
  have walked := (starting image left right s fits).then fun t live =>
    follow image left right fits gates.2 (left.length + right.length) left right 0 0 [] t rfl
      (Nat.zero_le _) (Nat.zero_le _)
      List.drop_zero List.drop_zero live
  exact walked

/-- The pinned loop returns the vector formed by the model's merge selection
and calls the captured helper for each emitted interval. -/
theorem exact (image : Array String) (s : Store) (left right : List Interval)
    (admitted : check image = true) (fits : left.length + right.length < 2 ^ 64) :
    runChecked image s left right = some (CharSets.charset (RustCharsetUnion.union u32Max left right)) := by
  have gates := Bool.and_eq_true_iff.mp admitted
  have rawCore := Bool.and_eq_true_iff.mp gates.1
  simp only [runChecked, rawCore.1, ite_true, of_decide_eq_true rawCore.2, Option.bind_some]
  obtain ⟨n,t,path,enough,_,_,out⟩ := route image s left right admitted fits
  have splitFuel : fuel left right = n + (fuel left right - n - 1 + 1) := by
    unfold fuel
    omega
  rw [splitFuel, path.run_eq]
  simp [run, code, bb28, assignAll, copy, arg, Arg.eval, Rhs.eval, locate, load, sub, store, put,
    CharSets.charset, out]

end RegexRel.OneReader.Union
