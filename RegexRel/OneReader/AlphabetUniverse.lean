import RegexRel.OneReader.ScalarIntervals
import RegexRel.OneReader.PushMerged

/-! Execute the captured interval normalizer on the two actual alphabet
universes. Library sorting uses the captured endpoint-key callback, owned
iteration consumes the list and mutation updates the live output path. -/
namespace RegexRel.OneReader.AlphabetUniverse

open LinkedBodies (Capture)
open RustCharsetNormalize (lexOrder)
open RustCharsetPrimitives (alphabetIntervals u32Max)

def normalizeCapture : Capture := ⟨29550, 29594,
  "fn charset::<impl at src/charset.rs:26:1: 26:13>::from_u32_intervals(_1: Vec<Interval>) -> CharSet {",
  [(["_4 = &mut _1;"],
    "_3 = <Vec<Interval> as DerefMut>::deref_mut(move _4) -> [return: bb1, unwind unreachable];"),
   ([],
    "_2 = std::slice::<impl [Interval]>::sort_by_key::<(u32, u32), {closure@src/charset.rs:54:31: 54:41}>(copy _3, const ZeroSized: {closure@src/charset.rs:54:31: 54:41}) -> [return: bb2, unwind unreachable];"),
   (["_7 = &_1;"],
    "_6 = Vec::<Interval>::len(move _7) -> [return: bb3, unwind unreachable];"),
   ([],
    "_5 = Vec::<Interval>::with_capacity(move _6) -> [return: bb4, unwind unreachable];"),
   (["_9 = move _1;"],
    "_8 = <Vec<Interval> as IntoIterator>::into_iter(move _9) -> [return: bb5, unwind unreachable];"),
   (["_10 = move _8;"],
    "goto -> bb6;"),
   (["_12 = &mut _10;"],
    "_11 = <std::vec::IntoIter<Interval> as Iterator>::next(copy _12) -> [return: bb7, unwind unreachable];"),
   (["_13 = discriminant(_11);"],
    "switchInt(move _13) -> [0: bb10, 1: bb9, otherwise: bb8];"),
   ([],
    "unreachable;"),
   (["_14 = copy ((_11 as Some).0: charset::Interval);", "_17 = &mut _5;"],
    "_16 = <Vec<Interval> as DerefMut>::deref_mut(move _17) -> [return: bb11, unwind unreachable];"),
   ([],
    "drop(_10) -> [return: bb18, unwind unreachable];"),
   ([],
    "_15 = core::slice::<impl [Interval]>::last_mut(copy _16) -> [return: bb12, unwind unreachable];"),
   (["_18 = discriminant(_15);"],
    "switchInt(move _18) -> [1: bb13, 0: bb17, otherwise: bb8];"),
   (["_19 = move ((_15 as Some).0: &mut charset::Interval);", "_21 = copy (_14.0: u32);", "_23 = copy ((*_19).1: u32);"],
    "_22 = core::num::<impl u32>::saturating_add(move _23, const 1_u32) -> [return: bb14, unwind unreachable];"),
   (["_20 = Le(move _21, move _22);"],
    "switchInt(move _20) -> [0: bb17, otherwise: bb15];"),
   (["_25 = copy ((*_19).1: u32);", "_26 = copy (_14.1: u32);"],
    "_24 = <u32 as Ord>::max(move _25, move _26) -> [return: bb16, unwind unreachable];"),
   (["((*_19).1: u32) = move _24;"],
    "goto -> bb6;"),
   (["_28 = &mut _5;"],
    "_27 = Vec::<Interval>::push(move _28, copy _14) -> [return: bb6, unwind unreachable];"),
   (["_29 = move _5;", "_0 = CharSet { intervals: move _29 };"],
    "return;")]⟩

private def arg (n : Nat) (path : List Step := []) : Arg := .at ⟨n,path⟩
private def copy (n src : Nat) (path : List Step := []) : Loc × Rhs := (⟨n, []⟩, .use (arg src path))
private def borrow (n src : Nat) : Loc × Rhs := (⟨n, []⟩, .ref ⟨src, []⟩)
private def call (n : Nat) (name : String) (args : List Arg) (next : Nat) : End :=
  .call ⟨n, []⟩ name args next
private def disc (n src : Nat) : Loc × Rhs := (⟨n, []⟩, .disc ⟨src, []⟩)
private def derefName := "<Vec<Interval> as DerefMut>::deref_mut"
private def sortName :=
  "std::slice::<impl [Interval]>::sort_by_key::<(u32, u32), {closure@src/charset.rs:54:31: 54:41}>"
private def closureName := "ZeroSized: {closure@src/charset.rs:54:31: 54:41}"
private def lenName := "Vec::<Interval>::len"
private def capacityName := "Vec::<Interval>::with_capacity"
private def intoName := "<Vec<Interval> as IntoIterator>::into_iter"
private def nextName := "<std::vec::IntoIter<Interval> as Iterator>::next"
private def lastName := "core::slice::<impl [Interval]>::last_mut"
private def satName := "core::num::<impl u32>::saturating_add"
private def maxName := "<u32 as Ord>::max"
private def pushName := "Vec::<Interval>::push"

private def bb0 : Code := ⟨[borrow 4 1], call 3 derefName [arg 4] 1⟩
private def bb1 : Code := ⟨[], call 2 sortName [arg 3, .named closureName] 2⟩
private def normalizeCode : List Code :=
  [bb0,bb1,
   ⟨[borrow 7 1], call 6 lenName [arg 7] 3⟩,
   ⟨[], call 5 capacityName [arg 6] 4⟩,
   ⟨[copy 9 1], call 8 intoName [arg 9] 5⟩,
   ⟨[copy 10 8], .goto 6⟩,
   ⟨[borrow 12 10], call 11 nextName [arg 12] 7⟩,
   ⟨[disc 13 11], .switch (arg 13) [(0,10),(1,9)] (some 8)⟩,
   ⟨[], .stop⟩,
   ⟨[copy 14 11 [.variant "Some", .field 0], borrow 17 5], call 16 derefName [arg 17] 11⟩,
   ⟨[], .drop ⟨10, []⟩ 18⟩,
   ⟨[], call 15 lastName [arg 16] 12⟩,
   ⟨[disc 18 15], .switch (arg 18) [(1,13),(0,17)] (some 8)⟩,
   ⟨[copy 19 15 [.variant "Some", .field 0], copy 21 14 [.field 0], copy 23 19 [.deref, .field 1]],
     call 22 satName [arg 23,.nat 1] 14⟩,
   ⟨[(⟨20, []⟩, .op "Le" [arg 21,arg 22])], .switch (arg 20) [(0,17)] (some 15)⟩,
   ⟨[copy 25 19 [.deref, .field 1], copy 26 14 [.field 1]], call 24 maxName [arg 25,arg 26] 16⟩,
   ⟨[(⟨19,[.deref, .field 1]⟩, .use (arg 24))], .goto 6⟩,
   ⟨[borrow 28 5], call 27 pushName [arg 28,arg 14] 6⟩,
   ⟨[copy 29 5, (⟨0, []⟩, .make "CharSet" [arg 29])], .ret⟩]

def check (image : Array String) : Bool :=
  normalizeCapture.check image && Leaves.Id.intervalEndpoints.capture.check image &&
    decide (compile normalizeCapture.text = some normalizeCode)

private def unit : Val := .node "()" []
private def closure : Val := .node "SortKey" []

private def sortKey (s : Store) (v : Val) : Option Interval := do
  let .node "" [.nat lo, .nat hi] ← Leaves.runText Leaves.Id.intervalEndpoints.capture
    Leaves.world (Leaves.refFrame s 2 v) | none
  return ⟨lo,hi⟩

private theorem key_exact (s : Store) (i : Interval) :
    sortKey s (CharSets.interval i) = some i := by
  simp only [sortKey, CharSets.interval, Leaves.intervalEndpoints_exact]
  cases i; rfl

private def sortValues (s : Store) (values : List Val) : Option (List Val) := do
  let keyed ← values.mapM (fun value => (sortKey s value).map (·,value))
  return (keyed.mergeSort fun a b => lexOrder a.1 b.1).map Prod.snd

private theorem sort_exact (s : Store) (mode : Alphabet) :
    sortValues s ((alphabetIntervals mode).map CharSets.interval) =
      some ((alphabetIntervals mode).map CharSets.interval) := by
  cases mode <;> simp [sortValues, alphabetIntervals, key_exact, List.mapM_cons, lexOrder]

private def readRef (s : Store) : Val → Option Val
  | .ref r path => sub (s r) path
  | _ => none

private def service (name : String) (args : List Val) (s : Store) : Option (Val × Store) :=
  if name = derefName then
    match args with
    | [r@(.ref _ _)] => do
      let .node "slice" _ ← readRef s r | none
      return (r,s)
    | _ => none
  else if name = sortName then
    match args with
    | [.ref root [], .node "SortKey" []] => do
      let .node "slice" items := s root | none
      let sorted ← sortValues s items
      return (unit,s.set root (.node "slice" sorted))
    | _ => none
  else if name = lenName then
    match args with
    | [r] => do
      let .node "slice" items ← readRef s r | none
      return (.nat items.length,s)
    | _ => none
  else if name = capacityName then
    match args with | [.nat _] => some (CharSets.vector [],s) | _ => none
  else if name = intoName then
    match args with | [.node "slice" items] => some (.node "OwnedIter" items,s) | _ => none
  else if name = nextName then
    match args with
    | [.ref root []] =>
      match s root with
      | .node "OwnedIter" [] => some (.node "None" [],s)
      | .node "OwnedIter" (i :: rest) => some (.node "Some" [i],s.set root (.node "OwnedIter" rest))
      | _ => none
    | _ => none
  else if name = lastName then
    match args with
    | [r@(.ref root path)] => do
      let .node "slice" items ← readRef s r | none
      return (if items.isEmpty then .node "None" []
        else .node "Some" [.ref root (path ++ [items.length - 1])],s)
    | _ => none
  else if name = satName then
    match args with | [.nat a,.nat b] => some (.nat (min u32Max (a+b)),s) | _ => none
  else if name = maxName then
    match args with | [.nat a,.nat b] => some (.nat (max a b),s) | _ => none
  else if name = pushName then
    match args with
    | [.ref root [],v] => do
      let .node "slice" items := s root | none
      return (unit,s.set root (.node "slice" (items ++ [v])))
    | _ => none
  else if name = "@drop" then
    match args with | [.ref _ [], .node "OwnedIter" []] => some (unit,s) | _ => none
  else none

private def world : World := ⟨fun tag => if tag = "Some" then 1 else 0,
  fun c => if c = closureName then some closure else none, service⟩

/-- The normalized vector is returned alongside the retired iterator slot. -/
def normalize (image : Array String) (s : Store) (v : Val) : Option (Val × Val) := do
  if !check image then none else
    let body ← compile normalizeCapture.text
    let out ← run world body 32 0 (s.set 1 v)
    return (out 0, out 10)

@[local simp] private theorem setSame (s : Store) (r : Nat) (v : Val) : s.set r v r = v := by
  simp [Store.set]

@[local simp] private theorem setOther (s : Store) {r j : Nat} (v : Val) (ne : j ≠ r) :
    s.set r v j = s j := by simp [Store.set, ne]

set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

private theorem normalizeCode_exact (s : Store) (mode : Alphabet) :
    (run world normalizeCode 32 0 (s.set 1 (CharSets.vector (alphabetIntervals mode)))).map
        (fun out => (out 0,out 10)) =
      some (CharSets.charset (alphabetIntervals mode), .released) := by
  let input := CharSets.vector (alphabetIntervals mode)
  let t := ((s.set 1 input).set 4 (.ref 1 [])).set 3 (.ref 1 [])
  have first : advance world bb0 (s.set 1 input) = some (1,t) := rfl
  have sorted : advance world bb1 t = some (2,(t.set 1 input).set 2 unit) := by
    simp [advance, bb1, assignAll, End.next, Arg.eval, load, store, locate, sub, put,
      call, arg, world, service, derefName, sortName, closure, t, input, CharSets.vector, sort_exact]
  rw [PushMerged.advanceRun (pc := 0) (k := 31) rfl (by decide) first,
    PushMerged.advanceRun (pc := 1) (k := 30) rfl (by decide) sorted]
  cases mode <;> rfl

/-- Both captured universe vectors are already normalized. The compiler
body still executes the sort, the merge loop and the iterator drop. -/
theorem normalize_exact (image : Array String) (s : Store) (mode : Alphabet)
    (admitted : check image = true) :
    normalize image s (CharSets.vector (alphabetIntervals mode)) =
      some (CharSets.charset (alphabetIntervals mode), .released) := by
  have compiled := of_decide_eq_true (Bool.and_eq_true_iff.mp admitted).2
  unfold normalize
  rw [admitted, compiled]
  change (run world normalizeCode 32 0 (s.set 1 (CharSets.vector (alphabetIntervals mode)))).bind
    (fun out => some (out 0,out 10)) = _
  have ran := normalizeCode_exact s mode
  cases hit : run world normalizeCode 32 0 (s.set 1 (CharSets.vector (alphabetIntervals mode))) with
  | none => simp [hit] at ran
  | some t => simpa [hit] using ran

end RegexRel.OneReader.AlphabetUniverse
