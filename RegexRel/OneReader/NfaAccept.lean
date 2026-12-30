import RegexRel.OneReader.NfaMatches

/-! The pinned acceptance body calls its own captured adjacent-pair predicate.
The slice search remains an explicit library operation. -/
namespace RegexRel.OneReader.NfaAccept

open LinkedBodies (Capture)
open NfaMatches (encoded decodeSubset)

private def windowsName := "core::slice::<impl [usize]>::windows"
private def allName := "<Windows<'_, usize> as Iterator>::all::<{closure@src/nfa.rs:92:35: 92:43}>"
private def callbackName := "ZeroSized: {closure@src/nfa.rs:92:35: 92:43}"
private def formatName := "Arguments::<'_>::from_str"
private def searchName := "core::slice::<impl [usize]>::binary_search"
private def isOkName := "Result::<usize, usize>::is_ok"
private def panicMessage := "NFA subsets must be sorted and duplicate-free"
def capture : Capture := ⟨51675, 51688,
  "fn nfa::<impl at src/nfa.rs:29:1: 29:9>::is_accepting(_1: &Nfa, _2: &[usize]) -> bool {",
  [([],
    "_5 = core::slice::<impl [usize]>::windows(copy _2, const 2_usize) -> [return: bb1, unwind unreachable];"),
   (["_4 = &mut _5;"],
    "_3 = <Windows<'_, usize> as Iterator>::all::<{closure@src/nfa.rs:92:35: 92:43}>(move _4, const ZeroSized: {closure@src/nfa.rs:92:35: 92:43}) -> [return: bb2, unwind unreachable];"),
   ([],
    "switchInt(move _3) -> [0: bb3, otherwise: bb5];"),
   ([],
    "_7 = Arguments::<'_>::from_str(const \"NFA subsets must be sorted and duplicate-free\") -> [return: bb4, unwind unreachable];"),
   ([],
    "_6 = panic_fmt(move _7) -> unwind unreachable;"),
   (["_10 = &((*_1).2: usize);"],
    "_9 = core::slice::<impl [usize]>::binary_search(copy _2, copy _10) -> [return: bb6, unwind unreachable];"),
   (["_8 = &_9;"],
    "_0 = Result::<usize, usize>::is_ok(move _8) -> [return: bb7, unwind unreachable];"),
   ([],
    "return;")]⟩

def callbackCapture : Capture := ⟨51730, 51742,
  "fn nfa::<impl at src/nfa.rs:29:1: 29:9>::is_accepting::{closure#0}(_1: &mut {closure@src/nfa.rs:92:35: 92:43}, _2: &[usize]) -> bool {",
  [(["_4 = const 0_usize;", "_5 = PtrMetadata(copy _2);", "_6 = Lt(copy _4, copy _5);"],
    "assert(move _6, \"index out of bounds: the length is {} but the index is {}\", move _5, copy _4) -> [success: bb1, unwind unreachable];"),
   (["_3 = copy (*_2)[_4];", "_8 = const 1_usize;", "_9 = PtrMetadata(copy _2);", "_10 = Lt(copy _8, copy _9);"],
    "assert(move _10, \"index out of bounds: the length is {} but the index is {}\", move _9, copy _8) -> [success: bb2, unwind unreachable];"),
   (["_7 = copy (*_2)[_8];", "_0 = Lt(move _3, move _7);"],
    "return;")]⟩

private def arg (base : Nat) (path : List Step := []) : Arg := .at ⟨base, path⟩
private def call (dst : Nat) (callee : String) (args : List Arg) (next : Nat) : End :=
  .call ⟨dst, []⟩ callee args next
private def assign (dst : Nat) (value : Rhs) : Loc × Rhs := (⟨dst, []⟩, value)
private def borrow (dst src : Nat) (path : List Step := []) : Loc × Rhs := assign dst (.ref ⟨src, path⟩)

def code : List Code :=
  [⟨[], call 5 windowsName [arg 2, .nat 2] 1⟩,
   ⟨[borrow 4 5], call 3 allName [arg 4, .named callbackName] 2⟩,
   ⟨[], .switch (arg 3) [(0, 3)] (some 5)⟩,
   ⟨[], call 7 formatName [.str panicMessage] 4⟩,
   ⟨[], .stop⟩,
   ⟨[borrow 10 1 [.deref, .field 2]], call 9 searchName [arg 2, arg 10] 6⟩,
   ⟨[borrow 8 9], call 0 isOkName [arg 8] 7⟩,
   ⟨[], .ret⟩]

def callbackCode : List Code :=
  [⟨[assign 4 (.use (.nat 0)), assign 5 (.op "PtrMetadata" [arg 2]),
      assign 6 (.op "Lt" [arg 4, arg 5])], .check true (arg 6) 1⟩,
   ⟨[assign 3 (.use (arg 2 [.deref, .index 4])), assign 8 (.use (.nat 1)),
      assign 9 (.op "PtrMetadata" [arg 2]), assign 10 (.op "Lt" [arg 8, arg 9])], .check true (arg 10) 2⟩,
   ⟨[assign 7 (.use (arg 2 [.deref, .index 8])), assign 0 (.op "Lt" [arg 3, arg 7])], .ret⟩]

#guard decide (compile capture.text = some code)
#guard decide (compile callbackCapture.text = some callbackCode)

private def blank : Store := fun _ => .node "()" []
private def noServices : World := ⟨fun _ => 0, fun _ => none, fun _ _ _ => none⟩

private def fromBool : Val → Option Bool
  | .bool b => some b
  | _ => none

def runWindow (p : List Code) (window : List Nat) : Option Bool := do
  let s := (blank.set 2 (.ref 11 [])).set 11 (encoded window)
  let t ← run noServices p 3 0 s
  fromBool (t 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem callback_pair (a b : Nat) : runWindow callbackCode [a, b] = some (decide (a < b)) := by
  simp [runWindow, callbackCode, blank, noServices, fromBool, encoded, arg, assign, run, assignAll,
    End.next, Arg.eval, Rhs.eval, load, store, locate, walk, sub, put, Store.set, truth,
    unaryValue, binaryValue, binary]

theorem callback_short (window : List Nat) (short : window.length < 2) :
    runWindow callbackCode window = none := by
  rcases window with _ | ⟨a, tail⟩
  · rfl
  · rcases tail with _ | ⟨b, tail⟩
    · rfl
    · simp at short
      omega

private def windows : List Nat → List (Nat × Nat)
  | a :: b :: tail => (a, b) :: windows (b :: tail)
  | _ => []

def ordered (ids : List Nat) : Bool := (windows ids).all (fun (a, b) => decide (a < b))

private def allWindows (p : List Code) : List (Nat × Nat) → Option Bool
  | [] => some true
  | (a, b) :: tail => do
    if ← runWindow p [a, b] then allWindows p tail else return false

private theorem allWindows_pairs (pairs : List (Nat × Nat)) :
    allWindows callbackCode pairs = some (pairs.all (fun (a, b) => decide (a < b))) := by
  induction pairs with
  | nil => rfl
  | cons pair tail ih =>
    rcases pair with ⟨a, b⟩
    by_cases h : a < b <;> simp [allWindows, callback_pair, h, ih]

theorem ordered_of_pairwise (ids : List Nat) (sorted : ids.Pairwise (· < ·)) : ordered ids = true := by
  induction ids with
  | nil => rfl
  | cons a tail ih =>
    cases tail with
    | nil => rfl
    | cons b tail =>
      have pair : a < b := (List.pairwise_cons.mp sorted).1 b (by simp)
      have orderedTail := ih (List.pairwise_cons.mp sorted).2
      simpa [ordered, windows, pair] using orderedTail

theorem ordered_iff_pairwise (ids : List Nat) : ordered ids = true ↔ ids.Pairwise (· < ·) := by
  refine ⟨?_, ordered_of_pairwise ids⟩
  induction ids with
  | nil => intro _; exact .nil
  | cons a tail ih =>
    cases tail with
    | nil => simp
    | cons b tail =>
      intro passes
      have both : (decide (a < b) && ordered (b :: tail)) = true := passes
      simp only [Bool.and_eq_true] at both
      obtain ⟨less, orderedTail⟩ := both
      have pair := of_decide_eq_true less
      have suffix := ih orderedTail
      refine List.pairwise_cons.mpr ⟨?_, suffix⟩
      intro next present
      rcases List.mem_cons.mp present with same | later
      · simpa [same] using pair
      · exact Nat.lt_trans pair ((List.pairwise_cons.mp suffix).1 next later)

abbrev Search := List Nat → Nat → Option (Except Nat Nat)
private def searchResult : Except Nat Nat → Val
  | .ok k => .node "Ok" [.nat k]
  | .error k => .node "Err" [.nat k]
private def searchSuccess : Except Nat Nat → Bool
  | .ok _ => true
  | .error _ => false
private def readRef (s : Store) : Val → Option Val
  | .ref r p => sub (s r) p
  | _ => none
private def callbackToken : Val := .node "AdjacentOrderCallback" []

private def services (cmp : List Code) (search : Search) : World where
  tagNumber _ := 0
  const c := if c = callbackName then some callbackToken else none
  call name args s :=
    match name, args with
    | "core::slice::<impl [usize]>::windows", [slice, .nat 2] => do
      let ids ← (readRef s slice).bind decodeSubset
      return (.node "Windows" [encoded ids], s)
    | "<Windows<'_, usize> as Iterator>::all::<{closure@src/nfa.rs:92:35: 92:43}>",
        [iterator, .node "AdjacentOrderCallback" []] => do
      let .node "Windows" [slice] ← readRef s iterator | none
      let ids ← decodeSubset slice
      let ok ← allWindows cmp (windows ids)
      return (.bool ok, s)
    | "Arguments::<'_>::from_str", [.str message] => some (.node "Arguments" [.str message], s)
    | "core::slice::<impl [usize]>::binary_search", [slice, key] => do
      let ids ← (readRef s slice).bind decodeSubset
      let .nat k ← readRef s key | none
      let result ← search ids k
      return (searchResult result, s)
    | "Result::<usize, usize>::is_ok", [result] => do
      let .node tag [_] ← readRef s result | none
      return (.bool (tag == "Ok"), s)
    | _, _ => none

def expected (search : Search) (ids : List Nat) (accept : Nat) : Option Bool :=
  if ordered ids then (search ids accept).map searchSuccess else none

private def entered (ids : List Nat) (accept : Nat) : Store :=
  let frame := (blank.set 1 (.ref 11 [])).set 2 (.ref 12 [])
  (frame.set 11 (.node "Nfa" [.node "()" [], .nat 0, .nat accept])).set 12 (encoded ids)

private def execute (cmp body : List Code) (search : Search) (ids : List Nat) (accept : Nat) : Option Bool :=
  (run (services cmp search) body 6 0 (entered ids accept)).bind fun final => fromBool (final 0)

private def tested (ids : List Nat) (accept : Nat) (check : Bool) : Store :=
  (((entered ids accept).set 5 (.node "Windows" [encoded ids])).set 4 (.ref 5 [])).set 3 (.bool check)

local macro "acceptBlock" "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (rw [run]
   simp [services, entered, blank, code, arg, call, assign, borrow,
     assignAll, Rhs.eval, Arg.eval, End.next, load, store, locate, walk, sub, put, truth, Store.set,
     windowsName, allName, callbackName, formatName, searchName, isOkName, panicMessage,
     callbackToken, readRef, fromBool, searchResult, searchSuccess, $facts,*]))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
private theorem reachedCheck (search : Search) (ids : List Nat) (accept fuel : Nat) (b : Bool)
    (orderedEq : ordered ids = b) :
    run (services callbackCode search) code (fuel + 3) 0 (entered ids accept) =
      run (services callbackCode search) code fuel (if b then 5 else 3) (tested ids accept b) := by
  have flags : allWindows callbackCode (windows ids) = some b := by
    rw [allWindows_pairs]
    exact congrArg some orderedEq
  cases b <;> iterate 3 acceptBlock [flags, tested]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
theorem execute_exact (search : Search) (ids : List Nat) (accept : Nat) :
    execute callbackCode code search ids accept = expected search ids accept := by
  unfold execute
  cases order : ordered ids with
  | false =>
    rw [reachedCheck search ids accept 3 false order]
    simp only [Bool.false_eq_true, ↓reduceIte, expected, order]
    iterate 2 acceptBlock [tested]
  | true =>
    rw [reachedCheck search ids accept 3 true order]
    simp only [↓reduceIte, expected, order]
    cases found : search ids accept with
    | none => acceptBlock [tested, found]
    | some value =>
      cases value <;> iterate 3 acceptBlock [tested, found]

def check (image : Array String) : Bool :=
  (capture.check image && callbackCapture.check image) &&
    (decide (compile capture.text = some code) && decide (compile callbackCapture.text = some callbackCode))

def runChecked (image : Array String) (search : Search) (ids : List Nat) (accept : Nat) : Option Bool := do
  if check image then
    let cb ← compile callbackCapture.text
    let body ← compile capture.text
    execute cb body search ids accept
  else none

theorem checked_exact {image : Array String} (ok : check image = true)
    (search : Search) (ids : List Nat) (accept : Nat) :
    runChecked image search ids accept = expected search ids accept := by
  have lowering := ok
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at lowering
  simp [runChecked, ok, lowering.2.1, lowering.2.2, execute_exact]

theorem checked_unordered {image : Array String} (ok : check image = true)
    (search : Search) (ids : List Nat) (accept : Nat) (bad : ¬ids.Pairwise (· < ·)) :
    runChecked image search ids accept = none := by
  rw [checked_exact ok]
  have rejected : ordered ids ≠ true := fun passed => bad ((ordered_iff_pairwise ids).mp passed)
  simp [expected, rejected]

end RegexRel.OneReader.NfaAccept
