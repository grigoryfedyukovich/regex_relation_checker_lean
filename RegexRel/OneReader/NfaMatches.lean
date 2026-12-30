import RegexRel.OneReader.LinkedBodies

/-! The pinned NFA matching loop and its release events in the value store. -/
namespace RegexRel.OneReader.NfaMatches

open LinkedBodies (Capture)

private def startName := "Nfa::start_subset"
private def charsName := "core::str::<impl str>::chars"
private def intoIterName := "<Chars<'_> as IntoIterator>::into_iter"
private def nextName := "<Chars<'_> as Iterator>::next"
private def derefName := "<Vec<usize> as Deref>::deref"
private def stepName := "Nfa::step"
private def emptyName := "Vec::<usize>::is_empty"
private def acceptName := "Nfa::is_accepting"

def capture : Capture := ⟨51832, 51861,
  "fn nfa::<impl at src/nfa.rs:29:1: 29:9>::matches(_1: &Nfa, _2: &str) -> bool {",
  [([],
    "_3 = Nfa::start_subset(copy _1) -> [return: bb1, unwind unreachable];"),
   ([],
    "_5 = core::str::<impl str>::chars(copy _2) -> [return: bb2, unwind unreachable];"),
   ([],
    "_4 = <Chars<'_> as IntoIterator>::into_iter(move _5) -> [return: bb3, unwind unreachable];"),
   (["_6 = move _4;"],
    "goto -> bb4;"),
   (["_8 = &mut _6;"],
    "_7 = <Chars<'_> as Iterator>::next(copy _8) -> [return: bb5, unwind unreachable];"),
   (["_9 = discriminant(_7);"],
    "switchInt(move _9) -> [0: bb8, 1: bb7, otherwise: bb6];"),
   ([],
    "unreachable;"),
   (["_10 = copy ((_7 as Some).0: char);", "_13 = &_3;"],
    "_12 = <Vec<usize> as Deref>::deref(copy _13) -> [return: bb9, unwind unreachable];"),
   (["_17 = &_3;"],
    "_16 = <Vec<usize> as Deref>::deref(copy _17) -> [return: bb14, unwind unreachable];"),
   ([],
    "_11 = Nfa::step(copy _1, copy _12, copy _10) -> [return: bb10, unwind unreachable];"),
   ([],
    "drop(_3) -> [return: bb11, unwind unreachable];"),
   (["_3 = move _11;", "_15 = &_3;"],
    "_14 = Vec::<usize>::is_empty(move _15) -> [return: bb12, unwind unreachable];"),
   ([],
    "switchInt(move _14) -> [0: bb4, otherwise: bb13];"),
   (["_0 = const false;"],
    "drop(_3) -> [return: bb16, unwind unreachable];"),
   ([],
    "_0 = Nfa::is_accepting(copy _1, copy _16) -> [return: bb15, unwind unreachable];"),
   ([],
    "drop(_3) -> [return: bb16, unwind unreachable];"),
   ([],
    "return;")]⟩

private def arg (base : Nat) (path : List Step := []) : Arg := .at ⟨base, path⟩
private def call (dst : Nat) (callee : String) (args : List Arg) (next : Nat) : End :=
  .call ⟨dst, []⟩ callee args next
private def copy (dst src : Nat) (path : List Step := []) : Loc × Rhs :=
  (⟨dst, []⟩, .use (arg src path))
private def borrow (dst src : Nat) : Loc × Rhs := (⟨dst, []⟩, .ref ⟨src, []⟩)

def code : List Code :=
  [⟨[], call 3 startName [arg 1] 1⟩,
   ⟨[], call 5 charsName [arg 2] 2⟩,
   ⟨[], call 4 intoIterName [arg 5] 3⟩,
   ⟨[copy 6 4], .goto 4⟩,
   ⟨[borrow 8 6], call 7 nextName [arg 8] 5⟩,
   ⟨[(⟨9, []⟩, .disc ⟨7, []⟩)], .switch (arg 9) [(0, 8), (1, 7)] (some 6)⟩,
   ⟨[], .stop⟩,
   ⟨[copy 10 7 [.variant "Some", .field 0], borrow 13 3], call 12 derefName [arg 13] 9⟩,
   ⟨[borrow 17 3], call 16 derefName [arg 17] 14⟩,
   ⟨[], call 11 stepName [arg 1, arg 12, arg 10] 10⟩,
   ⟨[], .drop ⟨3, []⟩ 11⟩,
   ⟨[copy 3 11, borrow 15 3], call 14 emptyName [arg 15] 12⟩,
   ⟨[], .switch (arg 14) [(0, 4)] (some 13)⟩,
   ⟨[(⟨0, []⟩, .use (.bool false))], .drop ⟨3, []⟩ 16⟩,
   ⟨[], call 0 acceptName [arg 1, arg 16] 15⟩,
   ⟨[], .drop ⟨3, []⟩ 16⟩,
   ⟨[], .ret⟩]

#guard decide (compile capture.text = some code)

structure Model where
  start : Option (List Nat)
  step : List Nat → Char → Option (List Nat)
  accept : Nat
  stepEmpty : ∀ c, step [] c = some []

def Model.from (m : Model) (word : List Char) (ids : List Nat) : Option Bool :=
  (word.foldlM m.step ids).map (·.contains m.accept)

def Model.matches (m : Model) (input : String) : Option Bool :=
  m.start.bind (m.from input.toList)

private theorem fold_empty (m : Model) (word : List Char) :
    word.foldlM m.step [] = some [] := by
  induction word with
  | nil => rfl
  | cons c tail ih => simpa [List.foldlM, m.stepEmpty] using ih

/-- Each transition releases its old vector, and each successful exit releases
the last vector. -/
def Model.scan (m : Model) : List Char → List Nat → Option (Bool × List (List Nat))
  | [], ids => some (ids.contains m.accept, [ids])
  | c :: tail, ids => do
    let next ← m.step ids c
    if next.isEmpty then return (false, [ids, []])
    else (m.scan tail next).map fun (accepts, dropped) => (accepts, ids :: dropped)

def Model.replay (m : Model) (input : String) : Option (Bool × List (List Nat)) :=
  m.start.bind (m.scan input.toList)

theorem Model.scan_answer (m : Model) (word : List Char) (ids : List Nat) :
    (m.scan word ids).map Prod.fst = m.from word ids := by
  induction word generalizing ids with
  | nil => rfl
  | cons c tail ih =>
    cases stepped : m.step ids c with
    | none => simp [Model.scan, Model.from, List.foldlM, stepped]
    | some next =>
      cases next with
      | nil => simp [Model.scan, Model.from, List.foldlM, stepped, fold_empty]
      | cons id rest =>
        simp only [Model.scan, Model.from, List.foldlM, stepped, Option.bind_eq_bind, Option.bind_some,
          List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Option.map_map]
        exact ih _

theorem Model.replay_answer (m : Model) (input : String) : (m.replay input).map Prod.fst = m.matches input := by
  cases started : m.start <;> simp [Model.replay, Model.matches, started, Model.scan_answer]

def encoded (ids : List Nat) : Val := .node "slice" (ids.map .nat)
private def chars (word : List Char) : Val := .node "Chars" (word.map .char)
private def emptyChar : Val := .node "None" []
private def someChar (c : Char) : Val := .node "Some" [.char c]
private def vecRef : Val := .ref 3 []
private def iterRef : Val := .ref 6 []

/-- Slot eighteen sits beyond the captured locals and records releases. -/
def releases (s : Store) : List Val :=
  match s 18 with
  | .node "Releases" entries => entries
  | _ => []

private def recordRelease (s : Store) (v : Val) : Store :=
  s.set 18 (.node "Releases" (releases s ++ [v]))

/-- The call interface allows a subset invariant at the first-party edges. -/
structure Callees (w : World) (m : Model) (nfa : Val) (valid : List Nat → Prop := fun _ => True) : Prop where
  noneTag : w.tagNumber "None" = 0
  someTag : w.tagNumber "Some" = 1
  start (s : Store) : w.call startName [nfa] s = m.start.map (fun ids => (encoded ids, s))
  chars (s : Store) (input : String) : w.call charsName [.str input] s = some (NfaMatches.chars input.toList, s)
  intoIter (s : Store) (word : List Char) :
    w.call intoIterName [NfaMatches.chars word] s = some (NfaMatches.chars word, s)
  nextNil (s : Store) : s 6 = NfaMatches.chars [] → w.call nextName [iterRef] s = some (emptyChar, s)
  nextCons (s : Store) (c : Char) (word : List Char) : s 6 = NfaMatches.chars (c :: word) →
    w.call nextName [iterRef] s = some (someChar c, s.set 6 (NfaMatches.chars word))
  deref (s : Store) : w.call derefName [vecRef] s = some (vecRef, s)
  step (s : Store) (ids : List Nat) (c : Char) : valid ids → s 3 = encoded ids →
    w.call stepName [nfa, vecRef, .char c] s = (m.step ids c).map (fun out => (encoded out, s))
  empty (s : Store) (ids : List Nat) : s 3 = encoded ids →
    w.call emptyName [vecRef] s = some (.bool ids.isEmpty, s)
  accept (s : Store) (ids : List Nat) : valid ids → s 3 = encoded ids →
    w.call acceptName [nfa, vecRef] s = some (.bool (ids.contains m.accept), s)
  drop (s : Store) (ids : List Nat) : s 3 = encoded ids →
    w.call "@drop" [vecRef, encoded ids] s = some (.node "()" [], recordRelease s (encoded ids))
  startValid {ids : List Nat} : m.start = some ids → valid ids
  stepValid {ids next : List Nat} {c : Char} : valid ids → m.step ids c = some next → valid next

def loopFuel : List Char → Nat
  | [] => 6
  | _ :: tail => loopFuel tail + 7

def fuel (input : String) : Nat := loopFuel input.toList + 4

local macro "matchBlock" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (rw [run]
   simp [code, call, arg, copy, borrow, assignAll, End.next, Arg.eval, Rhs.eval, load,
     store, locate, walk, sub, put, dropArgs, finishDrop, truth, vecRef, iterRef, emptyChar, someChar, $h,*]))

@[local simp] private theorem setSame (s : Store) (k : Nat) (v : Val) :
    s.set k v k = v := by simp [Store.set]

@[local simp] private theorem setOther (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) :
    s.set k v j = s j := by simp [Store.set, ne]

@[local simp] private theorem releases_other (s : Store) {k : Nat} (v : Val) (ne : 18 ≠ k) :
    releases (s.set k v) = releases s := by simp [releases, ne]

@[local simp] private theorem releases_record (s : Store) (v : Val) :
    releases (recordRelease s v) = releases s ++ [v] := by simp [releases, recordRelease]

@[local simp] private theorem record_reads (s : Store) {k : Nat} (v : Val) (ne : k ≠ 18) :
    recordRelease s v k = s k := by simp [recordRelease, ne]

def observation (s : Store) : Val × List Val := (s 0, releases s)

def expected (s : Store) (result : Bool × List (List Nat)) : Val × List Val :=
  (.bool result.1, releases s ++ result.2.map encoded)

private theorem loopFuel_enough (word : List Char) : 6 ≤ loopFuel word := by
  induction word with
  | nil => decide
  | cons _ _ ih => exact Nat.le_trans ih (Nat.le_add_right ..)

private def result (t : Store) : Val := t 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4500000 in
set_option linter.unusedSimpArgs false in
private theorem run_loop (w : World) (m : Model) (nfa : Val)
    {valid : List Nat → Prop} (calls : Callees w m nfa valid)
    (word : List Char) (ids : List Nat) (s : Store) (reserve : Nat)
    (receiver : s 1 = nfa) (subset : s 3 = encoded ids) (iterator : s 6 = chars word) (admitted : valid ids) :
    (run w code (reserve + loopFuel word) 4 s).map observation = (m.scan word ids).map (expected s) := by
  induction word generalizing ids s with
  | nil =>
    have nextCall := calls.nextNil (s.set 8 iterRef) (by simp [iterator])
    let tested := (((s.set 8 iterRef).set 7 emptyChar).set 9 (.nat 0)).set 17 vecRef
    have derefCall := calls.deref tested
    have acceptCall := calls.accept (tested.set 16 vecRef) ids admitted (by simp [tested, subset])
    have dropCall := calls.drop ((tested.set 16 vecRef).set 0 (.bool (ids.contains m.accept))) ids
      (by simp [tested, subset])
    simp only [tested, vecRef, iterRef, emptyChar, List.contains_eq_mem] at nextCall derefCall acceptCall dropCall
    change (run w code (reserve + 6) 4 s).map observation = some (expected s (ids.contains m.accept, [ids]))
    iterate 6 matchBlock [nextCall, calls.noneTag, derefCall, acceptCall, dropCall, receiver,
      subset, observation, expected]
  | cons c tail ih =>
    have nextCall := calls.nextCons (s.set 8 iterRef) c tail (by simp [iterator])
    let readChar := ((((s.set 8 iterRef).set 6 (chars tail)).set 7 (someChar c)).set 9 (.nat 1)).set 10 (.char c)
    let borrowed := readChar.set 13 vecRef
    let prepared := borrowed.set 12 vecRef
    have derefCall := calls.deref borrowed
    have stepCall := calls.step prepared ids c admitted (by simp [prepared, borrowed, readChar, subset])
    simp only [prepared, borrowed, readChar, vecRef, iterRef, someChar] at nextCall derefCall stepCall
    rw [loopFuel, ← Nat.add_assoc]
    cases moved : m.step ids c with
    | none =>
      simp only [moved, Option.map_none] at stepCall
      have output : m.scan (c :: tail) ids = none := by simp [Model.scan, moved]
      rw [output, Option.map_none]
      iterate 4 matchBlock [nextCall, calls.someTag, derefCall, stepCall, receiver]
    | some next =>
      simp only [moved, Option.map_some] at stepCall
      let movedStore := prepared.set 11 (encoded next)
      let dropped := (recordRelease movedStore (encoded ids)).set 3 .released
      let updated := (dropped.set 3 (encoded next)).set 15 vecRef
      have dropCall := calls.drop movedStore ids (by simp [movedStore, prepared, borrowed, readChar, subset])
      have emptyCall := calls.empty updated next (by simp [updated])
      simp only [updated, dropped, movedStore, prepared, borrowed, readChar, vecRef, iterRef, someChar] at dropCall emptyCall
      cases next with
      | nil =>
        have enough := loopFuel_enough tail
        have fuelLeft : reserve + loopFuel tail = (reserve + loopFuel tail - 2) + 2 := by omega
        rw [fuelLeft]
        have lastDrop := calls.drop ((updated.set 14 (.bool true)).set 0 (.bool false)) [] (by simp [updated])
        simp only [updated, dropped, movedStore, prepared, borrowed, readChar, vecRef, iterRef, someChar] at lastDrop
        simp only [Model.scan, moved, Option.bind_eq_bind, Option.bind_some, List.isEmpty_nil, ↓reduceIte,
          Option.map_some, Option.pure_def]
        iterate 9 matchBlock [nextCall, calls.someTag, derefCall, stepCall, dropCall, emptyCall, lastDrop,
          receiver, subset, observation, expected, List.append_assoc]
      | cons k ks =>
        simp only [Model.scan, moved, Option.bind_eq_bind, Option.bind_some, List.isEmpty_cons, Bool.false_eq_true,
          ↓reduceIte]
        iterate 7 matchBlock [nextCall, calls.someTag, derefCall, stepCall, dropCall, emptyCall, receiver, subset]
        have continued := ih (k :: ks) (updated.set 14 (.bool false)) (by simp [updated, dropped, movedStore,
          prepared, borrowed, readChar, receiver]) (by simp [updated]) (by simp [updated, dropped, movedStore,
          prepared, borrowed, readChar]) (calls.stepValid admitted moved)
        change (run w code (reserve + loopFuel tail) 4 (updated.set 14 (.bool false))).map observation = _
        rw [continued]
        have effects : expected (updated.set 14 (.bool false)) = expected s ∘ (fun x => (x.1, ids :: x.2)) := by
          funext x
          simp [expected, updated, dropped, movedStore, prepared, borrowed, readChar, List.append_assoc]
        rw [effects]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4500000 in
set_option linter.unusedSimpArgs false in
theorem run_releases (w : World) (m : Model) (nfa : Val) {valid : List Nat → Prop} (calls : Callees w m nfa valid)
    (input : String) (s : Store) (reserve : Nat) (receiver : s 1 = nfa) (subject : s 2 = .str input) :
    (run w code (reserve + fuel input) 0 s).map observation = (m.replay input).map (expected s) := by
  have startCall := calls.start s
  rw [fuel, ← Nat.add_assoc]
  cases started : m.start with
  | none =>
    simp only [started, Option.map_none] at startCall
    simp only [Model.replay, started, Option.bind_none, Option.map_none]
    matchBlock [startCall, receiver]
  | some ids =>
    simp only [started, Option.map_some] at startCall
    have charsCall := calls.chars (s.set 3 (encoded ids)) input
    have intoIterCall := calls.intoIter ((s.set 3 (encoded ids)).set 5 (chars input.toList)) input.toList
    simp only [Model.replay, started, Option.bind_some]
    iterate 4 matchBlock [startCall, charsCall, intoIterCall, receiver, subject]
    let chs := chars input.toList
    let entered := (((s.set 3 (encoded ids)).set 5 chs).set 4 chs).set 6 chs
    have scanned := run_loop w m nfa calls input.toList ids entered reserve
      (by simpa [entered] using receiver) rfl rfl (calls.startValid started)
    have effects : expected entered = expected s := by
      funext x
      simp [expected, entered]
    rw [effects] at scanned
    exact scanned

theorem run_matches (w : World) (m : Model) (nfa : Val) {valid : List Nat → Prop} (calls : Callees w m nfa valid)
    (input : String) (s : Store) (reserve : Nat) (receiver : s 1 = nfa) (subject : s 2 = .str input) :
    (run w code (reserve + fuel input) 0 s).map result = (m.matches input).map Val.bool := by
  have projected := congrArg (Option.map Prod.fst) (run_releases w m nfa calls input s reserve receiver subject)
  rw [← m.replay_answer input]
  cases ran : run w code (reserve + fuel input) 0 s <;> cases modeled : m.replay input <;>
    simp [ran, modeled, result, observation, expected] at projected ⊢
  exact projected

theorem returns (w : World) (m : Model) (nfa : Val) {valid : List Nat → Prop} (calls : Callees w m nfa valid)
    (input : String) (s : Store) (receiver : s 1 = nfa) (subject : s 2 = .str input)
    (answer : Bool) (modeled : m.matches input = some answer) :
    Returns w code 0 s (fun final => final 0 = .bool answer) := by
  have ran := run_matches w m nfa calls input s 0 receiver subject
  rw [Nat.zero_add, modeled, Option.map_some] at ran
  cases output : run w code (fuel input) 0 s with
  | none => simp [output] at ran
  | some final =>
    refine ⟨fuel input, final, ?_, run_add_fuel output⟩
    simpa [output, result] using ran

private def readNat : Val → Option Nat | .nat n => some n | _ => none
def decodeSubset : Val → Option (List Nat)
  | .node "slice" ids => ids.mapM readNat
  | _ => none

@[simp] theorem decode_encoded (ids : List Nat) : decodeSubset (encoded ids) = some ids := by
  simp only [decodeSubset, encoded]
  induction ids with
  | nil => rfl
  | cons id rest ih => simp [List.mapM_cons, readNat, ih]

def readSubset (s : Store) : Option (List Nat) := decodeSubset (s 3)

@[simp] theorem readSubset_encoded (s : Store) (ids : List Nat)
    (held : s 3 = encoded ids) : readSubset s = some ids := by
  simp [readSubset, held]

def world (m : Model) : World where
  tagNumber t := if t = "Some" then 1 else 0
  const _ := none
  call name args s :=
    match name, args with
    | "Nfa::start_subset", [_] => m.start.map (fun ids => (encoded ids, s))
    | "core::str::<impl str>::chars", [.str input] => some (chars input.toList, s)
    | "<Chars<'_> as IntoIterator>::into_iter", [iter@(.node "Chars" _)] => some (iter, s)
    | "<Chars<'_> as Iterator>::next", [.ref 6 []] =>
      match s 6 with
      | .node "Chars" [] => some (emptyChar, s)
      | .node "Chars" (.char c :: tail) => some (someChar c, s.set 6 (.node "Chars" tail))
      | _ => none
    | "<Vec<usize> as Deref>::deref", [.ref 3 []] => some (vecRef, s)
    | "Nfa::step", [_, .ref 3 [], .char c] => do
      let ids ← readSubset s
      let next ← m.step ids c
      return (encoded next, s)
    | "Vec::<usize>::is_empty", [.ref 3 []] => (readSubset s).map (fun ids => (.bool ids.isEmpty, s))
    | "Nfa::is_accepting", [_, .ref 3 []] =>
      (readSubset s).map (fun ids => (.bool (ids.contains m.accept), s))
    | "@drop", [.ref 3 [], owner] => some (.node "()" [], recordRelease s owner)
    | _, _ => none

theorem world_callees (m : Model) (nfa : Val) : Callees (world m) m nfa := by
  constructor
  · rfl
  · rfl
  · intro s; rfl
  · intro s input; rfl
  · intro s word; rfl
  · intro s held; simp [world, nextName, iterRef, held, chars]
  · intro s c word held; simp [world, nextName, iterRef, held, chars]
  · intro s; rfl
  · intro s ids c _ held
    simp [world, stepName, vecRef, readSubset_encoded s ids held, Option.map_eq_bind, Function.comp_def]
  · intro s ids held; simp [world, emptyName, vecRef, readSubset_encoded s ids held]
  · intro s ids _ held; simp [world, acceptName, vecRef, readSubset_encoded s ids held]
  · intro s ids _; rfl
  · intro ids _; trivial
  · intro ids next c _ _; trivial

def withAcceptance (w : World) (accept : List Nat → Option Bool) : World :=
  { w with call := fun name args s =>
      if name = acceptName then
        match args with
        | [_, .ref 3 []] => (readSubset s).bind fun ids => (accept ids).map fun b => (.bool b, s)
        | _ => none
      else w.call name args s }

theorem withAcceptance_callees {w : World} {m : Model} {nfa : Val} {valid : List Nat → Prop}
    (calls : Callees w m nfa) (accept : List Nat → Option Bool)
    (initial : ∀ ids, m.start = some ids → valid ids)
    (continues : ∀ ids next c, valid ids → m.step ids c = some next → valid next)
    (correct : ∀ ids, valid ids → accept ids = some (ids.contains m.accept)) :
    Callees (withAcceptance w accept) m nfa valid := by
  constructor
  · exact calls.noneTag
  · exact calls.someTag
  · exact calls.start
  · exact calls.chars
  · exact calls.intoIter
  · exact calls.nextNil
  · exact calls.nextCons
  · exact calls.deref
  · intro s ids c _ held
    exact calls.step s ids c trivial held
  · exact calls.empty
  · intro s ids admissible held
    simp [withAcceptance, vecRef, readSubset_encoded s ids held, correct ids admissible]
  · exact calls.drop
  · exact initial _
  · exact continues _ _ _

def withStep (w : World) (step : List Nat → Char → Store → Option Val) : World :=
  { w with call := fun name args s =>
      if name = stepName then
        match args with
        | [_, .ref 3 [], .char c] => (readSubset s).bind fun ids => (step ids c s).map (·, s)
        | _ => none
      else w.call name args s }

theorem withStep_callees {w : World} {m : Model} {nfa : Val} {valid : List Nat → Prop}
    (calls : Callees w m nfa valid) (step : List Nat → Char → Store → Option Val)
    (correct : ∀ ids c s, valid ids → step ids c s = (m.step ids c).map encoded) :
    Callees (withStep w step) m nfa valid := by
  constructor
  · exact calls.noneTag
  · exact calls.someTag
  · exact calls.start
  · exact calls.chars
  · exact calls.intoIter
  · exact calls.nextNil
  · exact calls.nextCons
  · exact calls.deref
  · intro s ids c admitted held
    simp [withStep, vecRef, readSubset_encoded s ids held, correct ids c s admitted, Option.map_map, Function.comp_def]
  · exact calls.empty
  · exact calls.accept
  · exact calls.drop
  · exact calls.startValid
  · exact calls.stepValid

def check (image : Array String) : Bool :=
  capture.check image && decide (compile capture.text = some code)

def runCheckedReleases (image : Array String) (w : World) (input : String) (s : Store) :
    Option (Val × List Val) :=
  if check image then
    (compile capture.text).bind fun g => (run w g (fuel input) 0 s).map observation
  else none

def runChecked (image : Array String) (w : World) (input : String) (s : Store) : Option Val :=
  (runCheckedReleases image w input s).map Prod.fst

theorem checked_releases {image : Array String} (ok : check image = true)
    (w : World) (m : Model) (nfa : Val) {valid : List Nat → Prop} (calls : Callees w m nfa valid)
    (input : String) (s : Store) (receiver : s 1 = nfa) (subject : s 2 = .str input) :
    runCheckedReleases image w input s = (m.replay input).map (expected s) := by
  have lowering := ok
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at lowering
  simpa [runCheckedReleases, ok, lowering.2] using run_releases w m nfa calls input s 0 receiver subject

theorem checked_matches {image : Array String} (ok : check image = true)
    (w : World) (m : Model) (nfa : Val) {valid : List Nat → Prop} (calls : Callees w m nfa valid)
    (input : String) (s : Store) (receiver : s 1 = nfa) (subject : s 2 = .str input) :
    runChecked image w input s = (m.matches input).map Val.bool := by
  have lowering := ok
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at lowering
  unfold runChecked runCheckedReleases
  simp only [ok, ↓reduceIte, lowering.2, Option.bind_some, Option.map_map]
  change (run w code (fuel input) 0 s).map result = _
  simpa only [Nat.zero_add] using run_matches w m nfa calls input s 0 receiver subject

end RegexRel.OneReader.NfaMatches
