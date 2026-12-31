import RegexRel.OneReader.NfaMatches
import RegexRel.RustNfaStep
import RegexRel.RustDebugChar

/-! The pinned transition body and its nested, deduplicating target scans.
Character-set membership and epsilon closure are explicit call boundaries. -/
namespace RegexRel.OneReader.NfaStep

open LinkedBodies (Capture)
open RustNfaArena (Nfa State Transition)
open RustNfaClosure (Worklist)
open NfaMatches (encoded decodeSubset)

private def lenName := "Vec::<State>::len"
private def marksName := "std::vec::from_elem::<bool>"
private def targetsName := "Vec::<usize>::new"
private def iterIdsName := "<&[usize] as IntoIterator>::into_iter"
private def nextIdName := "<std::slice::Iter<'_, usize> as Iterator>::next"
private def stateName := "<Vec<State> as std::ops::Index<usize>>::index"
private def closureName := "Nfa::epsilon_closure::<Vec<usize>>"
private def iterEdgesName := "<&Vec<Transition> as IntoIterator>::into_iter"
private def nextEdgeName := "<std::slice::Iter<'_, Transition> as Iterator>::next"
private def containsName := "CharSet::contains"
private def markName := "<Vec<bool> as std::ops::Index<usize>>::index"
private def markMutName := "<Vec<bool> as IndexMut<usize>>::index_mut"
private def pushName := "Vec::<usize>::push"

def capture : Capture := ⟨51507, 51564,
  "fn nfa::<impl at src/nfa.rs:29:1: 29:9>::step(_1: &Nfa, _2: &[usize], _3: char) -> Vec<usize> {",
  [(["_6 = &((*_1).0: std::vec::Vec<nfa::State>);"],
    "_5 = Vec::<State>::len(move _6) -> [return: bb1, unwind unreachable];"),
   ([],
    "_4 = std::vec::from_elem::<bool>(const false, move _5) -> [return: bb2, unwind unreachable];"),
   ([],
    "_7 = Vec::<usize>::new() -> [return: bb3, unwind unreachable];"),
   ([],
    "_8 = <&[usize] as IntoIterator>::into_iter(copy _2) -> [return: bb4, unwind unreachable];"),
   (["_9 = move _8;"],
    "goto -> bb5;"),
   (["_11 = &mut _9;"],
    "_10 = <std::slice::Iter<'_, usize> as Iterator>::next(copy _11) -> [return: bb6, unwind unreachable];"),
   (["_12 = discriminant(_10);"],
    "switchInt(move _12) -> [0: bb9, 1: bb8, otherwise: bb7];"),
   ([],
    "unreachable;"),
   (["_13 = copy ((_10 as Some).0: &usize);", "_17 = &((*_1).0: std::vec::Vec<nfa::State>);", "_18 = copy (*_13);"],
    "_16 = <Vec<State> as std::ops::Index<usize>>::index(move _17, move _18) -> [return: bb10, unwind unreachable];"),
   (["_36 = move _7;"],
    "_0 = Nfa::epsilon_closure::<Vec<usize>>(copy _1, move _36) -> [return: bb20, unwind unreachable];"),
   (["_15 = &((*_16).1: std::vec::Vec<nfa::Transition>);"],
    "_14 = <&Vec<Transition> as IntoIterator>::into_iter(move _15) -> [return: bb11, unwind unreachable];"),
   (["_19 = move _14;"],
    "goto -> bb12;"),
   (["_21 = &mut _19;"],
    "_20 = <std::slice::Iter<'_, Transition> as Iterator>::next(copy _21) -> [return: bb13, unwind unreachable];"),
   (["_22 = discriminant(_20);"],
    "switchInt(move _22) -> [0: bb5, 1: bb14, otherwise: bb7];"),
   (["_23 = copy ((_20 as Some).0: &nfa::Transition);", "_25 = &((*_23).0: charset::CharSet);"],
    "_24 = CharSet::contains(move _25, copy _3) -> [return: bb15, unwind unreachable];"),
   ([],
    "switchInt(move _24) -> [0: bb12, otherwise: bb16];"),
   (["_28 = &_4;", "_29 = copy ((*_23).1: usize);"],
    "_27 = <Vec<bool> as std::ops::Index<usize>>::index(move _28, move _29) -> [return: bb17, unwind unreachable];"),
   (["_26 = copy (*_27);"],
    "switchInt(move _26) -> [0: bb18, otherwise: bb12];"),
   (["_31 = &mut _4;", "_32 = copy ((*_23).1: usize);"],
    "_30 = <Vec<bool> as IndexMut<usize>>::index_mut(move _31, move _32) -> [return: bb19, unwind unreachable];"),
   (["(*_30) = const true;", "_34 = &mut _7;", "_35 = copy ((*_23).1: usize);"],
    "_33 = Vec::<usize>::push(move _34, move _35) -> [return: bb12, unwind unreachable];"),
   ([],
    "drop(_4) -> [return: bb21, unwind unreachable];"),
   ([],
    "return;")]⟩

private def arg (base : Nat) (path : List Step := []) : Arg := .at ⟨base, path⟩
private def set (dst : Nat) (rhs : Rhs) : Loc × Rhs := (⟨dst, []⟩, rhs)
private def copyFrom (dst src : Nat) (path : List Step := []) : Loc × Rhs := set dst (.use (arg src path))
private def borrow (dst src : Nat) (path : List Step := []) : Loc × Rhs := set dst (.ref ⟨src, path⟩)
private def disc (dst src : Nat) : Loc × Rhs := set dst (.disc ⟨src, []⟩)
private def call (dst : Nat) (callee : String) (args : List Arg) (next : Nat) : End :=
  .call ⟨dst, []⟩ callee args next

def code : List Code :=
  [⟨[borrow 6 1 [.deref, .field 0]], call 5 lenName [arg 6] 1⟩,
   ⟨[], call 4 marksName [.bool false, arg 5] 2⟩,
   ⟨[], call 7 targetsName [] 3⟩,
   ⟨[], call 8 iterIdsName [arg 2] 4⟩,
   ⟨[copyFrom 9 8], .goto 5⟩,
   ⟨[borrow 11 9], call 10 nextIdName [arg 11] 6⟩,
   ⟨[disc 12 10], .switch (arg 12) [(0, 9), (1, 8)] (some 7)⟩,
   ⟨[], .stop⟩,
   ⟨[copyFrom 13 10 [.variant "Some", .field 0], borrow 17 1 [.deref, .field 0], copyFrom 18 13 [.deref]],
    call 16 stateName [arg 17, arg 18] 10⟩,
   ⟨[copyFrom 36 7], call 0 closureName [arg 1, arg 36] 20⟩,
   ⟨[borrow 15 16 [.deref, .field 1]], call 14 iterEdgesName [arg 15] 11⟩,
   ⟨[copyFrom 19 14], .goto 12⟩,
   ⟨[borrow 21 19], call 20 nextEdgeName [arg 21] 13⟩,
   ⟨[disc 22 20], .switch (arg 22) [(0, 5), (1, 14)] (some 7)⟩,
   ⟨[copyFrom 23 20 [.variant "Some", .field 0], borrow 25 23 [.deref, .field 0]],
    call 24 containsName [arg 25, arg 3] 15⟩,
   ⟨[], .switch (arg 24) [(0, 12)] (some 16)⟩,
   ⟨[borrow 28 4, copyFrom 29 23 [.deref, .field 1]], call 27 markName [arg 28, arg 29] 17⟩,
   ⟨[copyFrom 26 27 [.deref]], .switch (arg 26) [(0, 18)] (some 12)⟩,
   ⟨[borrow 31 4, copyFrom 32 23 [.deref, .field 1]], call 30 markMutName [arg 31, arg 32] 19⟩,
   ⟨[(⟨30, [.deref]⟩, .use (.bool true)), borrow 34 7, copyFrom 35 23 [.deref, .field 1]],
    call 33 pushName [arg 34, arg 35] 12⟩,
   ⟨[], .drop ⟨4, []⟩ 21⟩,
   ⟨[], .ret⟩]

#guard decide (compile capture.text = some code)

def packedLabel (xs : List Interval) : Val :=
  .node "CharSet" [.node "slice" (xs.map fun i => .node "Interval" [.nat i.lo, .nat i.hi])]

private def packedEdge (e : Transition) : Val := .node "Transition" [packedLabel e.label.val, .nat e.target]
private def packedEdges (edges : List Transition) : Val := .node "slice" (edges.map packedEdge)
private def packedRow (row : State) : Val := .node "State" [encoded row.epsilon, packedEdges row.transitions]
private def packedRows (g : Nfa) : Val := .node "slice" (g.states.map packedRow)
private def packedGraph (g : Nfa) : Val := .node "Nfa" [packedRows g, .nat g.start, .nat g.accept]
def packedMarks (marks : List Bool) : Val := .node "slice" (marks.map .bool)
private def packedTargets (work : Worklist) : Val := encoded work.pending.reverse
private def iterator (r : Nat) (path : List Nat) (offset remain : Nat) : Val :=
  .node "Iter" [.ref r path, .nat offset, .nat remain]
private def someValue (v : Val) : Val := .node "Some" [v]
private def noneValue : Val := .node "None" []
private def graphRef : Val := .ref 37 []
private def subsetRef : Val := .ref 38 []

private def readRef (s : Store) : Val → Option Val
  | .ref r p => sub (s r) p
  | _ => none

private def slice (s : Store) (v : Val) : Option (Nat × List Nat × List Val) := do
  let .ref r p := v | none
  let .node "slice" fields ← sub (s r) p | none
  return (r, p, fields)

private def makeIter (s : Store) (v : Val) : Option (Val × Store) := do
  let (r, path, fields) ← slice s v
  return (iterator r path 0 fields.length, s)

private def nextRef (s : Store) (v : Val) : Option (Val × Store) := do
  let .ref slot [] := v | none
  let .node "Iter" [.ref r p, .nat atIndex, .nat remain] := s slot | none
  match remain with
  | 0 => some (noneValue, s)
  | n + 1 => some (someValue (.ref r (p ++ [atIndex])), s.set slot (iterator r p (atIndex + 1) n))

private def indexRef (s : Store) (v : Val) (i : Nat) : Option (Val × Store) := do
  let (r, path, fields) ← slice s v
  let _ ← fields[i]?
  return (.ref r (path ++ [i]), s)

def releases (s : Store) : List Val :=
  match s 39 with
  | .node "StepReleases" entries => entries
  | _ => []

private def release (s : Store) (v : Val) : Store :=
  s.set 39 (.node "StepReleases" (releases s ++ [v]))

abbrev Contains := Val → Char → Option Bool
abbrev Closure := List Nat → Option (List Nat)

/-- Each iterator retains a path into its immutable source. -/
def world (slots : Nat) (contains : Contains) (closure : Closure) : World where
  tagNumber t := if t = "Some" then 1 else 0
  const _ := none
  call name args s :=
    match name, args with
    | "Vec::<State>::len", [v] => (slice s v).map fun (_, _, fields) => (.nat fields.length, s)
    | "std::vec::from_elem::<bool>", [.bool b, .nat n] => some (packedMarks (List.replicate n b), s)
    | "Vec::<usize>::new", [] => some (encoded [], s)
    | "<&[usize] as IntoIterator>::into_iter", [v]
    | "<&Vec<Transition> as IntoIterator>::into_iter", [v] => makeIter s v
    | "<std::slice::Iter<'_, usize> as Iterator>::next", [v]
    | "<std::slice::Iter<'_, Transition> as Iterator>::next", [v] => nextRef s v
    | "<Vec<State> as std::ops::Index<usize>>::index", [v, .nat i]
    | "<Vec<bool> as std::ops::Index<usize>>::index", [v, .nat i]
    | "<Vec<bool> as IndexMut<usize>>::index_mut", [v, .nat i] => indexRef s v i
    | "CharSet::contains", [label, .char c] => do
      let v ← readRef s label
      let b ← contains v c
      return (.bool b, s)
    | "Nfa::epsilon_closure::<Vec<usize>>", [_, seeds] => do
      let ids ← decodeSubset seeds
      let closed ← closure ids
      return (encoded closed, s)
    | "Vec::<usize>::push", [.ref 7 [], .nat k] => do
      let ids ← decodeSubset (s 7)
      if ids.length < slots then some (.node "()" [], s.set 7 (encoded (ids ++ [k]))) else none
    | "@drop", [.ref 4 [], owner] => some (.node "()" [], release s owner)
    | _, _ => none

section ServiceEquations
variable (slots : Nat) (test : Contains) (closure : Closure) (s : Store) (v : Val)

private theorem noneTag : (world slots test closure).tagNumber "None" = 0 := rfl
private theorem someTag : (world slots test closure).tagNumber "Some" = 1 := rfl
private theorem callLength : (world slots test closure).call lenName [v] s =
    (slice s v).map (fun (_, _, fields) => (.nat fields.length, s)) := rfl
private theorem callMarks (b : Bool) (n : Nat) : (world slots test closure).call marksName [.bool b, .nat n] s =
    some (packedMarks (List.replicate n b), s) := rfl
private theorem callTargets : (world slots test closure).call targetsName [] s = some (encoded [], s) := rfl
private theorem callIterIds : (world slots test closure).call iterIdsName [v] s = makeIter s v := rfl
private theorem callIterEdges : (world slots test closure).call iterEdgesName [v] s = makeIter s v := rfl
private theorem callNextId : (world slots test closure).call nextIdName [v] s = nextRef s v := rfl
private theorem callNextEdge : (world slots test closure).call nextEdgeName [v] s = nextRef s v := rfl
private theorem callState (i : Nat) : (world slots test closure).call stateName [v, .nat i] s = indexRef s v i := rfl
private theorem callMark (i : Nat) : (world slots test closure).call markName [v, .nat i] s = indexRef s v i := rfl
private theorem callMarkMut (i : Nat) : (world slots test closure).call markMutName [v, .nat i] s = indexRef s v i := rfl
private theorem callContains (c : Char) : (world slots test closure).call containsName [v, .char c] s = (do
    let value ← readRef s v
    let b ← test value c
    return (.bool b, s)) := rfl
private theorem callClosure (receiver : Val) : (world slots test closure).call closureName [receiver, v] s = (do
    let ids ← decodeSubset v
    let closed ← closure ids
    return (encoded closed, s)) := rfl
private theorem callPush (id : Nat) : (world slots test closure).call pushName [.ref 7 [], .nat id] s = (do
    let ids ← decodeSubset (s 7)
    if ids.length < slots then some (.node "()" [], s.set 7 (encoded (ids ++ [id]))) else none) := rfl
private theorem callDrop : (world slots test closure).call "@drop" [.ref 4 [], v] s =
    some (.node "()" [], release s v) := rfl
end ServiceEquations

attribute [local simp] noneTag someTag callLength callMarks callTargets callIterIds callIterEdges
  callNextId callNextEdge callState callMark callMarkMut callContains callClosure callPush callDrop

private def enter (g : Nfa) (ids : List Nat) (c : Char) (s : Store) : Store :=
  ((((s.set 37 (packedGraph g)).set 38 (encoded ids)).set 1 graphRef).set 2 subsetRef).set 3 (.char c)

@[local simp] private theorem setSame (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
@[local simp] private theorem setOther (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) :
    s.set k v j = s j := by simp [Store.set, ne]
@[local simp] private theorem releasesOther (s : Store) {k : Nat} (v : Val) (ne : 39 ≠ k) :
    releases (s.set k v) = releases s := by simp [releases, ne]
@[local simp] private theorem releasesRecord (s : Store) (v : Val) :
    releases (release s v) = releases s ++ [v] := by simp [releases, release]
@[local simp] private theorem recordReads (s : Store) {k : Nat} (v : Val) (ne : k ≠ 39) :
    release s v k = s k := by simp [release, ne]

private theorem sub_append (v : Val) (first last : List Nat) :
    sub v (first ++ last) = (sub v first).bind (sub · last) := by
  induction first generalizing v with
  | nil => rfl
  | cons _ _ ih => cases v <;> simp [sub, ih, Option.bind_assoc]

private theorem head_after (pre : List α) (first : α) (tail : List α) :
    (pre ++ first :: tail)[pre.length]? = some first := by
  rw [List.getElem?_append_right (by rfl)]
  simp

private theorem read_row {g : Nfa} {origin : Nat} {row : State} (found : g.states[origin]? = some row) :
    sub (packedGraph g) [0, origin] = some (packedRow row) := by
  simp [packedGraph, packedRows, sub, found]

private theorem read_edge {g : Nfa} {origin : Nat} {row : State} (found : g.states[origin]? = some row)
    {pre tail : List Transition} {edge : Transition} (edges : row.transitions = pre ++ edge :: tail) :
    sub (packedGraph g) [0, origin, 1, pre.length] = some (packedEdge edge) := by
  change sub (packedGraph g) ([0, origin] ++ [1, pre.length]) = _
  rw [sub_append, read_row found]
  simp [packedRow, packedEdges, sub, edges]

private theorem set_mark {marks : List Bool} {id : Nat} {old : Bool} (found : marks[id]? = some old) :
    put (.bool true) (packedMarks marks) [id] = some (packedMarks (marks.set id true)) := by
  simp [packedMarks, put, found]

private structure Fixed (g : Nfa) (ids : List Nat) (c : Char) (history : List Val) (s : Store) : Prop where
  receiver : s 1 = graphRef
  graph : s 37 = packedGraph g
  subset : s 38 = encoded ids
  char : s 3 = .char c
  released : releases s = history

private def Within (w : World) (g : List Code) (fuel pc : Nat) (s : Store) (P : Store → Prop) : Prop :=
  ∃ t, P t ∧ run w g fuel pc s = some t

private theorem Within.back {w g pc s next t P fuel} {c : Code}
    (atPc : g[pc]? = some c) (live : c.last ≠ .ret)
    (moved : advance w c s = some (next, t)) (rest : Within w g fuel next t P) :
    Within w g (fuel + 1) pc s P := by
  obtain ⟨final, post, ran⟩ := rest
  simp only [advance, Option.bind_eq_some_iff] at moved
  obtain ⟨m, body, nextStep⟩ := moved
  exact ⟨final, post, by simp [run, atPc, live, body, nextStep, ran]⟩

private theorem Within.widen {w g fuel fuel' pc s P}
    (enough : fuel ≤ fuel') (proved : Within w g fuel pc s P) : Within w g fuel' pc s P := by
  obtain ⟨final, post, ran⟩ := proved
  obtain ⟨left, rfl⟩ := Nat.le.dest enough
  exact ⟨final, post, run_add_fuel ran left⟩

private def rowFuel : List Transition → Nat
  | [] => 2
  | _ :: tail => rowFuel tail + 8

private def scanFuel (g : Nfa) : List Nat → Nat
  | [] => 5
  | origin :: tail => scanFuel g tail + rowFuel ((g.states[origin]?).map State.transitions |>.getD []) + 5

/-- A block budget for the complete transition body on this input subset. -/
def fuel (g : Nfa) (ids : List Nat) : Nat := scanFuel g ids + 5

local macro "stepBlock" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Within.back rfl (by simp [call]) (by
     simp [advance, assignAll, Rhs.eval, Arg.eval, load, store, locate, walk, sub, put, End.next,
       dropArgs, finishDrop, truth, arg, set, borrow, copyFrom, disc, call,
       slice, makeIter, nextRef, indexRef, readRef, someValue, noneValue, graphRef, subsetRef, $h,*]
     <;> first | exact ⟨rfl, rfl⟩ | rfl) ?_))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4500000 in
set_option linter.unusedSimpArgs false in
private theorem row_returns (g : Nfa) (slots : Nat) (c : Char) (contains : Contains) (closure : Closure)
    (ids : List Nat) (history : List Val) (outerCursor : Val) (origin : Nat) (row : State)
    (located : g.states[origin]? = some row)
    (test : ∀ e ∈ row.transitions, contains (packedLabel e.label.val) c =
      some (RustNfaStep.labelMatches (RustDebugChar.ofChar c) e)) (P : Store → Prop) (continuationFuel : Nat)
    (edgePrefix edges : List Transition) (edgeView : row.transitions = edgePrefix ++ edges)
    (work final : Worklist) (computed : RustNfaStep.collectRow slots (RustDebugChar.ofChar c) edges work = some final)
    (s : Store) (fixed : Fixed g ids c history s)
    (outer : s 9 = outerCursor) (inner : s 19 = iterator 37 [0, origin, 1] edgePrefix.length edges.length)
    (marks : s 4 = packedMarks work.marks) (targets : s 7 = packedTargets work)
    (resume : ∀ t, Fixed g ids c history t → t 9 = outerCursor → t 4 = packedMarks final.marks →
      t 7 = packedTargets final → Within (world slots contains closure) code continuationFuel 5 t P) :
    Within (world slots contains closure) code (continuationFuel + rowFuel edges) 12 s P := by
  induction edges generalizing edgePrefix work s with
  | nil =>
    rw [rowFuel]
    have same : work = final := Option.some.inj computed
    subst final
    stepBlock [inner]
    stepBlock []
    apply resume
    · exact ⟨by simp [fixed.receiver], by simp [fixed.graph], by simp [fixed.subset],
        by simp [fixed.char], by simp [fixed.released]⟩
    · simp [outer]
    · simp [marks]
    · simp [targets]
  | cons edge tail ih =>
    rw [rowFuel, ← Nat.add_assoc]
    have edgeAt := read_edge located edgeView
    have labelAt : sub (s 37) [0, origin, 1, edgePrefix.length, 0] = some (packedLabel edge.label.val) := by
      rw [fixed.graph]
      change sub (packedGraph g) ([0, origin, 1, edgePrefix.length] ++ [0]) = _
      rw [sub_append, edgeAt]
      rfl
    have targetAt : sub (s 37) [0, origin, 1, edgePrefix.length, 1] = some (.nat edge.target) := by
      rw [fixed.graph]
      change sub (packedGraph g) ([0, origin, 1, edgePrefix.length] ++ [1]) = _
      rw [sub_append, edgeAt]
      rfl
    have nextView : row.transitions = (edgePrefix ++ [edge]) ++ tail := by simpa [List.append_assoc] using edgeView
    have membership := test edge (by simp [edgeView])
    stepBlock [inner]
    stepBlock []
    stepBlock [fixed.char, labelAt, membership]
    cases hit : RustNfaStep.labelMatches (RustDebugChar.ofChar c) edge with
    | false =>
      simp only [RustNfaStep.collectRow, hit, Bool.false_eq_true, ↓reduceIte] at computed
      stepBlock [hit]
      apply Within.widen (Nat.le_add_right (continuationFuel + rowFuel tail) 4)
      apply ih (edgePrefix ++ [edge]) nextView work computed
      · exact ⟨by simp [fixed.receiver], by simp [fixed.graph], by simp [fixed.subset],
          by simp [fixed.char], by simp [fixed.released]⟩
      · simp [outer]
      · simp
      · simp [marks]
      · simp [targets]
    | true =>
      simp only [RustNfaStep.collectRow, hit, ↓reduceIte] at computed
      stepBlock [hit]
      cases marked : work.marks[edge.target]? with
      | none => simp [RustNfaClosure.mark, marked] at computed
      | some b =>
        have indexed : ((work.marks.map Val.bool)[edge.target]?) = some (.bool b) := by simp [marked]
        have read : sub (packedMarks work.marks) [edge.target] = some (.bool b) := by simp [packedMarks, sub, indexed]
        stepBlock [targetAt, marks, packedMarks, indexed]
        cases b with
        | true =>
          stepBlock [marks, read]
          simp only [RustNfaClosure.mark, marked, Option.bind_some] at computed
          apply Within.widen (Nat.le_add_right (continuationFuel + rowFuel tail) 2)
          apply ih (edgePrefix ++ [edge]) nextView work computed
          · exact ⟨by simp [fixed.receiver], by simp [fixed.graph], by simp [fixed.subset],
              by simp [fixed.char], by simp [fixed.released]⟩
          · simp [outer]
          · simp
          · simp [marks]
          · simp [targets]
        | false =>
          stepBlock [marks, read]
          by_cases space : work.pending.length < slots
          · let updated : Worklist := ⟨work.marks.set edge.target true, edge.target :: work.pending⟩
            have pushed : RustNfaStep.collectRow slots (RustDebugChar.ofChar c) tail updated = some final := by
              simpa [RustNfaClosure.mark, marked, space, updated] using computed
            have changed := set_mark marked
            stepBlock [targetAt, marks, packedMarks, indexed]
            stepBlock [targetAt, marks, targets, packedTargets, space, changed]
            apply ih (edgePrefix ++ [edge]) nextView updated pushed
            · exact ⟨by simp [fixed.receiver], by simp [fixed.graph], by simp [fixed.subset],
                by simp [fixed.char], by simp [fixed.released]⟩
            · simp [outer]
            · simp
            · simp [updated]
            · simp [packedTargets, updated]
          · simp [RustNfaClosure.mark, marked, space] at computed

def outcome (history : List Val) (final : Worklist) (result : List Nat) (t : Store) : Prop :=
  t 0 = encoded result ∧ t 4 = .released ∧ releases t = history ++ [packedMarks final.marks]

private def outcomeKeeps (g : Nfa) (ids : List Nat) (history : List Val) (final : Worklist)
    (result : List Nat) (t : Store) : Prop :=
  outcome history final result t ∧ t 37 = packedGraph g ∧ t 38 = encoded ids ∧ t 1 = graphRef

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4500000 in
set_option linter.unusedSimpArgs false in
private theorem rows_returns (g : Nfa) (slots : Nat) (c : Char) (contains : Contains) (closure : Closure)
    (test : ∀ row ∈ g.states, ∀ e ∈ row.transitions, contains (packedLabel e.label.val) c =
      some (RustNfaStep.labelMatches (RustDebugChar.ofChar c) e))
    (ids : List Nat) (history : List Val) (passed suffix : List Nat) (view : ids = passed ++ suffix)
    (work final : Worklist) (result : List Nat)
    (computed : RustNfaStep.collectRows g slots (RustDebugChar.ofChar c) suffix work = some final)
    (closed : closure final.pending.reverse = some result) (s : Store) (fixed : Fixed g ids c history s)
    (cursor : s 9 = iterator 38 [] passed.length suffix.length)
    (marks : s 4 = packedMarks work.marks) (targets : s 7 = packedTargets work) :
    Within (world slots contains closure) code (scanFuel g suffix) 5 s (outcomeKeeps g ids history final result) := by
  induction suffix generalizing passed work s with
  | nil =>
    rw [scanFuel]
    have same : work = final := Option.some.inj computed
    subst final
    stepBlock [cursor]
    stepBlock []
    stepBlock [fixed.receiver, targets, packedTargets, closed]
    stepBlock [marks]
    refine ⟨_, ?_, rfl⟩
    simp [outcomeKeeps, outcome, fixed.released, fixed.graph, fixed.subset, fixed.receiver]
  | cons origin tail ih =>
    cases located : RustNfaArena.readState g.states origin with
    | none => simp [RustNfaStep.collectRows, located] at computed
    | some row =>
      cases seen : RustNfaStep.collectRow slots (RustDebugChar.ofChar c) row.transitions work with
      | none => simp [RustNfaStep.collectRows, located, seen] at computed
      | some middle =>
        have later : RustNfaStep.collectRows g slots (RustDebugChar.ofChar c) tail middle = some final := by
          simpa [RustNfaStep.collectRows, located, seen] using computed
        have atRow : g.states[origin]? = some row := located
        simp only [scanFuel, atRow, Option.map_some, Option.getD_some]
        have atId : sub (s 38) [passed.length] = some (.nat origin) := by
          simp [fixed.subset, encoded, sub, view, head_after]
        have nextView : ids = (passed ++ [origin]) ++ tail := by simpa [List.append_assoc] using view
        stepBlock [cursor]
        stepBlock []
        stepBlock [fixed.receiver, fixed.graph, atId, packedGraph, packedRows, atRow]
        stepBlock [fixed.graph, packedGraph, packedRows, packedRow, packedEdges, atRow]
        stepBlock []
        apply row_returns g slots c contains closure ids history
          (iterator 38 [] (passed ++ [origin]).length tail.length) origin row atRow
          (test row (List.mem_of_getElem? atRow)) (outcomeKeeps g ids history final result) (scanFuel g tail)
          [] row.transitions rfl work middle seen
        · exact ⟨by simp [fixed.receiver], by simp [fixed.graph], by simp [fixed.subset],
            by simp [fixed.char], by simp [fixed.released]⟩
        · simp
        · rfl
        · simp [marks]
        · simp [targets]
        · intro t fixedT cursorT markedT targetsT
          exact ih (passed ++ [origin]) nextView middle later t fixedT cursorT markedT targetsT

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4500000 in
set_option linter.unusedSimpArgs false in
private theorem returnsWithin (g : Nfa) (slots : Nat) (c : Char) (contains : Contains) (closure : Closure)
    (test : ∀ row ∈ g.states, ∀ e ∈ row.transitions, contains (packedLabel e.label.val) c =
      some (RustNfaStep.labelMatches (RustDebugChar.ofChar c) e))
    (ids : List Nat) (final : Worklist) (result : List Nat)
    (computed : RustNfaStep.collectRows g slots (RustDebugChar.ofChar c) ids
      (RustNfaClosure.initial g.states.length) = some final)
    (closed : closure final.pending.reverse = some result) (s : Store) :
    Within (world slots contains closure) code (fuel g ids) 0 (enter g ids c s)
      (outcomeKeeps g ids (releases s) final result) := by
  rw [fuel]
  stepBlock [enter, packedGraph, packedRows]
  stepBlock []
  stepBlock []
  stepBlock [enter, encoded]
  stepBlock []
  apply rows_returns g slots c contains closure test ids (releases s) [] ids rfl
    (RustNfaClosure.initial g.states.length) final result computed closed
  · exact ⟨by simp [enter, graphRef], by simp [enter, packedGraph, packedRows], by simp [enter, encoded],
      by simp [enter], by simp [enter]⟩
  · rfl
  · rfl
  · rfl

theorem returns (g : Nfa) (slots : Nat) (c : Char) (contains : Contains) (closure : Closure)
    (test : ∀ row ∈ g.states, ∀ e ∈ row.transitions, contains (packedLabel e.label.val) c =
      some (RustNfaStep.labelMatches (RustDebugChar.ofChar c) e))
    (ids : List Nat) (final : Worklist) (result : List Nat)
    (computed : RustNfaStep.collectRows g slots (RustDebugChar.ofChar c) ids
      (RustNfaClosure.initial g.states.length) = some final)
    (closed : closure final.pending.reverse = some result) (s : Store) :
    Returns (world slots contains closure) code 0 (enter g ids c s) (outcome (releases s) final result) := by
  obtain ⟨t, post, ran⟩ := returnsWithin g slots c contains closure test ids final result computed closed s
  exact ⟨fuel g ids, t, post.1, run_add_fuel ran⟩

/-- A successful archived subset step returns its result and keeps both
read-only inputs intact. -/
theorem step_run_keeps (g : Nfa) (slots : Nat) (c : Char) (contains : Contains) (closure : Closure)
    (test : ∀ row ∈ g.states, ∀ e ∈ row.transitions, contains (packedLabel e.label.val) c =
      some (RustNfaStep.labelMatches (RustDebugChar.ofChar c) e))
    (ids : List Nat) (final : Worklist) (result : List Nat)
    (computed : RustNfaStep.collectRows g slots (RustDebugChar.ofChar c) ids
      (RustNfaClosure.initial g.states.length) = some final)
    (closed : closure final.pending.reverse = some result) (s : Store) :
    ∃ t, outcome (releases s) final result t ∧ t 37 = packedGraph g ∧ t 38 = encoded ids ∧ t 1 = graphRef ∧
      run (world slots contains closure) code (fuel g ids) 0 (enter g ids c s) = some t := by
  obtain ⟨t,⟨ret,graph,subset,receiver⟩,ran⟩ := returnsWithin g slots c contains closure test ids final result computed closed s
  exact ⟨t,ret,graph,subset,receiver,ran⟩

def check (image : Array String) : Bool :=
  capture.check image && decide (compile capture.text = some code)

def runChecked (image : Array String) (g : Nfa) (slots : Nat) (c : Char) (ids : List Nat)
    (contains : Contains) (closure : Closure) (s : Store) (fuel : Nat) : Option (Val × Val × List Val) := do
  if check image then
    let decoded ← compile capture.text
    let final ← run (world slots contains closure) decoded fuel 0 (enter g ids c s)
    return (final 0, final 4, releases final)
  else none

/-- Link a closure service at the exact deduplicated seed list computed by the
captured transition scan, preserving the block budget and release observation. -/
theorem checked_with_closure_at_budget {image : Array String} (ok : check image = true)
    (g : Nfa) (slots : Nat) (c : Char) (contains : Contains) (closure : Closure)
    (test : ∀ row ∈ g.states, ∀ e ∈ row.transitions, contains (packedLabel e.label.val) c =
      some (RustNfaStep.labelMatches (RustDebugChar.ofChar c) e))
    (ids : List Nat) (final : Worklist) (result : List Nat)
    (computed : RustNfaStep.collectRows g slots (RustDebugChar.ofChar c) ids
      (RustNfaClosure.initial g.states.length) = some final)
    (closed : closure final.pending.reverse = some result) (s : Store) (more : Nat) :
    runChecked image g slots c ids contains closure s (fuel g ids + more) =
      some (encoded result, .released, releases s ++ [packedMarks final.marks]) := by
  have lowering := ok
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at lowering
  obtain ⟨t, ⟨⟨output, dropped, log⟩, _⟩, ran⟩ :=
    returnsWithin g slots c contains closure test ids final result computed closed s
  simp [runChecked, ok, lowering.2, run_add_fuel ran more, output, dropped, log]

theorem checked_at_budget {image : Array String} (ok : check image = true) (g : Nfa) (slots : Nat) (c : Char)
    (contains : Contains) (test : ∀ row ∈ g.states, ∀ e ∈ row.transitions, contains (packedLabel e.label.val) c =
      some (RustNfaStep.labelMatches (RustDebugChar.ofChar c) e))
    (ids result : List Nat) (modelStep : RustNfaStep.step g slots ids (RustDebugChar.ofChar c) = some result)
    (s : Store) :
    ∃ work, RustNfaStep.collectRows g slots (RustDebugChar.ofChar c) ids
        (RustNfaClosure.initial g.states.length) = some work ∧
      ∀ more, runChecked image g slots c ids contains (RustNfaSubset.closureSubset g slots) s (fuel g ids + more) =
        some (encoded result, .released, releases s ++ [packedMarks work.marks]) := by
  have lowering := ok
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at lowering
  cases computed : RustNfaStep.collectRows g slots (RustDebugChar.ofChar c) ids
      (RustNfaClosure.initial g.states.length) with
  | none => simp [RustNfaStep.step, RustNfaStep.targets, computed] at modelStep
  | some final =>
    have closed : RustNfaSubset.closureSubset g slots final.pending.reverse = some result := by
      simpa [RustNfaStep.step, RustNfaStep.targets, computed] using modelStep
    obtain ⟨t, ⟨⟨output, dropped, log⟩, _⟩, ran⟩ :=
      returnsWithin g slots c contains (RustNfaSubset.closureSubset g slots) test ids final result computed closed s
    exact ⟨final, rfl, fun more => by
      simp [runChecked, ok, lowering.2, run_add_fuel ran more, output, dropped, log]⟩

theorem checked_returns {image : Array String} (ok : check image = true) (g : Nfa) (slots : Nat) (c : Char)
    (contains : Contains) (test : ∀ row ∈ g.states, ∀ e ∈ row.transitions, contains (packedLabel e.label.val) c =
      some (RustNfaStep.labelMatches (RustDebugChar.ofChar c) e))
    (ids result : List Nat) (modelStep : RustNfaStep.step g slots ids (RustDebugChar.ofChar c) = some result)
    (s : Store) :
    ∃ n work, RustNfaStep.collectRows g slots (RustDebugChar.ofChar c) ids
        (RustNfaClosure.initial g.states.length) = some work ∧
      ∀ more, runChecked image g slots c ids contains (RustNfaSubset.closureSubset g slots) s (n + more) =
        some (encoded result, .released, releases s ++ [packedMarks work.marks]) := by
  obtain ⟨final, collected, ran⟩ := checked_at_budget ok g slots c contains test ids result modelStep s
  exact ⟨fuel g ids, final, collected, ran⟩

end RegexRel.OneReader.NfaStep
