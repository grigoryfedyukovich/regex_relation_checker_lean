module

public import RegexRel.SourceMatch.Trust.Decode
public import RegexRel.SourceMatch.EdgesAccept

/-!
The direct acceptance call from the Match validator has an eight-block body
and a three-block width-two window callback. The checker binds both bodies,
including their parameter types and local declarations. The model gives the
slice borrow an immutable list view. It uses the separately modeled binary
search primitive, which receives that same slice and the projected NFA field.
Ordinary reference lifetime and the 64-bit representation remain premises of
the Rust interpretation.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.Accepting

open RustNfaArena (Nfa)
open RegexRel.SourceMatch.Trust (between natural decodeTerminator)

structure Callback where
  left : Nat
  right : Nat
  deriving DecidableEq, Repr

structure Plan where
  windowWidth : Nat
  needleField : Nat
  whenFalse : Nat
  whenTrue : Nat
  message : String
  deriving DecidableEq, Repr

def callbackName : String := "{closure@src/nfa.rs:92:35: 92:43}"
def panicMessage : String := "NFA subsets must be sorted and duplicate-free"

def decodeCallback (blocks : List PublicPin.Block) : Option Callback := do
  let [left, right, compare] := blocks | none
  let [leftIndex, leftLength, leftTest] := left.statements | none
  let [leftRead, rightIndex, rightLength, rightTest] := right.statements | none
  let i ← natural (← between "_4 = const " "_usize;" leftIndex)
  let j ← natural (← between "_8 = const " "_usize;" rightIndex)
  guard (leftLength == "_5 = PtrMetadata(copy _2);" && leftTest == "_6 = Lt(copy _4, copy _5);" &&
    left.terminator ==
      "assert(move _6, \"index out of bounds: the length is {} but the index is {}\", move _5, copy _4) -> [success: bb1, unwind unreachable];")
  guard (leftRead == "_3 = copy (*_2)[_4];" && rightLength == "_9 = PtrMetadata(copy _2);" &&
    rightTest == "_10 = Lt(copy _8, copy _9);" && right.terminator ==
      "assert(move _10, \"index out of bounds: the length is {} but the index is {}\", move _9, copy _8) -> [success: bb2, unwind unreachable];")
  guard (compare.statements == ["_7 = copy (*_2)[_8];", "_0 = Lt(move _3, move _7);"] &&
    compare.terminator == "return;")
  return ⟨i, j⟩

def decodePlan (blocks : List PublicPin.Block) : Option Plan := do
  let [make, each, branch, format, panic, search, tag, finish] := blocks | none
  guard (make.statements.isEmpty)
  let width ← natural (← between "_5 = core::slice::<impl [usize]>::windows(copy _2, const "
    "_usize) -> [return: bb1, unwind unreachable];" make.terminator)
  guard (each.statements == ["_4 = &mut _5;"] && each.terminator ==
    "_3 = <Windows<'_, usize> as Iterator>::all::<" ++ callbackName ++
    ">(move _4, const ZeroSized: " ++ callbackName ++ ") -> [return: bb2, unwind unreachable];")
  guard branch.statements.isEmpty
  let .branch (.move 3) [(0, onFalse)] onTrue ← decodeTerminator branch.terminator | none
  guard (format.statements.isEmpty && panic.statements.isEmpty)
  let message ← between "_7 = Arguments::<'_>::from_str(const \""
    "\") -> [return: bb4, unwind unreachable];" format.terminator
  guard (panic.terminator == "_6 = panic_fmt(move _7) -> unwind unreachable;")
  let [projected] := search.statements | none
  let field ← natural (← between "_10 = &((*_1)." ": usize);" projected)
  guard (search.terminator ==
    "_9 = core::slice::<impl [usize]>::binary_search(copy _2, copy _10) -> [return: bb6, unwind unreachable];")
  guard (tag.statements == ["_8 = &_9;"] &&
    tag.terminator == "_0 = Result::<usize, usize>::is_ok(move _8) -> [return: bb7, unwind unreachable];")
  guard (finish.statements.isEmpty && finish.terminator == "return;")
  return ⟨width, field, onFalse, onTrue, message⟩

def pinnedCallback : Callback := ⟨0, 1⟩
def pinnedPlan : Plan := ⟨2, 2, 3, 5, panicMessage⟩

theorem decoded_callback : decodeCallback PublicPin.pin51730.blocks = some pinnedCallback := by
  decide +kernel

theorem decoded_plan : decodePlan PublicPin.pin51675.blocks = some pinnedPlan := by
  decide +kernel

def acceptingPreamble : List String :=
  ["    debug self => _1;", "    debug subset => _2;", "    let mut _0: bool;",
   "    let mut _3: bool;", "    let mut _4: &mut std::slice::Windows<'_, usize>;",
   "    let mut _5: std::slice::Windows<'_, usize>;", "    let _6: !;",
   "    let mut _7: std::fmt::Arguments<'_>;",
   "    let mut _8: &std::result::Result<usize, usize>;",
   "    let _9: std::result::Result<usize, usize>;", "    let _10: &usize;", ""]

def callbackPreamble : List String :=
  ["    debug window => _2;", "    let mut _0: bool;", "    let mut _3: usize;",
   "    let _4: usize;", "    let mut _5: usize;", "    let mut _6: bool;",
   "    let mut _7: usize;", "    let _8: usize;", "    let mut _9: usize;",
   "    let mut _10: bool;", ""]

structure Certificate (rows : List String) where
  caller : PublicPin.Bound PublicPin.pin51675 rows
  callee : PublicPin.Bound PublicPin.pin51730 rows
  callerTypes : PublicPin.pin51675.localDecls rows = acceptingPreamble
  calleeTypes : PublicPin.pin51730.localDecls rows = callbackPreamble
  callback : Callback
  plan : Plan
  callbackDecoded : decodeCallback PublicPin.pin51730.blocks = some callback
  planDecoded : decodePlan PublicPin.pin51675.blocks = some plan

def certify (rows : List String) : Option (Certificate rows) :=
  if caller : PublicPin.pin51675.check rows = true then
    if callee : PublicPin.pin51730.check rows = true then
      if ct : PublicPin.pin51675.localDecls rows = acceptingPreamble then
        if dt : PublicPin.pin51730.localDecls rows = callbackPreamble then
          some ⟨PublicPin.Body.check_iff.mp caller, PublicPin.Body.check_iff.mp callee,
            ct, dt, pinnedCallback, pinnedPlan, decoded_callback, decoded_plan⟩
        else none
      else none
    else none
  else none

theorem Certificate.callback_eq {rows} (cert : Certificate rows) : cert.callback = pinnedCallback :=
  Option.some.inj (cert.callbackDecoded.symm.trans decoded_callback)

theorem Certificate.plan_eq {rows} (cert : Certificate rows) : cert.plan = pinnedPlan :=
  Option.some.inj (cert.planDecoded.symm.trans decoded_plan)

/-- These are the two bounds assertions, in emitted operation order. The
second load is performed only after both index checks. -/
def Callback.run (cb : Callback) (slice : List Nat) : Except Edges.AcceptFault Bool := do
  let some a := slice[cb.left]? | .error .firstIndex
  let some b := slice[cb.right]? | .error .secondIndex
  return decide (a < b)

theorem callback_pair {rows} (cert : Certificate rows) (a b : Nat) :
    cert.callback.run [a, b] = .ok (decide (a < b)) := by
  rw [cert.callback_eq]
  rfl

/-- Exact two-element windows of one immutable slice, tested in order.
An error or a false comparison stops before the next callback. -/
def scan (cb : Callback) : List Nat → Except Edges.AcceptFault (Nat × Bool)
  | a :: b :: rest => do
    let pass ← cb.run [a, b]
    if pass then
      let (count, ok) ← scan cb (b :: rest)
      return (count + 1, ok)
    else return (1, false)
  | _ => .ok (0, true)

theorem scan_eq {rows} (cert : Certificate rows) (ids : List Nat) :
    scan cert.callback ids = Edges.windows ids := by
  induction ids with
  | nil => rfl
  | cons a tail ih =>
    cases tail with
    | nil => rfl
    | cons b rest =>
      rw [scan, Edges.windows, callback_pair cert, (Edges.window_two a b).1, ← ih]

/-- The slice binary-search call supplies a position with either the Ok
or Err tag. A failed read is distinguished from an Err insertion point. -/
abbrev Search := List Nat → Nat → Option (Except Nat Nat)

def arraySearch : Search := fun ids needle => MatchRelA4AcceptArrays.search ids.toArray needle

inductive Outcome where
  | returned (checks : Nat) (answer : Bool)
  | panic (checks : Nat) (message : String)
  | failure (reason : Edges.AcceptFault)
  deriving DecidableEq, Repr

def run (plan : Plan) (cb : Callback) (lookup : Search) (g : Nfa) (ids : List Nat) : Outcome :=
  if plan.windowWidth = 2 then
    match scan cb ids with
    | .error reason => .failure reason
    | .ok (n, ordered) =>
      let pc := if ordered then plan.whenTrue else plan.whenFalse
      if pc = 3 then .panic n plan.message
      else if pc = 5 ∧ plan.needleField = 2 then
        match lookup ids g.accept with
        | none => .failure .searchRead
        | some (.ok _) => .returned n true
        | some (.error _) => .returned n false
      else .failure .searchRead
  else .failure .firstIndex

def Outcome.bit : Outcome → Option Bool
  | .returned _ b => some b
  | _ => none

/-- Substitution depends only on the primitive result at the reached
operand pair. In particular it does not assume agreement with acceptance. -/
theorem search_substitution {rows} (cert : Certificate rows) (lookup replacement : Search)
    (g : Nfa) (ids : List Nat) (atCall : lookup ids g.accept = replacement ids g.accept) :
    run cert.plan cert.callback lookup g ids = run cert.plan cert.callback replacement g ids := by
  simp only [run, atCall]

theorem checked_sorted_guard {rows} (cert : Certificate rows) (lookup : Search)
    (g : Nfa) (ids : List Nat) {n : Nat} (guardFailed : Edges.windows ids = .ok (n, false)) :
    run cert.plan cert.callback lookup g ids = .panic n panicMessage := by
  rw [cert.plan_eq]
  simp [run, pinnedPlan, scan_eq cert, guardFailed]

theorem checked_unsorted_panics {rows} (cert : Certificate rows) (lookup : Search)
    (g : Nfa) (ids : List Nat) (unsorted : ¬ ids.Pairwise (· < ·)) :
    ∃ n, run cert.plan cert.callback lookup g ids = .panic n panicMessage := by
  obtain ⟨n, passed, observed, _, _, adjacent⟩ := Edges.windows_exact ids
  cases passed with
  | false => exact ⟨n, checked_sorted_guard cert lookup g ids observed⟩
  | true => exact (unsorted ((MatchRelA4AcceptArrays.adjacent_true_iff ids).mp adjacent)).elim

theorem checked_search_return {rows} (cert : Certificate rows) (lookup : Search)
    (g : Nfa) (ids : List Nat) {n : Nat} {result : Except Nat Nat}
    (ordered : Edges.windows ids = .ok (n, true))
    (searched : lookup ids g.accept = some result) :
    run cert.plan cert.callback lookup g ids = .returned n result.isOk := by
  rw [cert.plan_eq]
  cases result <;> simp [run, pinnedPlan, scan_eq cert, ordered, searched, Except.isOk, Except.toBool]

/-- Link to the earlier validator method on every input, including panic
and failed library reads. Only the successful result bit is exported by
that method. -/
theorem checked_accept_method {rows} (cert : Certificate rows) (g : Nfa) (ids : List Nat) :
    (run cert.plan cert.callback arraySearch g ids).bit = Edges.accept g ids := by
  rw [cert.plan_eq]
  unfold Edges.accept Edges.acceptCall
  cases observed : Edges.windows ids with
  | error reason =>
    simp [run, pinnedPlan, scan_eq cert, observed, Outcome.bit, bind, Except.bind, Except.toOption]
  | ok pair =>
    rcases pair with ⟨n, ordered⟩
    cases ordered with
    | false =>
      simp [run, pinnedPlan, scan_eq cert, observed, Outcome.bit, bind, Except.bind, Except.toOption]
    | true =>
      cases searched : MatchRelA4AcceptArrays.search ids.toArray g.accept with
      | none =>
        simp [run, pinnedPlan, scan_eq cert, observed, Outcome.bit, arraySearch, searched,
          bind, Except.bind, Except.toOption]
      | some result =>
        cases result <;> simp [run, pinnedPlan, scan_eq cert, observed, Outcome.bit, arraySearch,
          searched, bind, Except.bind, Except.toOption]

theorem checked_canonical_accepting {rows} (cert : Certificate rows) (g : Nfa) (ids : List Nat)
    (canonical : RustNfaSubset.Canonical g.states.length ids) :
    (run cert.plan cert.callback arraySearch g ids).bit = some (decide (g.accept ∈ ids)) :=
  (checked_accept_method cert g ids).trans
    ((Edges.accept_eq g ids canonical).trans (RustNfaSubset.isAccepting_correct g ids canonical))

def method {rows} (cert : Certificate rows) (g : Nfa) (ids : List Nat) : Option Bool :=
  (run cert.plan cert.callback arraySearch g ids).bit

/-- The agreement interface for the accept field of CallsAgree. -/
theorem method_agrees {rows} (cert : Certificate rows) (g : Nfa) (ids : List Nat)
    (canonical : RustNfaSubset.Canonical g.states.length ids) :
    method cert g ids = RustNfaSubset.accepting g ids :=
  (checked_accept_method cert g ids).trans (Edges.accept_eq g ids canonical)

end RegexRel.SourceMatch.Trust.Accepting
