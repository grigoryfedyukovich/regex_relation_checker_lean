module

public import RegexRel.SourceMatch.Trust.NestedFrames

/-! Concatenation with an initialized prefix and arbitrary smaller
repeat calls. The prefix is passed forward by the executable. The
specification puts it back into the resulting sequence after erasure. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NestedFrames

open RustParserRecursive (Parsed Sequence concatNode)
open RustAstAdapter (Expr)
open ParserReleases (Program Value identityResidual close canonical)
open RecursiveCleanup (Run Owner Event)
open ParserFrames (raw)
open RegexSourceLanguage (Policy)

variable {mir : String}

/-- A failed slot or stale flag is rejected by the decoded exit. The
event contains the drop PCs actually returned by that execution. -/
def leave (p : Program) (kind : ParserReleases.Routine) (call pc : Nat)
    (locals : List (Nat × Value)) (flags : List (Nat × Bool))
    (moves : List RecursiveCleanup.Event) (held : Owner) : Attempt := do
  let result ← close p identityResidual kind pc locals flags
  return (result.output, ⟨[⟨kind,call,pc,result.drops⟩],
    moves ++ result.drops.map (fun d => (⟨.drop,d.1,held⟩ : RecursiveCleanup.Event))⟩)

/-- The effective start and stop offsets are read from the checked cursor.
The endpoint is the grammar's current position. -/
def assemble (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (call i : Nat) (parts : List Expr) : Option Parsed := do
  let start ← CursorRoute.offset cur.program {s.state with pos := call}
  match parts with
  | [] => return ⟨.empty ⟨start,start⟩,i⟩
  | [x] => return ⟨x,i⟩
  | x :: y :: xs =>
    let stop ← CursorRoute.offset cur.program {s.state with pos := i}
    return ⟨.concat (x :: y :: xs) ⟨start,stop⟩,i⟩

theorem assemble_exact (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (call i : Nat) (parts : List Expr) :
    assemble cur s call i parts = some ⟨concatNode s.state.input call i parts,i⟩ := by
  simp only [assemble, CursorRoute.offset_exact cur s.state s.entries, Bind.bind, Option.bind_some]
  cases parts with
  | nil => rfl
  | cons e es =>
    cases es with
    | nil => rfl
    | cons f fs =>
      rfl

def catFinish (p : Program) (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (call i : Nat) (parts : List Expr) : Attempt := do
  let tree ← assemble cur s call i parts
  match parts with
  | [] => leave p .concat call 26 [(4,.vector []),(24,.tree tree)] [(35,true)] [] ⟨.catItems,0⟩
  | [_] => leave p .concat call 28 [(4,.vector []),(27,.tree tree)] [(35,true)] [⟨.pop,23,⟨.catItems,1⟩⟩] ⟨.catItems,0⟩
  | _ :: _ :: _ => leave p .concat call 30 [(31,.tree tree)] [(35,false)] [⟨.transfer,22,⟨.catItems,parts.length⟩⟩] ⟨.catItems,0⟩

def catView (text : String) (call : Nat) (parts : List Expr) (t : Run Sequence) :=
  (raw (t.output.map fun tail =>
    ⟨concatNode text call tail.next (parts ++ tail.expressions),tail.next⟩),t.events)

theorem cat_finish_exact (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (call i : Nat) (parts : List Expr) :
    erase (catFinish canonical cur s call i parts) =
      some (catView s.state.input call parts
        (RecursiveCleanup.catFinish RecursiveCleanup.canonical s.state.input i parts.length)) := by
  rw [catFinish,assemble_exact]
  cases parts with
  | nil => rfl
  | cons x xs =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [Bind.bind,catView,RecursiveCleanup.catFinish,List.length_cons,
        RecursiveCleanup.Run.prepend,RecursiveCleanup.returning,RecursiveCleanup.leave,
        RecursiveCleanup.canonical,guard,beq_self_eq_true,ite_true,Option.bind, pure,Except.map,
        List.append_nil]
      rfl

abbrev Cat := Nat → Nat → List Expr → Attempt
def cat (p : Program) (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (rep : Nat → Attempt) (rest : Cat) (call i : Nat) (parts : List Expr) : Attempt :=
  let q := cur.lexical.parser.base.concat
  match Concatenation.decision q (CursorRoute.nextChar cur.program s.state i) with
  | some 16 => catFinish p cur s call i parts
  | some 9 =>
    match rep i with
    | none => none
    | some (.error e,trace) =>
      if Parser.branchTarget q.result "1" = some 14 then
        before trace (leave p .concat call 14 [(4,.vector parts),(12,.broken e)] [(35,true)]
          [] ⟨.catItems,parts.length⟩)
      else none
    | some (.ok a,trace) =>
      if Parser.branchTarget q.result "0" = some 13 then
        before trace (rest call a.next (parts ++ [a.expr]))
      else none
  | _ => none

def CatProjects (text : String) (cat : Cat) (prior : Nat → Nat → Run Sequence) : Prop :=
  ∀ call i parts, erase (cat call i parts) = some (catView text call parts (prior i parts.length))

theorem concat_decision (cur : CursorRoute.Image mir) (s : ClassRoute.Ready) (i : Nat) :
    let target := Concatenation.decision cur.lexical.parser.base.concat
      (CursorRoute.nextChar cur.program s.state i)
    target = some 16 ∨ target = some 9 := by
  dsimp only
  rw [CursorRoute.character_exact cur s.state s.entries,
    Concatenation.admitted cur.lexical.parser.base.concatenated,Concatenation.decision_exact]
  split <;> simp

theorem cat_exact (cur : CursorRoute.Image mir) (p : Policy) (s : ClassRoute.Ready)
    (rep : Nat → Attempt) (leaf : Nat → Run Parsed)
    (repeated : ∀ j, erase (rep j) = some (project
      (RecursiveCleanup.repeatValue RecursiveCleanup.canonical cur.lexical.parser.base.quant
        p s.state.input j (leaf j))))
    (rest : Cat) (prior : Nat → Nat → Run Sequence)
    (tail : CatProjects s.state.input rest prior) :
    CatProjects s.state.input (cat canonical cur s rep rest)
      (RecursiveCleanup.sequence RecursiveCleanup.canonical cur p s.state leaf prior) := by
  intro call i parts
  unfold cat RecursiveCleanup.sequence
  dsimp only
  rcases concat_decision cur s i with stop|proceed
  · rw [stop]
    exact cat_finish_exact cur s call i parts
  · rw [proceed]
    obtain ⟨log, ran⟩ := obtain_run (rep i) _ (repeated i)
    rw [ran]
    have cfg := Concatenation.admitted cur.lexical.parser.base.concatenated
    rw [cfg]
    cases answer : (RecursiveCleanup.repeatValue RecursiveCleanup.canonical
      cur.lexical.parser.base.quant p s.state.input i (leaf i)).output with
    | error e =>
      simp only [raw]
      rfl
    | ok tree =>
      simp only [raw]
      change erase (before _ (rest call tree.next (parts ++ [tree.expr]))) = _
      rw [erase_before, tail, List.length_append]
      simp only [List.length_singleton]
      have edge : Parser.branchTarget Concatenation.canonical.result "0" = some 13 := rfl
      cases last : (prior tree.next (parts.length + 1)).output <;>
        simp [catView, RecursiveCleanup.Run.map, RecursiveCleanup.Run.prepend, edge,last,List.append_assoc,Except.map]

end RegexRel.SourceMatch.Trust.NestedFrames
