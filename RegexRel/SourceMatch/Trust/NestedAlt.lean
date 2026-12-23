module

public import RegexRel.SourceMatch.Trust.NestedConcat

/-! Reconstructed alternation boundaries. The seed is moved only after the
first concatenation returns. The second and later arms start after bump. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NestedFrames

open ParserReleases (Program)
open RustAstAdapter (Expr)
open RustParserRecursive (Parsed)
variable {mir : String}

abbrev Branches := Nat → Nat → Expr → List Expr → Attempt

def seedTransfer : Trace := ⟨[],[⟨.transfer,41,⟨.altSeed,1⟩⟩]⟩

def finishAlt (program : Program) (call : Nat) (parts : List Expr) (tree : Parsed) : Attempt :=
  match parts with
  | [] => leave program .alternate call 31 [(4,.vector []),(32,.tree tree)] [(40,true)]
      [⟨.pop,29,⟨.altItems,1⟩⟩] ⟨.altItems,0⟩
  | _ :: _ => leave program .alternate call 34 [(36,.tree tree)] [(40,false)]
      [⟨.transfer,32,⟨.altItems,parts.length + 1⟩⟩] ⟨.altItems,0⟩

def altFinish (program : Program) (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (call i : Nat) (x : Expr) (parts : List Expr) : Attempt := do
  let _ ← CursorRoute.offset cur.program {s.state with pos := call}
  finishAlt program call parts ⟨RustParserRecursive.altNode s.state.input call i x parts,i⟩

def branches (program : Program) (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (front : Cat) (rest : Branches) (call i : Nat) (x : Expr) (parts : List Expr) : Attempt :=
  let q := cur.lexical.parser.base.parser.alternation
  match Parser.Alternation.repeatDecision q (CursorRoute.nextChar cur.program s.state i) with
  | some 23 => altFinish program cur s call i x parts
  | some 16 =>
    match CursorRoute.bump cur.program {s.state with pos := i} with
    | some ⟨some _,start,_⟩ =>
      match front start start [] with
      | none => none
      | some (.error e,log) =>
        if Parser.branchTarget q.later "1" = some 21 then
          before log (leave program .alternate call 21 [(4,.vector (x::parts)),(19,.broken e)]
            [(40,true)] [] ⟨.altItems,parts.length+1⟩)
        else none
      | some (.ok tree,log) =>
        if Parser.branchTarget q.later "0" = some 20 then
          before log (rest call tree.next x (parts ++ [tree.expr]))
        else none
    | _ => none
  | _ => none

def alternate (program : Program) (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (front : Cat) (rest : Branches) (i : Nat) : Attempt := do
  let _ ← CursorRoute.offset cur.program {s.state with pos := i}
  let (result,log) ← front i i []
  let q := cur.lexical.parser.base.parser.alternation
  match result with
  | .error e =>
    if Parser.branchTarget q.first "1" = some 7 then
      before log (leave program .alternate i 7 [(6,.allocation),(7,.broken e)] [(40,false)]
        [] ⟨.altSeed,0⟩)
    else none
  | .ok tree =>
    if Parser.branchTarget q.first "0" = some 6 then
      before log (before seedTransfer (rest i tree.next tree.expr []))
    else none

def branchView (text : String) (call : Nat) (x : Expr) (parts : List Expr)
    (r : RecursiveCleanup.Run RustParserRecursive.Sequence) :=
  (ParserFrames.raw (r.output.map fun tail =>
    (⟨RustParserRecursive.altNode text call tail.next x (parts ++ tail.expressions),tail.next⟩ : Parsed)),r.events)

def MoreProjects (text : String) (actual : Branches)
    (prior : Nat → Nat → RecursiveCleanup.Run RustParserRecursive.Sequence) : Prop :=
  ∀ call i x parts, erase (actual call i x parts) =
    some (branchView text call x parts (prior i (parts.length + 1)))

private theorem finish_alt_exact (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (call i : Nat) (x : Expr) (parts : List Expr) :
    erase (altFinish ParserReleases.canonical cur s call i x parts) =
      some (branchView s.state.input call x parts
        (RecursiveCleanup.altFinish RecursiveCleanup.canonical s.state.input i (parts.length + 1))) := by
  rw [altFinish, CursorRoute.offset_exact cur s.state s.entries]
  cases parts with
  | nil => rfl
  | cons y ys =>
    have hc : ¬ (y :: ys).length + 1 = 1 := by simp
    have hp : 1 < (y :: ys).length + 1 := by simp
    simp only [RecursiveCleanup.altFinish, hc, hp, ite_false, ite_true]
    simp only [branchView,RecursiveCleanup.Run.prepend,RecursiveCleanup.returning,
      RecursiveCleanup.leave,RecursiveCleanup.canonical,guard,beq_self_eq_true,ite_true,
      Bind.bind,Option.bind, pure,Except.map,List.append_nil]
    rfl

theorem branches_exact (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (actual : Cat) (prior : Nat → Nat → RecursiveCleanup.Run RustParserRecursive.Sequence)
    (cats : CatProjects s.state.input actual prior) (rest : Branches)
    (reference : Nat → Nat → RecursiveCleanup.Run RustParserRecursive.Sequence)
    (tail : MoreProjects s.state.input rest reference) :
    MoreProjects s.state.input (branches ParserReleases.canonical cur s actual rest)
      (RecursiveCleanup.branches RecursiveCleanup.canonical cur s.state (fun j => prior j 0) reference) := by
  intro call i x parts
  unfold branches RecursiveCleanup.branches
  dsimp only
  rw [Parser.decode_exact cur.lexical.parser.base.parsed, CursorRoute.character_exact cur s.state s.entries]
  simp only [show Parser.canonical.alternation = Parser.Alternation.canonical from rfl,
    Parser.Alternation.repeat_decision_exact]
  by_cases bar : RustParserRecursive.nextChar s.state.input i = some '|'
  · obtain ⟨e, seen, _⟩ := Option.map_eq_some_iff.mp bar
    rw [ite_eq_left bar, CursorRoute.bump_exact cur s.state s.entries s.width i, seen]
    let r := (prior (i+1) 0).map (fun t => (⟨RustParserRecursive.concatNode s.state.input (i+1)
      t.next t.expressions,t.next⟩ : Parsed))
    obtain ⟨log, ran⟩ := obtain_run (actual (i+1) (i+1) []) r (cats _ _ [])
    simp only [ran]
    cases answer : (prior (i+1) 0).output with
    | error e =>
      simp only [r,RecursiveCleanup.Run.map,answer,Except.map,ParserFrames.raw]
      rfl
    | ok seq =>
      simp only [r,RecursiveCleanup.Run.map,answer,Except.map,ParserFrames.raw]
      change erase (before _ (rest call seq.next x
        (parts ++ [RustParserRecursive.concatNode s.state.input (i+1) seq.next seq.expressions]))) = _
      rw [erase_before,tail,List.length_append]
      simp only [List.length_singleton]
      have edge : Parser.branchTarget Parser.Alternation.canonical.later "0" = some 20 := rfl
      cases last : (reference seq.next (parts.length + 1 + 1)).output <;>
        simp [branchView,RecursiveCleanup.Run.map,RecursiveCleanup.Run.prepend,List.append_assoc,edge,last,Except.map]
  · rw [ite_eq_right bar]
    exact finish_alt_exact cur s call i x parts

theorem alternate_exact (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (actual : Cat) (prior : Nat → Nat → RecursiveCleanup.Run RustParserRecursive.Sequence)
    (cats : CatProjects s.state.input actual prior) (rest : Branches)
    (reference : Nat → Nat → RecursiveCleanup.Run RustParserRecursive.Sequence)
    (tail : MoreProjects s.state.input rest reference) (i : Nat) :
    erase (alternate ParserReleases.canonical cur s actual rest i) =
      some (project (RecursiveCleanup.alternate RecursiveCleanup.canonical cur s.state
        (fun j => prior j 0) reference i)) := by
  unfold alternate RecursiveCleanup.alternate
  rw [CursorRoute.offset_exact cur s.state s.entries,
    Parser.decode_exact cur.lexical.parser.base.parsed]
  let r := (prior i 0).map (fun t => (⟨RustParserRecursive.concatNode s.state.input i
    t.next t.expressions,t.next⟩ : Parsed))
  obtain ⟨log, ran⟩ := obtain_run (actual i i []) r (cats _ _ [])
  simp only [Bind.bind,Option.bind_some,ran]
  cases answer : (prior i 0).output with
  | error e =>
    simp only [r,RecursiveCleanup.Run.map,answer,Except.map,ParserFrames.raw]
    rfl
  | ok seq =>
    simp only [r,RecursiveCleanup.Run.map,answer,Except.map,ParserFrames.raw]
    change erase (before _ (before seedTransfer
      (rest i seq.next (RustParserRecursive.concatNode s.state.input i seq.next seq.expressions) []))) = _
    rw [erase_before,erase_before,tail]
    have edge : Parser.branchTarget Parser.canonical.alternation.first "0" = some 6 := rfl
    cases result : (reference seq.next 1).output with
    | error e =>
      simp [branchView,project,result,edge,RecursiveCleanup.Run.map,RecursiveCleanup.Run.prepend,seedTransfer,Except.map]
    | ok more =>
      rcases more with ⟨pieces,pos⟩
      cases pieces <;>
        simp [branchView,project,result,edge,RecursiveCleanup.Run.map,RecursiveCleanup.Run.prepend,seedTransfer,
          RustParserRecursive.altNode,RustParserStream.sourceSpan,Except.map]

end RegexRel.SourceMatch.Trust.NestedFrames
