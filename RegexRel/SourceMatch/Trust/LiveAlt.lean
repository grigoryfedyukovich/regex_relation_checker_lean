module

public import RegexRel.SourceMatch.Trust.LiveBase

/-! Each alternative shares the concatenation result with the checked parser
return. The initial allocation guards the first concatenation and a later
allocation guards the append of a successfully parsed arm. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.Live

open NestedFrames (before leave seedTransfer)
open ParserFrames (raw)
variable {mir : String}

def branches (c : ScopedFrames.Context mir) (front : Cat) (rest : More) : More :=
  fun stack call i first parts =>
    let cur := LeafFrames.cursor c.image
    let rules := cur.lexical.parser.base.parser.alternation
    match Parser.Alternation.repeatDecision rules (CursorRoute.nextChar cur.program c.s.state i) with
    | some 23 => .pure (NativeVectorFrames.altFinish c.program cur c.s call i first parts)
    | some 16 =>
      match CursorRoute.bump cur.program {c.s.state with pos := i} with
      | some ⟨some _, start, _⟩ =>
        (front (.alternate :: stack) start start []).bind fun
        | none => .pure none
        | some (.error e, log) =>
          if Parser.branchTarget rules.later "1" = some 21 then
            .pure (before log (leave c.program .alternate call 21
              [(4,.vector (first :: parts)),(19,.broken e)] [(40,true)]
                [] ⟨.altItems,parts.length + 1⟩))
          else .pure none
        | some (.ok tree, log) =>
          if Parser.branchTarget rules.later "0" = some 20 then
            Step.issue c.fails stack (.parser ⟨.alternatePush,parts.length + 1 + 1⟩) fun _ =>
              (rest stack call tree.next first (parts ++ [tree.expr])).bind fun out =>
                .pure (before log out)
          else .pure none
      | _ => .pure none
    | _ => .pure none

def alternate (c : ScopedFrames.Context mir) (front : Cat) (rest : More) : Leaf :=
  fun stack i =>
    let cur := LeafFrames.cursor c.image
    let rules := cur.lexical.parser.base.parser.alternation
    match CursorRoute.offset cur.program {c.s.state with pos := i} with
    | none => .pure none
    | some _ =>
      Step.issue c.fails stack (.parser ⟨.alternateSeed,1⟩) fun _ =>
        (front (.alternate :: stack) i i []).bind fun
        | none => .pure none
        | some (.error e, log) =>
          if Parser.branchTarget rules.first "1" = some 7 then
            .pure (before log (leave c.program .alternate i 7 [(6,.allocation),(7,.broken e)]
              [(40,false)] [] ⟨.altSeed,0⟩))
          else .pure none
        | some (.ok tree, log) =>
          if Parser.branchTarget rules.first "0" = some 6 then
            (rest stack i tree.next tree.expr []).bind fun out =>
              .pure (before log (before seedTransfer out))
          else .pure none

private theorem timeline_cursor (c : ScopedFrames.Context mir) :
    c.im.base.base.norm.classes.sh.esc.cls.cursor = LeafFrames.cursor c.image := by
  unfold LeafFrames.cursor
  rw [c.same]

private theorem bind_spec (c : ScopedFrames.Context mir) (events : List RecursiveCleanup.Event)
    (out : NestedFrames.Attempt) (next : NestedFrames.Attempt → ClassLiveReceipt.Receipt β) :
    (spec c events out).bind next = ClassLiveReceipt.follow c.fails (events.flatMap c.cost) (next out) := by
  rw [spec,ClassLiveReceipt.follow_bind]
  simp only [ClassLiveReceipt.Receipt.bind,ClassLiveReceipt.Receipt.pure,
    ClassLiveReceipt.Receipt.prepend,List.nil_append]

private theorem finish_alt_cost (c : ScopedFrames.Context mir) (i : Nat) (parts : List RustAstAdapter.Expr) :
    (RecursiveCleanup.altFinish RecursiveCleanup.canonical c.s.state.input i
      (parts.length + 1)).events.flatMap c.cost = [] := by
  cases parts with
  | nil => rfl
  | cons first rest =>
    have notOne : (first :: rest).length + 1 ≠ 1 := by simp
    have many : 1 < (first :: rest).length + 1 := by simp
    rw [RecursiveCleanup.altFinish,ite_eq_right notOne,ite_eq_left many]
    rfl

private theorem push_cost (c : ScopedFrames.Context mir) (n : Nat) :
    c.cost ⟨.transfer,ParserAllocation.Site.alternatePush.block,⟨.altItems,n⟩⟩ =
      [.parser ⟨.alternatePush,n⟩] := rfl

private theorem seed_cost (c : ScopedFrames.Context mir) :
    c.cost ⟨.transfer,ParserAllocation.Site.alternateSeed.block,⟨.altSeed,1⟩⟩ =
      [.parser ⟨.alternateSeed,1⟩] := rfl

theorem branches_exact (c : ScopedFrames.Context mir) (n : Nat) (front : Cat) (rest : More)
    (ih : CatOK c n front) (tail : MoreOK c n rest) :
    MoreOK c (n + 1) (branches c front rest) := by
  intro stack call i first parts
  let cur := LeafFrames.cursor c.image
  change (branches c front rest stack call i first parts).erase =
    spec c (ParserAllocation.branches RecursiveCleanup.canonical
      c.im.base.base.norm.classes.sh.esc.cls.cursor c.s.state
      (fun j => (timeline c n).cat j 0) (timeline c n).branches i (parts.length + 1)).events
      (NativeVectorFrames.branches c.program cur c.s (native c n).cat (native c n).branches
        call i first parts)
  rw [timeline_cursor c]
  unfold branches NativeVectorFrames.branches ParserAllocation.branches RecursiveCleanup.branches
  dsimp only
  rw [Parser.decode_exact cur.lexical.parser.base.parsed,
    CursorRoute.character_exact cur c.s.state c.s.entries]
  simp only [show Parser.canonical.alternation = Parser.Alternation.canonical from rfl,
    Parser.Alternation.repeat_decision_exact]
  by_cases bar : RustParserRecursive.nextChar c.s.state.input i = some '|'
  · obtain ⟨e,seen,_⟩ := Option.map_eq_some_iff.mp bar
    rw [ite_eq_left bar,CursorRoute.bump_exact cur c.s.state c.s.entries c.s.width i,seen]
    dsimp only
    change ((front (.alternate :: stack) (i + 1) (i + 1) []).bind _).erase =
      spec c (RecursiveCleanup.Run.prepend ((timeline c n).cat (i + 1) 0).events _).events _
    rw [Step.erase_bind,ih (.alternate :: stack) (i + 1) (i + 1) [],bind_spec]
    obtain ⟨log,ran⟩ := (ScopedProjection.outputs c.decoded c.image c.im c.same c.p c.s n).2 (i + 1)
    change (native c n).cat (i + 1) (i + 1) [] = some
      (raw (((timeline c n).cat (i + 1) 0).output.map (ScopedProjection.catTree c.s.state.input (i + 1))),log) at ran
    rw [ran]
    cases out : ((timeline c n).cat (i + 1) 0).output with
    | error e =>
      simp only [Except.map,raw,Except.mapError,Step.erase_pure,RecursiveCleanup.Run.prepend,
        show Parser.branchTarget Parser.Alternation.canonical.later "1" = some 21 from rfl,ite_true,
        spec,List.flatMap_append,ClassLiveReceipt.follow_append,List.length_nil]
      rfl
    | ok seq =>
      simp only [Except.map,raw,Except.mapError,ScopedProjection.catTree,
        show Parser.branchTarget Parser.Alternation.canonical.later "0" = some 20 from rfl,ite_true]
      rw [Step.erase_issue,Step.erase_bind,tail,bind_spec]
      simp only [Step.erase_pure,RecursiveCleanup.Run.prepend,RecursiveCleanup.Run.map,
        spec,List.length_nil,List.length_append,List.length_singleton,List.flatMap_append,
        List.flatMap_cons,List.flatMap_nil,push_cost,List.append_nil,
        ClassLiveReceipt.follow_append,ClassLiveReceipt.follow]
  · rw [ite_eq_right bar]
    change (Step.pure (NativeVectorFrames.altFinish c.program cur c.s call i first parts)).erase =
      spec c (RecursiveCleanup.altFinish RecursiveCleanup.canonical
        c.s.state.input i (parts.length + 1)).events (NativeVectorFrames.altFinish c.program cur c.s call i first parts)
    rw [Step.erase_pure,spec,finish_alt_cost]
    rfl

theorem alternate_exact (c : ScopedFrames.Context mir) (n : Nat) (front : Cat) (rest : More)
    (ih : CatOK c n front) (tail : MoreOK c n rest) :
    AltOK c (n + 1) (alternate c front rest) := by
  intro stack i
  let cur := LeafFrames.cursor c.image
  change (alternate c front rest stack i).erase =
    spec c (ParserAllocation.alternate RecursiveCleanup.canonical
      c.im.base.base.norm.classes.sh.esc.cls.cursor c.s.state
      (fun j => (timeline c n).cat j 0) (timeline c n).branches i).events
      (NestedFrames.alternate c.program cur c.s (native c n).cat (native c n).branches i)
  rw [timeline_cursor c]
  unfold alternate NestedFrames.alternate ParserAllocation.alternate RecursiveCleanup.alternate
  dsimp only
  rw [CursorRoute.offset_exact cur c.s.state c.s.entries,Parser.decode_exact cur.lexical.parser.base.parsed]
  simp only [Bind.bind,Option.bind_some,Option.isSome_some,ite_true,
    Step.erase_issue,Step.erase_bind]
  rw [ih (.alternate :: stack) i i [],bind_spec]
  obtain ⟨log,ran⟩ := (ScopedProjection.outputs c.decoded c.image c.im c.same c.p c.s n).2 i
  change (native c n).cat i i [] = some
    (raw (((timeline c n).cat i 0).output.map (ScopedProjection.catTree c.s.state.input i)),log) at ran
  rw [ran]
  cases out : ((timeline c n).cat i 0).output with
  | error e =>
    simp only [Except.map,raw,Except.mapError,Option.bind_some,Step.erase_pure,RecursiveCleanup.Run.prepend,
      show Parser.branchTarget Parser.canonical.alternation.first "1" = some 7 from rfl,ite_true,
      spec,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,seed_cost,List.append_nil,
      ClassLiveReceipt.follow_append,ClassLiveReceipt.follow,List.length_nil]
    rfl
  | ok seq =>
    simp only [Except.map,raw,Except.mapError,ScopedProjection.catTree,Option.bind_some,
      show Parser.branchTarget Parser.canonical.alternation.first "0" = some 6 from rfl,ite_true,
      Step.erase_bind,Step.erase_pure]
    rw [tail,bind_spec]
    simp only [RecursiveCleanup.Run.prepend,RecursiveCleanup.Run.map,spec,List.length_nil,
      List.flatMap_append,List.flatMap_cons,List.flatMap_nil,seed_cost,List.append_nil,
      ClassLiveReceipt.follow_append,ClassLiveReceipt.follow]
    rfl

end RegexRel.SourceMatch.Trust.Live
