module

public import RegexRel.SourceMatch.Trust.NestedLayer
public import RegexRel.SourceMatch.Trust.ChildExtents
public import RegexRel.SourceMatch.Trust.NestedRoot

/-! Reconstructed native vector operations. Constructors use the byte
offset at entry and the last child's span, as in the source checker. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeVectorFrames

open NestedFrames (Attempt Cat Branches before leave Handler Layer)
open ParserFrames (Image raw)
open MatchRelB2MirEndpoint (Address defaultAddress)
open LeafFrames (cursor)
open RegexSourceLanguage (Policy)
open ChildExtents (LastEnds last_ends_empty last_ends_push concat_span)
open ParserReleases (Program)
open RustAstAdapter (Expr)
open RustParserRecursive (Parsed concatNode)
variable {mir : String}

def concatTree (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (call i : Nat) (parts : List Expr) : Option Parsed := do
  let start ← CursorRoute.offset cur.program {s.state with pos := call}
  return ⟨MatchRelB2MirGrammar.sourceConcat start parts,i⟩

def catFinish (p : Program) (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (call i : Nat) (parts : List Expr) : Attempt := do
  let tree ← concatTree cur s call i parts
  match parts with
  | [] => leave p .concat call 26 [(4,.vector []),(24,.tree tree)] [(35,true)] [] ⟨.catItems,0⟩
  | [_] => leave p .concat call 28 [(4,.vector []),(27,.tree tree)] [(35,true)] [⟨.pop,23,⟨.catItems,1⟩⟩] ⟨.catItems,0⟩
  | _ :: _ :: _ => leave p .concat call 30 [(31,.tree tree)] [(35,false)] [⟨.transfer,22,⟨.catItems,parts.length⟩⟩] ⟨.catItems,0⟩

def altFinish (program : Program) (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (call i : Nat) (x : Expr) (parts : List Expr) : Attempt := do
  let start ← CursorRoute.offset cur.program {s.state with pos := call}
  let tree : Parsed := ⟨MatchRelB2MirGrammar.sourceAlt start x parts,i⟩
  NestedFrames.finishAlt program call parts tree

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

theorem concat_tree_exact (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (call i : Nat) (parts : List Expr)
    (edge : (parts.getLast?.map fun e => e.span.stop).getD
      (RustParserStream.currentOffset s.state.input call) = RustParserStream.currentOffset s.state.input i) :
    concatTree cur s call i parts = NestedFrames.assemble cur s call i parts := by
  rw [concatTree,CursorRoute.offset_exact cur s.state s.entries,NestedFrames.assemble_exact]
  simp only [Bind.bind,Option.bind_some,MatchRelB2MirGrammar.concat_constructor _ _ _ _ edge]
  rfl

theorem cat_finish_agrees (program : Program) (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (call i : Nat) (parts : List Expr)
    (edge : (parts.getLast?.map fun e => e.span.stop).getD
      (RustParserStream.currentOffset s.state.input call) = RustParserStream.currentOffset s.state.input i) :
    catFinish program cur s call i parts = NestedFrames.catFinish program cur s call i parts := by
  rw [catFinish,concat_tree_exact cur s call i parts edge]
  rfl

theorem alt_finish_agrees (program : Program) (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (call i : Nat) (x : Expr) (parts : List Expr)
    (edge : ((x::parts).getLast?.map fun e => e.span.stop).getD
      (RustParserStream.currentOffset s.state.input call) = RustParserStream.currentOffset s.state.input i) :
    altFinish program cur s call i x parts = NestedFrames.altFinish program cur s call i x parts := by
  simp only [altFinish,NestedFrames.altFinish,CursorRoute.offset_exact cur s.state s.entries,
    Bind.bind,Option.bind_some,MatchRelB2MirGrammar.alt_constructor _ _ _ _ _ edge]

def CatAgrees (text : String) (actual reference : Cat) : Prop :=
  ∀ call i parts, LastEnds text call i parts → actual call i parts = reference call i parts

def HasSpan (text : String) (run : Nat → Attempt) : Prop :=
  ∀ i tree trace, run i = some (.ok tree,trace) →
    tree.expr.span = RustParserStream.sourceSpan text i tree.next

theorem cat_agrees (program : Program) (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (rep : Nat → Attempt) (spans : HasSpan s.state.input rep)
    (actual reference : Cat) (tail : CatAgrees s.state.input actual reference) :
    CatAgrees s.state.input (cat program cur s rep actual) (NestedFrames.cat program cur s rep reference) := by
  intro call i parts edge
  unfold cat NestedFrames.cat
  dsimp only
  rcases NestedFrames.concat_decision cur s i with stop|again
  · rw [stop]
    exact cat_finish_agrees program cur s call i parts edge
  · rw [again]
    cases read : rep i with
    | none => rfl
    | some pair =>
      rcases pair with ⟨e|tree,log⟩
      · rfl
      · have span := spans i tree log read
        have advance : tree.expr.span.stop = RustParserStream.currentOffset s.state.input tree.next :=
          congrArg RustAstAdapter.Span.stop span
        have next := tail call tree.next (parts ++ [tree.expr]) (last_ends_push _ _ _ _ _ advance)
        simp only [next]

def BranchesAgree (text : String) (actual reference : Branches) : Prop :=
  ∀ call i first more, LastEnds text call i (first :: more) →
    actual call i first more = reference call i first more

theorem branches_agree (program : Program) (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (front old : Cat) (catAgree : CatAgrees s.state.input front old)
    (spans : HasSpan s.state.input (fun i => old i i []))
    (actual reference : Branches) (tail : BranchesAgree s.state.input actual reference) :
    BranchesAgree s.state.input (branches program cur s front actual)
      (NestedFrames.branches program cur s old reference) := by
  intro call i first more edge
  unfold branches NestedFrames.branches
  dsimp only
  rw [Parser.decode_exact cur.lexical.parser.base.parsed,
    CursorRoute.character_exact cur s.state s.entries]
  simp only [show Parser.canonical.alternation = Parser.Alternation.canonical from rfl,
    Parser.Alternation.repeat_decision_exact]
  by_cases bar : RustParserRecursive.nextChar s.state.input i = some '|'
  · obtain ⟨e,seen,_⟩ := Option.map_eq_some_iff.mp bar
    rw [ite_eq_left bar,CursorRoute.bump_exact cur s.state s.entries s.width i,seen]
    dsimp only
    rw [catAgree (i+1) (i+1) [] (last_ends_empty _ _)]
    rcases read : old (i+1) (i+1) [] with _|⟨e|tree,log⟩
    · rfl
    · rfl
    · have span := spans (i+1) tree log read
      have stop : tree.expr.span.stop = RustParserStream.currentOffset s.state.input tree.next :=
        congrArg RustAstAdapter.Span.stop span
      dsimp only
      rw [tail call tree.next first (more ++ [tree.expr])
        (last_ends_push _ _ _ (first :: more) _ stop)]
      rfl
  · rw [ite_eq_right bar]
    exact alt_finish_agrees program cur s call i first more edge

theorem alternate_agrees (program : Program) (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (front old : Cat) (catAgree : CatAgrees s.state.input front old)
    (spans : HasSpan s.state.input (fun i => old i i []))
    (actual reference : Branches) (tail : BranchesAgree s.state.input actual reference) (i : Nat) :
    NestedFrames.alternate program cur s front actual i =
      NestedFrames.alternate program cur s old reference i := by
  unfold NestedFrames.alternate
  rw [catAgree i i [] (last_ends_empty _ _)]
  rcases read : old i i [] with _|⟨e|tree,log⟩
  · rfl
  · rfl
  · have span := spans i tree log read
    have stop : LastEnds s.state.input i tree.next [tree.expr] :=
      congrArg RustAstAdapter.Span.stop span
    simp only [Bind.bind,Option.bind_some,tail i tree.next tree.expr [] stop]

def layer (program : Program) (im : Image mir) (p : Policy) (s : ClassRoute.Ready)
    (atom : Handler) : Nat → Layer
  | 0 => NestedFrames.initial s
  | n+1 =>
    let prev := layer program im p s atom n
    let cur := cursor im
    ⟨atom prev.alt,
      cat program cur s (fun i => QuantFrames.lift program im p s i (prev.leaf i)) prev.cat,
      branches program cur s prev.cat prev.branches,
      NestedFrames.alternate program cur s prev.cat prev.branches⟩

theorem from_raw_ok (out : ParserSites.Result Parsed) (tree : Parsed)
    (ran : raw out = .ok tree) : out = .ok tree := by
  cases out with
  | error e => contradiction
  | ok r => exact congrArg Except.ok (Except.ok.inj ran)

theorem cleanup_layer_output (im : Image mir) (cl : ClassCleanup.Image mir) (same : im.base.charset = cl.base)
    (a : Address) (p : Policy) (s : ClassRoute.Ready) (n : Nat) :
    RecursiveCleanup.Projects
      (RecursiveCleanup.layerWith RecursiveCleanup.canonical (cursor im) p s.state
        (CharsetMatch.layer im.base.charset a p s 0) (ClassCleanup.atom RecursiveCleanup.canonical cl a p s) n)
      (RepeatParser.layer im.base a p s n) := by
  unfold cursor
  rw [RepeatParser.layer_exact,same]
  exact RecursiveCleanup.layer_with_output RecursiveCleanup.canonical rfl _ p s.state
    (CharsetMatch.layer cl.base a p s) (CharsetMatch.atom cl.base a p s)
    (ClassCleanup.atom RecursiveCleanup.canonical cl a p s)
    (ClassCleanup.atom_output cl a p s) (fun _ => rfl) n

private theorem checked_spans {program : Program} (checked : ParserReleases.decode mir = some program)
    (im : Image mir) (cl : ClassCleanup.Image mir) (same : im.base.charset = cl.base)
    (a : Address) (p : Policy) (s : ClassRoute.Ready) (atom : Handler)
    (atoms : NestedFrames.HandlerProjects atom (ClassCleanup.atom RecursiveCleanup.canonical cl a p s))
    (n : Nat) :
    let reference := NestedFrames.layer program im p s atom n
    HasSpan s.state.input (fun i => QuantFrames.lift program im p s i (reference.leaf i)) ∧
      HasSpan s.state.input (fun i => reference.cat i i []) := by
  let reference := NestedFrames.layer program im p s atom n
  let model := RecursiveCleanup.layerWith RecursiveCleanup.canonical (cursor im) p s.state
    (CharsetMatch.layer im.base.charset a p s 0) (ClassCleanup.atom RecursiveCleanup.canonical cl a p s) n
  have projected : NestedFrames.Projects s.state.input reference model :=
    NestedFrames.layer_exact checked im a p s atom _ atoms n
  have plain : RecursiveCleanup.Projects model (RepeatParser.layer im.base a p s n) :=
    cleanup_layer_output im cl same a p s n
  change HasSpan s.state.input (fun i => QuantFrames.lift program im p s i (reference.leaf i)) ∧
      HasSpan s.state.input (fun i => reference.cat i i [])
  constructor
  · intro i tree trace ran
    dsimp only at ran
    have eq := QuantFrames.lift_exact checked im p s i _ _ (projected.1 i)
    rw [ran] at eq
    change some (.ok tree,trace.events) = some (NestedFrames.project _) at eq
    have answer := (Prod.mk.inj (Option.some.inj eq)).1.symm
    change raw (RecursiveCleanup.repeatValue RecursiveCleanup.canonical im.base.number.grammar
      p s.state.input i (model.leaf i)).output = .ok tree at answer
    rw [RecursiveCleanup.repeat_output,plain.1 i] at answer
    apply ChildExtents.number_repeat_span im.base a p s n i tree
    rw [NumberClosure.after_atom_exact _ _ _ _ _ s.width]
    exact congrArg some (from_raw_ok _ tree answer)
  · intro i tree trace ran
    dsimp only at ran
    have eq := projected.2.1 i i []
    rw [ran] at eq
    change some (.ok tree,trace.events) = some (NestedFrames.catView _ _ _ _) at eq
    have answer := (Prod.mk.inj (Option.some.inj eq)).1.symm
    change raw ((model.cat i 0).output.map fun tail =>
      ⟨concatNode s.state.input i tail.next ([] ++ tail.expressions),tail.next⟩) = .ok tree at answer
    rw [plain.2.1 i 0] at answer
    generalize read : (RepeatParser.layer im.base a p s n).cat i = result at answer
    cases result with
    | error e => contradiction
    | ok seq =>
      have eq := Except.ok.inj answer
      rw [← eq]
      obtain ⟨starts,ends⟩ := (ChildExtents.layer_extents im.base a p s n).2 i seq read
      exact concat_span _ _ _ _ starts ends

def LayersAgree (text : String) (actual reference : Layer) : Prop :=
  (∀ i, actual.leaf i = reference.leaf i) ∧ CatAgrees text actual.cat reference.cat ∧
    BranchesAgree text actual.branches reference.branches ∧ (∀ i, actual.alt i = reference.alt i)

/-- Compare complete attempts, including their typed returns and owner
events. The arbitrary prefix parameters are constrained only by their
last-child endpoint. That invariant is restored on every successful push. -/
theorem layer_agrees {program : Program} (checked : ParserReleases.decode mir = some program)
    (im : Image mir) (cl : ClassCleanup.Image mir) (same : im.base.charset = cl.base)
    (a : Address) (p : Policy) (s : ClassRoute.Ready) (atom : Handler)
    (atoms : NestedFrames.HandlerProjects atom (ClassCleanup.atom RecursiveCleanup.canonical cl a p s))
    (n : Nat) :
    LayersAgree s.state.input (layer program im p s atom n) (NestedFrames.layer program im p s atom n) := by
  induction n with
  | zero => exact ⟨fun _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl,fun _ => rfl⟩
  | succ n ih =>
    let actual := layer program im p s atom n
    let reference := NestedFrames.layer program im p s atom n
    obtain ⟨leaf,seq,tails,alt⟩ := ih
    change (∀ i, actual.leaf i = reference.leaf i) at leaf
    change CatAgrees s.state.input actual.cat reference.cat at seq
    change BranchesAgree s.state.input actual.branches reference.branches at tails
    change (∀ i, actual.alt i = reference.alt i) at alt
    obtain ⟨repeats,children⟩ := checked_spans checked im cl same a p s atom atoms n
    change HasSpan s.state.input (fun i => QuantFrames.lift program im p s i (reference.leaf i)) at repeats
    change HasSpan s.state.input (fun i => reference.cat i i []) at children
    rw [layer,NestedFrames.layer]
    refine ⟨?_,?_,branches_agree program (cursor im) s _ _ seq children _ _ tails,
      alternate_agrees program (cursor im) s _ _ seq children _ _ tails⟩
    · change ∀ i, atom actual.alt i = atom reference.alt i
      rw [funext alt]
      intro i
      rfl
    · change CatAgrees s.state.input
        (cat program (cursor im) s (fun i => QuantFrames.lift program im p s i (actual.leaf i)) actual.cat)
        (NestedFrames.cat program (cursor im) s
          (fun i => QuantFrames.lift program im p s i (reference.leaf i)) reference.cat)
      rw [funext leaf]
      exact cat_agrees program (cursor im) s _ repeats _ _ seq


theorem native_leaf_value {program : Program} (decoded : ParserReleases.decode mir = some program)
    (im : Image mir) (cl : ClassCleanup.Image mir) (same : im.base.charset = cl.base)
    (a : Address) (p : Policy) (s : ClassRoute.Ready) (atom : Handler)
    (atoms : NestedFrames.HandlerProjects atom (ClassCleanup.atom RecursiveCleanup.canonical cl a p s))
    (n i : Nat) (tree : Parsed) (log : NestedFrames.Trace)
    (ran : (layer program im p s atom n).leaf i = some (.ok tree,log)) :
    (RepeatParser.layer im.base a p s n).leaf i = .ok tree := by
  rw [(layer_agrees decoded im cl same a p s atom atoms n).1 i] at ran
  have answer := (NestedFrames.layer_exact decoded im a p s atom _ atoms n).1 i
  rw [ran] at answer
  have returned := (Prod.mk.inj (Option.some.inj answer)).1.symm
  apply from_raw_ok
  rw [← (cleanup_layer_output im cl same a p s n).1 i]
  exact returned

def grammar (program : Program) (im : Image mir) (p : Policy) (bracket : NestedFrames.Brackets)
    (s : ClassRoute.Ready) : Attempt :=
  (layer program im p s (NestedFrames.atom program im defaultAddress p s (bracket s))
    (RecursiveFrames.fuel s.state.input)).alt s.state.pos

theorem grammar_agrees {program : Program} (checked : ParserReleases.decode mir = some program)
    (im : Image mir) (cl : ClassCleanup.Image mir) (same : im.base.charset = cl.base)
    (p : Policy) (bracket : NestedFrames.Brackets) (classes : NestedFrames.BracketSpec cl p bracket)
    (s : ClassRoute.Ready) :
    grammar program im p bracket s =
      (NestedFrames.layer program im p s (NestedFrames.atom program im defaultAddress p s (bracket s))
        (RecursiveFrames.fuel s.state.input)).alt s.state.pos := by
  exact (layer_agrees checked im cl same defaultAddress p s _
    (NestedFrames.atom_exact checked im cl same defaultAddress p s _ (classes s)) _).2.2.2 s.state.pos

end RegexRel.SourceMatch.Trust.NativeVectorFrames
