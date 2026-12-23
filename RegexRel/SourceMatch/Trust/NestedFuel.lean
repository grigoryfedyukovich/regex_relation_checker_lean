module

public import RegexRel.SourceMatch.Trust.NestedProgress
public import RegexRel.SourceMatch.Trust.NestedEntry
public import RegexRel.SourceMatch.Trust.LeafClassDiagnostics
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NestedFuel

open LeafFrames (cursor)
open ParserFrames (Image)
open MatchRelB2MirEndpoint (defaultAddress)
open NestedFrames (Layer Handler Brackets Attempt Cat Branches)
open NativeVectorFrames (cat branches)
open NestedProgress (Moves)
open ParserReleases (Program)
open RegexSourceLanguage (Policy)
variable {mir : String}

def empty : Layer :=
  ⟨fun _ => none,fun _ _ _ => none,fun _ _ _ _ => none,fun _ => none⟩

def loop (base : Layer) (program : Program) (im : Image mir) (p : Policy)
    (s : ClassRoute.Ready) (atom : Handler) : Nat → Layer
  | 0 => base
  | n+1 =>
    let prev := loop base program im p s atom n
    let cur := cursor im
    ⟨atom prev.alt,
      cat program cur s (fun i => QuantFrames.lift program im p s i (prev.leaf i)) prev.cat,
      branches program cur s prev.cat prev.branches,
      NestedFrames.alternate program cur s prev.cat prev.branches⟩

def Room (text : String) (n offset i : Nat) : Prop :=
  i ≤ text.toList.length ∧ 6 * (text.toList.length - i) + offset ≤ n

def Agree (text : String) (n : Nat) (a b : Layer) : Prop :=
  (∀ i, Room text n 1 i → a.leaf i = b.leaf i) ∧
  (∀ call i parts, Room text n 2 i → a.cat call i parts = b.cat call i parts) ∧
  (∀ call i first more, Room text n 2 i → a.branches call i first more = b.branches call i first more) ∧
  (∀ i, Room text n 3 i → a.alt i = b.alt i)

theorem leaf_step (program : Program) (im : Image mir) (p : Policy)
    (s : ClassRoute.Ready) (bracket : Nat → Attempt) (n : Nat)
    (a b : Nat → Attempt) (ih : ∀ j, Room s.state.input n 3 j → a j = b j)
    (i : Nat) (enough : Room s.state.input (n+1) 1 i) :
    NestedFrames.atom program im defaultAddress p s bracket a i =
      NestedFrames.atom program im defaultAddress p s bracket b i := by
  rw [NestedFrames.atom,NestedFrames.atom,
    CursorRoute.bump_exact (cursor im) s.state s.entries s.width]
  cases read : RustParserStream.peek s.state.input i with
  | none => rfl
  | some e =>
    have le := (RustParserStream.bump_success s.state.input i e read).2.1
    have eq : a (i+1) = b (i+1) := ih _ (by unfold Room at *; omega)
    simp only [NestedFrames.group,eq]

theorem cat_step (program : Program) (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (n : Nat) (rep : Nat → Attempt) (advance : Moves s.state.input 1 rep) (a b : Cat)
    (ih : ∀ call i parts, Room s.state.input n 2 i → a call i parts = b call i parts)
    (call i parts) (enough : Room s.state.input (n+1) 2 i) :
    cat program cur s rep a call i parts = cat program cur s rep b call i parts := by
  rw [cat,cat]
  dsimp only
  rcases NestedFrames.concat_decision cur s i with stop|again
  · rw [stop]; rfl
  · rw [again]
    rcases read : rep i with _|⟨e|tree,log⟩
    · rfl
    · rfl
    · obtain ⟨forward,inside⟩ := advance i tree log enough.1 read
      dsimp only
      rw [ih call tree.next _ (by unfold Room at *; omega)]

theorem branches_step (program : Program) (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (n : Nat) (front old : Cat)
    (child : ∀ call i parts, Room s.state.input n 2 i →
      front call i parts = old call i parts)
    (moves : Moves s.state.input 0 (fun j => old j j [])) (a b : Branches)
    (ih : ∀ call i first more, Room s.state.input n 2 i →
      a call i first more = b call i first more)
    (call i first more) (enough : Room s.state.input (n+1) 2 i) :
    branches program cur s front a call i first more =
      branches program cur s old b call i first more := by
  rw [branches,branches]
  dsimp only
  rw [Parser.decode_exact cur.lexical.parser.base.parsed,
    CursorRoute.character_exact cur s.state s.entries]
  simp only [show Parser.canonical.alternation = Parser.Alternation.canonical from rfl,
    Parser.Alternation.repeat_decision_exact]
  by_cases bar : RustParserRecursive.nextChar s.state.input i = some '|'
  · obtain ⟨e,seen,_⟩ := Option.map_eq_some_iff.mp bar
    have bound := (RustParserStream.bump_success s.state.input i e seen).2.1
    rw [ite_eq_left bar,CursorRoute.bump_exact cur s.state s.entries s.width i,seen]
    dsimp only
    rw [child (i+1) (i+1) [] (by unfold Room at *; omega)]
    rcases read : old (i+1) (i+1) [] with _|⟨e|tree,log⟩
    · rfl
    · rfl
    · obtain ⟨forward,inside⟩ := moves (i+1) tree log bound read
      dsimp only
      rw [ih call tree.next first _ (by unfold Room at *; omega)]
  · rw [ite_eq_right bar]; rfl

theorem alt_step (program : Program) (cur : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (n : Nat) (front old : Cat)
    (child : ∀ call i parts, Room s.state.input n 2 i → front call i parts = old call i parts)
    (moves : Moves s.state.input 0 (fun j => old j j [])) (a b : Branches)
    (ih : ∀ call i first more, Room s.state.input n 2 i →
      a call i first more = b call i first more)
    (i : Nat) (enough : Room s.state.input (n+1) 3 i) :
    NestedFrames.alternate program cur s front a i =
      NestedFrames.alternate program cur s old b i := by
  unfold NestedFrames.alternate
  rw [child i i [] (by unfold Room at *; omega)]
  rcases read : old i i [] with _|⟨e|tree,log⟩
  · rfl
  · rfl
  · obtain ⟨forward,within⟩ := moves i tree log enough.1 read
    have continuations := ih i tree.next tree.expr [] (by unfold Room at *; omega)
    simp only [Bind.bind,Option.bind_some,continuations]

def handler (program : Program) (im : Image mir) (p : Policy) (s : ClassRoute.Ready)
    (bracket : Brackets) : Handler :=
  NestedFrames.atom program im defaultAddress p s (bracket s)

theorem agree (base : Layer) {program : Program} (decoded : ParserReleases.decode mir = some program)
    (im : Image mir) (cl : ClassCleanup.Image mir) (same : im.base.charset = cl.base)
    (p : Policy) (s : ClassRoute.Ready) (bracket : Brackets)
    (classes : NestedFrames.BracketSpec cl p bracket) (n : Nat) :
    let atom := handler program im p s bracket
    Agree s.state.input n (loop base program im p s atom n)
      (NativeVectorFrames.layer program im p s atom n) := by
  let atom := handler program im p s bracket
  have atoms := NestedFrames.atom_exact decoded im cl same defaultAddress p s _ (classes s)
  induction n with
  | zero =>
    refine ⟨?_,?_,?_,?_⟩ <;> intros <;> unfold Room at * <;> omega
  | succ n ih =>
    obtain ⟨leaf,cats,tails,alt⟩ := ih
    obtain ⟨adv,weak⟩ := NestedProgress.moved decoded im cl same defaultAddress p s atom atoms n
    dsimp only
    rw [loop,NativeVectorFrames.layer]
    refine ⟨leaf_step program im p s (bracket s) n _ _ alt,?_,
      branches_step program (cursor im) s n _ _ cats weak _ _ tails,
      alt_step program (cursor im) s n _ _ cats weak _ _ tails⟩
    intro call i parts enough
    dsimp only
    unfold handler at *
    rw [cat]
    dsimp only
    rw [leaf i (by unfold Room at *; omega)]
    exact cat_step program (cursor im) s n _ adv _ _ cats call i parts enough

def grammar (base : Layer) (program : Program) (im : Image mir) (p : Policy)
    (bracket : Brackets) (s : ClassRoute.Ready) : Attempt :=
  (loop base program im p s (handler program im p s bracket)
    (RecursiveFrames.fuel s.state.input)).alt s.state.pos

theorem grammar_exact (base : Layer) {program : Program}
    (decoded : ParserReleases.decode mir = some program)
    (im : Image mir) (cl : ClassCleanup.Image mir) (same : im.base.charset = cl.base)
    (p : Policy) (bracket : Brackets) (classes : NestedFrames.BracketSpec cl p bracket)
    (s : ClassRoute.Ready) (start : s.state.pos = 0) :
    grammar base program im p bracket s = NativeVectorFrames.grammar program im p bracket s := by
  exact (agree base decoded im cl same p s bracket classes _).2.2.2 s.state.pos
    (by unfold Room RecursiveFrames.fuel; rw [start]; omega)

/-- Parent callback for callers that compare the old model explicitly. -/
def parentBracket (cl : ClassCleanup.Image mir) (p : Policy) : Brackets :=
  fun s i =>
    let r := ClassCleanup.classNode cl defaultAddress p s i
    some (ParserFrames.raw r.output,⟨[],r.events⟩)

def bracket (program : Program) (im : Image mir) (cl : ClassCleanup.Image mir) (p : Policy) : Brackets :=
  LeafClassDiagnostics.run program im.faults cl defaultAddress p

theorem bracket_exact (program : Program) (im : Image mir) (cl : ClassCleanup.Image mir)
    (p : Policy) : bracket program im cl p = ClassFrames.run program cl defaultAddress p := by
  funext s i
  exact LeafClassDiagnostics.run_exact _ _ _ _ _ _ _

def parseWith (program : Program) (im : Image mir) (bracket : Brackets)
    (hint : HintOwnership.Certificate mir) (p : Policy) (text : String) : Option NestedFrames.Receipt :=
  if width : text.utf8ByteSize < 2^64 then do
    let s := ClassRoute.boot im.base.charset.norm.classes.sh.esc.cls text width
    let (answer,log) ← grammar empty program im p bracket s
    NestedFrames.complete hint log (LeafRootDiagnostics.finish program im s answer)
  else none

def parse (program : Program) (im : Image mir) (cl : ClassCleanup.Image mir)
    (hint : HintOwnership.Certificate mir) (p : Policy) (text : String) : Option NestedFrames.Receipt :=
  parseWith program im (bracket program im cl p) hint p text

theorem parse_exact {program : Program} (decoded : ParserReleases.decode mir = some program)
    (im : Image mir) (cl : ClassCleanup.Image mir) (same : im.base.charset = cl.base)
    (hint : HintOwnership.Certificate mir) (p : Policy) (text : String) :
    parse program im cl hint p text = NestedEntry.parse program im cl hint p text := by
  unfold parse parseWith NestedEntry.parse NestedEntry.parseWith
  split
  · dsimp only
    rw [bracket_exact,grammar_exact empty decoded im cl same p _
      (ClassFrames.erase_run program decoded cl defaultAddress p) _ (by rw [ClassRoute.boot_exact]; rfl)]
  · rfl

end RegexRel.SourceMatch.Trust.NestedFuel
