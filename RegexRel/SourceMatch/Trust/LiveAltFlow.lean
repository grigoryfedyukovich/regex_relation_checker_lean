module

public import RegexRel.SourceMatch.Trust.LiveAlt
public import RegexRel.SourceMatch.Trust.LiveFlow

@[expose] public section
namespace RegexRel.SourceMatch.Trust.Live

open RustAstAdapter (Expr)
open RustParserRecursive (Parsed)
variable {mir : String}

private theorem finish_alt_flow (c : ScopedFrames.Context mir) (call i : Nat)
    (first : Expr) (parts : List Expr) :
    Flow i (Step.pure (NativeVectorFrames.altFinish c.program (LeafFrames.cursor c.image)
      c.s call i first parts)) := by
  let cur := LeafFrames.cursor c.image
  apply Flow.pure
  intro tree log got
  rw [(ParserReleases.decode_exact c.decoded).1,NativeVectorFrames.altFinish,
    CursorRoute.offset_exact cur c.s.state c.s.entries] at got
  simp only [Bind.bind,Option.bind_some] at got
  cases parts <;>
    (change (some (.ok (⟨_,i⟩ : Parsed),_) : NestedFrames.Attempt) = some (.ok tree,log) at got
     cases got
     exact Nat.le_refl _)

theorem branches_flow (c : ScopedFrames.Context mir) (front : Cat) (rest : More)
    (ih : CatFlow front) (tail : MoreFlow rest) :
    MoreFlow (branches c front rest) := by
  intro stack call i first parts
  let cur := LeafFrames.cursor c.image
  unfold branches
  dsimp only
  rw [Parser.decode_exact cur.lexical.parser.base.parsed,
    CursorRoute.character_exact cur c.s.state c.s.entries]
  simp only [show Parser.canonical.alternation = Parser.Alternation.canonical from rfl,
    Parser.Alternation.repeat_decision_exact]
  by_cases bar : RustParserRecursive.nextChar c.s.state.input i = some '|'
  · obtain ⟨e,seen,_⟩ := Option.map_eq_some_iff.mp bar
    rw [ite_eq_left bar,CursorRoute.bump_exact cur c.s.state c.s.entries c.s.width i,seen]
    dsimp only
    apply Flow.weaken (j := i + 1) _ (Nat.le_succ i)
    apply Flow.bind (ih (.alternate :: stack) (i + 1) (i + 1) [])
    · exact Closed.none
    · intro fault log
      apply Closed.pure
      intro tree returned got
      rw [(ParserReleases.decode_exact c.decoded).1] at got
      change (some (.error fault,_) : NestedFrames.Attempt) = some (.ok tree,returned) at got
      cases got
    · intro tree log
      simp only [show Parser.branchTarget Parser.Alternation.canonical.later "0" = some 20 from rfl,ite_true]
      apply Flow.issue
      exact Flow.before (tail stack call tree.next first (parts ++ [tree.expr])) log
  · rw [ite_eq_right bar]
    exact finish_alt_flow c call i first parts

theorem alternate_flow (c : ScopedFrames.Context mir) (front : Cat) (rest : More)
    (ih : CatFlow front) (tail : MoreFlow rest) :
    LeafFlow (alternate c front rest) := by
  intro stack i
  let cur := LeafFrames.cursor c.image
  unfold alternate
  dsimp only
  rw [CursorRoute.offset_exact cur c.s.state c.s.entries,Parser.decode_exact cur.lexical.parser.base.parsed]
  dsimp only
  apply Flow.issue
  apply Flow.bind (ih (.alternate :: stack) i i [])
  · exact Closed.none
  · intro fault log
    apply Closed.pure
    intro tree returned got
    rw [(ParserReleases.decode_exact c.decoded).1] at got
    change (some (.error fault,_) : NestedFrames.Attempt) = some (.ok tree,returned) at got
    cases got
  · intro tree log
    exact Flow.before₂ (tail stack i tree.next tree.expr []) log NestedFrames.seedTransfer

end RegexRel.SourceMatch.Trust.Live
