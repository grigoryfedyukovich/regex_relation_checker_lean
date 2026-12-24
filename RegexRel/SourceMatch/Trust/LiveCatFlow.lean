module
public import RegexRel.SourceMatch.Trust.LiveConcat
public import RegexRel.SourceMatch.Trust.LiveAtomFlow

/-! Bounding reads through a quantifier and a vector push. Even a zero
repetition count consumes the syntactic base in the pattern. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.Live
open RustParserRecursive (Parsed)
variable {mir : String}

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem repeat_flow (c : ScopedFrames.Context mir) (n : Nat) (leaf : Leaf)
    (correct : LeafOK c n leaf) (ih : LeafFlow leaf) (stack : Stack) (i : Nat) :
    Flow i (repeatAt c stack leaf i) := by
  unfold repeatAt
  apply (ih (.repeat :: stack) i).bind_at
  · exact Closed.none
  · intro e trace
    exact ⟨rfl, repeat_failed c stack i e trace⟩
  · intro base trace ran
    obtain ⟨advance,within,span⟩ := leaf_bounds c n leaf correct _ _ base trace ran
    exact Flow.empty rfl (repeat_progress c stack i base trace ⟨advance.le,span⟩ within)

theorem cat_flow (c : ScopedFrames.Context mir) (n : Nat) (leaf : Leaf) (rest : Cat)
    (correct : LeafOK c n leaf) (ih : LeafFlow leaf) (tail : CatFlow rest) :
    CatFlow (cat c leaf rest) := by
  intro stack call i parts
  let cur := LeafFrames.cursor c.image
  unfold cat
  dsimp only
  rcases NestedFrames.concat_decision cur c.s i with stop | proceed
  · rw [stop]
    apply Flow.pure
    intro tree log got
    rw [(ParserReleases.decode_exact c.decoded).1,NativeVectorFrames.catFinish,
      NativeVectorFrames.concatTree,CursorRoute.offset_exact cur c.s.state c.s.entries] at got
    simp only [Bind.bind,Option.bind_some] at got
    rcases parts with _ | ⟨x, _ | ⟨y,ys⟩⟩ <;>
      (change (some (.ok (⟨_,i⟩ : Parsed),_) : NestedFrames.Attempt) = some (.ok tree,log) at got
       cases got
       exact Nat.le_refl _)
  · rw [proceed,Concatenation.admitted cur.lexical.parser.base.concatenated]
    apply (repeat_flow c n leaf correct ih (.concat :: stack) i).bind
    · exact Closed.none
    · intro fault log
      have edge : Parser.branchTarget Concatenation.canonical.result "1" = some 14 := rfl
      simp only [edge,ite_true]
      apply Closed.pure
      intro tree returned got
      rw [(ParserReleases.decode_exact c.decoded).1] at got
      change (some (.error fault,_) : NestedFrames.Attempt) = some (.ok tree,returned) at got
      cases got
    · intro tree log
      have edge : Parser.branchTarget Concatenation.canonical.result "0" = some 13 := rfl
      simp only [edge,ite_true]
      apply Flow.issue
      exact Flow.before (tail stack call tree.next (parts ++ [tree.expr])) log

end RegexRel.SourceMatch.Trust.Live
